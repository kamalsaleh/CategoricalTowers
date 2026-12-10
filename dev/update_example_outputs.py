#!/usr/bin/env python3
"""Refresh AutoDoc @Example output. Use --write to apply the displayed diff."""

import argparse
import difflib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path


START = re.compile(r"^\s*#!\s*@(Example|BeginExample)\s*$")
END = re.compile(r"^\s*#!\s*@EndExample\s*$")
OUTPUT = re.compile(r"^\s*#!")
DIRECTIVE = re.compile(r"^\s*#!\s*@")
ERROR = re.compile(r"^(Error,|Error:|Syntax error:)", re.MULTILINE)
NEWLINE_MARKER = "# Newline inserted here by 'rewriteToFile'"

# Examples refreshed on every run, in addition to those given on the command
# line. Paths are relative to the repository root, e.g.
# "FunctorCategories/examples/YonedaComposition.g".
DEFAULT_EXAMPLES = []


def prepare(source):
    """Build GAP test input and map its prompts back to source line numbers."""
    lines = source.splitlines(keepends=True)
    test = []
    commands = []
    output_lines = set()
    inside = False
    continuation = False
    examples = 0

    for index, line in enumerate(lines):
        text = line.rstrip("\r\n")
        if not inside:
            if START.fullmatch(text):
                inside = True
                examples += 1
            elif END.fullmatch(text):
                raise ValueError(f"line {index + 1}: unexpected @EndExample")
            continue
        if END.fullmatch(text):
            if continuation:
                raise ValueError(f"line {index + 1}: incomplete example command")
            inside = False
        elif OUTPUT.match(text):
            if DIRECTIVE.match(text):
                raise ValueError(f"line {index + 1}: unsupported directive inside example")
            if continuation:
                raise ValueError(f"line {index + 1}: output inside a continued command")
            output_lines.add(index)
        elif not text and not continuation:
            continue
        elif not continuation and text.lstrip().startswith("#"):
            # A plain GAP comment is a complete input producing no output.
            prompt = "gap> " + text
            test.append(prompt)
            commands.append({"prompts": [prompt], "end": index})
        else:
            prompt = ("> " if continuation else "gap> ") + text
            test.append(prompt)
            if continuation:
                commands[-1]["prompts"].append(prompt)
                commands[-1]["end"] = index
            else:
                commands.append({"prompts": [prompt], "end": index})
            # Match AutoDoc's @Example continuation convention.
            continuation = ";" not in text
    if inside:
        raise ValueError("unterminated @Example")
    if not examples or not commands:
        raise ValueError("no executable @Example commands found")
    return lines, test, commands, output_lines


def update(source, gap="gap", width=80):
    lines, test, commands, old_output = prepare(source)
    newline = "\r\n" if "\r\n" in source else "\n"
    with tempfile.TemporaryDirectory(prefix="gap-example-") as directory:
        test_path = Path(directory) / "input.tst"
        result_path = Path(directory) / "output.tst"
        test_path.write_text("\n".join(test) + "\n", encoding="utf-8")
        script = (
            "UPDATE_EXAMPLE_ERROR_COUNT_BEFORE := ErrorCount();;\n"
            f"Test({json.dumps(str(test_path))}, "
            f"rec(rewriteToFile := {json.dumps(str(result_path))}, "
            f"reportDiff := Ignore, showProgress := false, width := {int(width)}));;\n"
            "if ErrorCount() > UPDATE_EXAMPLE_ERROR_COUNT_BEFORE then "
            'Print("GAP reported an error while running the example\\n"); '
            "QUIT_GAP(1); fi;\n"
            "QUIT_GAP(0);\n"
        )
        process = subprocess.run(
            [gap, "-q", "-b"], input=script, text=True, capture_output=True
        )
        if process.returncode or not result_path.exists():
            result = (
                result_path.read_text(encoding="utf-8", errors="surrogateescape")
                if result_path.exists()
                else ""
            )
            raise RuntimeError(
                f"GAP did not complete successfully:\n"
                f"{process.stdout}{process.stderr}{result}"
            )
        # Decode byte-faithfully: GAP wraps output lines at `width - 2` *bytes*,
        # which can split a multibyte UTF-8 character; surrogateescape keeps
        # such split bytes intact so the stored output matches GAP exactly.
        rewritten = (
            result_path.read_bytes()
            .decode("utf-8", errors="surrogateescape")
            .splitlines()
        )
        diagnostics = process.stdout + process.stderr
        if ERROR.search(diagnostics):
            raise RuntimeError(f"GAP reported an error:\n{diagnostics}")

    output_by_line = {}
    position = 0
    for command in commands:
        for prompt in command["prompts"]:
            if position >= len(rewritten) or rewritten[position] != prompt:
                raise RuntimeError("GAP test output could not be matched to the example")
            position += 1
        output = []
        while position < len(rewritten) and not rewritten[position].startswith("gap> "):
            output.append(rewritten[position])
            position += 1
        # GAP flags output without a final newline; the content itself is valid.
        output = [
            line[: -len(NEWLINE_MARKER)] if line.endswith(NEWLINE_MARKER) else line
            for line in output
        ]
        text = "\n".join(output)
        if ERROR.search(text):
            raise RuntimeError(f"GAP reported an error after line {command['end'] + 1}:\n{text}")
        if any(DIRECTIVE.match("#! " + line) for line in output):
            raise RuntimeError("GAP output contains an AutoDoc directive")
        output_by_line[command["end"]] = output
    if position != len(rewritten):
        raise RuntimeError("GAP test output could not be matched to the example")

    updated = []
    for index, line in enumerate(lines):
        if index in old_output:
            continue
        updated.append(line)
        for output in output_by_line.get(index, []):
            updated.append(f"#! {output}{newline}")
    return "".join(updated)


def process(example, gap, width, write):
    """Refresh one example file; print its diff and return True on success."""
    try:
        with example.open(encoding="utf-8", newline="", errors="surrogateescape") as stream:
            source = stream.read()
        updated = update(source, gap, width)
        diff = difflib.unified_diff(
            source.splitlines(keepends=True),
            updated.splitlines(keepends=True),
            fromfile=str(example),
            tofile=str(example) + " (updated)",
        )
        for line in diff:
            sys.stdout.buffer.write(line.encode("utf-8", errors="surrogateescape"))
        sys.stdout.buffer.flush()
        try:
            updated.encode("utf-8")
        except UnicodeEncodeError:
            print(
                f"update-example-outputs: warning: {example}: GAP wrapped an"
                " over-long output line inside a multibyte character at screen"
                f" width {width}; the updated file is byte-faithful to GAP's"
                " output but not valid UTF-8 (consider a larger --width or"
                " shorter printed lines)",
                file=sys.stderr,
            )
        if write and updated != source:
            with example.open(
                "w", encoding="utf-8", newline="", errors="surrogateescape"
            ) as stream:
                stream.write(updated)
    except (OSError, ValueError, RuntimeError) as error:
        print(f"update-example-outputs: {example}: {error}", file=sys.stderr)
        return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "examples",
        nargs="*",
        type=Path,
        help="AutoDoc example source files (processed in addition to DEFAULT_EXAMPLES)",
    )
    parser.add_argument("--write", action="store_true", help="apply the displayed diffs")
    parser.add_argument("--gap", default="gap", help="GAP executable (default: gap)")
    parser.add_argument(
        "--width",
        type=int,
        default=80,
        help="screen width passed to GAP's Test (default: 80); the extracted"
        " tests run at 80, so other widths may make them fail",
    )
    args = parser.parse_args()
    repository_root = Path(__file__).resolve().parent.parent
    examples = args.examples + [repository_root / path for path in DEFAULT_EXAMPLES]
    if not examples:
        parser.error("no examples given, on the command line or in DEFAULT_EXAMPLES")
    succeeded = [process(example, args.gap, args.width, args.write) for example in examples]
    return 0 if all(succeeded) else 1


if __name__ == "__main__":
    sys.exit(main())
