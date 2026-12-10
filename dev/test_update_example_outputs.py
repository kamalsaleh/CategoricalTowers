import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).with_name("update_example_outputs.py")


class UpdateExampleOutputsTests(unittest.TestCase):
    def run_updater(self, source, *options):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.g"
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(path), *options],
                text=True,
                capture_output=True,
            )
            return result, path.read_text(encoding="utf-8")

    def test_preview_write_and_multiple_examples(self):
        source = """#! @Chunk Demo
#! @Example
x := [
  1, 2 ];;
#! obsolete
Print( "first\\n\\nlast\\n" );
#! old
Length( x );
#! 99
#! @EndExample

#! @Example
x[1] + x[2];
#! @EndExample
"""
        expected = """#! @Chunk Demo
#! @Example
x := [
  1, 2 ];;
Print( "first\\n\\nlast\\n" );
#! first
#! 
#! last
Length( x );
#! 2
#! @EndExample

#! @Example
x[1] + x[2];
#! 3
#! @EndExample
"""
        preview, original = self.run_updater(source)
        self.assertEqual(preview.returncode, 0, preview.stderr)
        self.assertEqual(original, source)
        self.assertIn("-#! obsolete", preview.stdout)
        self.assertIn("+#! 3", preview.stdout)
        result, actual = self.run_updater(source, "--write")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(actual, expected)
        again, unchanged = self.run_updater(actual, "--write")
        self.assertEqual(again.returncode, 0, again.stderr)
        self.assertEqual(again.stdout, "")
        self.assertEqual(unchanged, expected)

    def test_plain_comment_is_standalone_input(self):
        source = """#! @Example
x := 1;;
# a plain GAP comment
x + 1;
#! old
#! @EndExample
"""
        expected = """#! @Example
x := 1;;
# a plain GAP comment
x + 1;
#! 2
#! @EndExample
"""
        result, actual = self.run_updater(source, "--write")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(actual, expected)

    def test_multiple_examples_continue_after_failure(self):
        good = "#! @Example\n1 + 1;\n#! old\n#! @EndExample\n"
        bad = "#! @Example\n1 + ;\n#! @EndExample\n"
        with tempfile.TemporaryDirectory() as directory:
            good_path = Path(directory) / "good.g"
            bad_path = Path(directory) / "bad.g"
            good_path.write_text(good, encoding="utf-8")
            bad_path.write_text(bad, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(bad_path), str(good_path), "--write"],
                text=True,
                capture_output=True,
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn(f"{bad_path}: GAP", result.stderr)
            self.assertEqual(
                good_path.read_text(encoding="utf-8"),
                "#! @Example\n1 + 1;\n#! 2\n#! @EndExample\n",
            )
            self.assertEqual(bad_path.read_text(encoding="utf-8"), bad)

    def test_execution_error_does_not_write(self):
        source = '#! @Example\nPrint( "prefix" ); Error( "failure" );\n#! old\n#! @EndExample\n'
        result, actual = self.run_updater(source, "--write")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Error, failure", result.stderr)
        self.assertEqual(actual, source)

    def test_syntax_error_does_not_write(self):
        source = "#! @Example\n1 + ;\n#! old\n#! @EndExample\n"
        result, actual = self.run_updater(source, "--write")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Syntax error:", result.stderr)
        self.assertEqual(actual, source)

    def test_output_without_newline_is_captured(self):
        source = '#! @Example\nPrint( "no newline" );\n#! old\n#! @EndExample\n'
        expected = '#! @Example\nPrint( "no newline" );\n#! no newline\n#! @EndExample\n'
        result, actual = self.run_updater(source, "--write")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(actual, expected)

    def test_multibyte_split_writes_byte_faithfully_with_warning(self):
        source = (
            "#! @Example\n"
            "Print( ListWithIdenticalEntries( 77, '-' ), \"\u2192\\n\" );\n"
            "#! @EndExample\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.g"
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(path), "--write"],
                capture_output=True,
            )
            stderr = result.stderr.decode("utf-8", errors="replace")
            self.assertEqual(result.returncode, 0, stderr)
            self.assertIn("not valid UTF-8", stderr)
            data = path.read_bytes()
            self.assertRaises(UnicodeDecodeError, data.decode, "utf-8")
            # GAP's wrap splits the three-byte arrow after its first byte.
            self.assertIn(b"\xe2\\\n#! \x86\x92\n", data)

    def test_width_option_avoids_wrapping(self):
        source = (
            "#! @Example\n"
            "Print( ListWithIdenticalEntries( 77, '-' ), \"\u2192\\n\" );\n"
            "#! @EndExample\n"
        )
        expected = (
            "#! @Example\n"
            "Print( ListWithIdenticalEntries( 77, '-' ), \"\u2192\\n\" );\n"
            "#! " + 77 * "-" + "\u2192\n"
            "#! @EndExample\n"
        )
        result, actual = self.run_updater(source, "--write", "--width", "4096")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(actual, expected)

    def test_rejects_directives_in_example(self):
        source = "#! @Example\n#! @SomeDirective\n1;\n#! @EndExample\n"
        result, actual = self.run_updater(source, "--write")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unsupported directive", result.stderr)
        self.assertEqual(actual, source)


if __name__ == "__main__":
    unittest.main()
