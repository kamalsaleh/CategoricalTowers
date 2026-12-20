# SPDX-License-Identifier: GPL-2.0-or-later
# One optional worker per GAP session. Remember unsuccessful discovery for this GAP session.
BindGlobal( "FP_LINEAR_HECKE", rec( worker := fail, attempted := false ) );

InstallGlobalFunction( StopHeckeForFpLinearCategories, function()
    local proc;
    FP_LINEAR_HECKE.attempted := true;
    proc := FP_LINEAR_HECKE.worker;
    if proc <> fail then
        FP_LINEAR_HECKE.worker := fail;
        ValueGlobal( "IO_Close" )( proc.stdin );
        ValueGlobal( "IO_Close" )( proc.stdout );
    fi;
end );

BindGlobal( "FP_LINEAR_START_HECKE", function( executable, automatic )
    local dir, proc, path, timeout, deadline, remaining, c, byte, ready, project;
    timeout := ValueOption( "HeckeStartupTimeout" );
    if timeout = fail then
        timeout := 60;
    elif not IsPosInt( timeout ) then
        Error( "HeckeStartupTimeout must be a positive integer in seconds" );
    fi;
    if FP_LINEAR_HECKE.worker <> fail then
        return true;
    fi;
    FP_LINEAR_HECKE.attempted := true;
    if automatic and Filename( DirectoriesSystemPrograms(), "julia" ) = fail then
        return fail;
    fi;
    if LoadPackage( "io", false ) <> true then
        return fail;
    fi;
    path := ValueGlobal( "IO_FindExecutable" )( executable );
    if path = fail then
        return fail;
    fi;
    dir := DirectoriesPackageLibrary( "FpLinearCategories", "julia" )[1];
    project := ValueOption( "JuliaProject" );
    if project = fail then
        project := "@v#.#";
    elif not IsString( project ) or IsEmpty( project ) then
        Error( "JuliaProject must be a nonempty directory name" );
    fi;
    project := Concatenation( "--project=", project );
    proc := ValueGlobal( "IO_Popen2" )( path, [ "--startup-file=no",
        project, Filename( dir, "worker.jl" ) ] );
    if proc = fail then
        return fail;
    fi;
    if not automatic then
        Print( "Loading Hecke in Julia (timeout ", timeout, " s)...\n" );
    fi;
    # A partial greeting must not leave GAP blocked in IO_ReadLine.
    deadline := NanosecondsSinceEpoch() + timeout * 10^9;
    for c in "FPHecke1\n" do
        remaining := Maximum( 0, deadline - NanosecondsSinceEpoch() );
        ready := ValueGlobal( "IO_Select" )( [ proc.stdout ], [], [], [],
            QuoInt( remaining, 10^9 ), QuoInt( remaining mod 10^9, 1000 ) );
        if ready = 1 then
            byte := ValueGlobal( "IO_ReadBlock" )( proc.stdout, 1 );
            if byte = [ c ] then
                continue;
            fi;
        else
            byte := fail;
        fi;
        # Closing stdout waits for the child, so terminate a stalled worker first.
        if byte <> "" then
            ValueGlobal( "IO_kill" )( proc.pid, ValueGlobal( "IO" ).SIGKILL );
        fi;
        ValueGlobal( "IO_Close" )( proc.stdin );
        ValueGlobal( "IO_Close" )( proc.stdout );
        if automatic then
            return fail;
        elif ready = 0 then
            Print( "Hecke startup timed out. Precompile the Julia project or increase HeckeStartupTimeout.\n" );
        else
            Print( "Hecke startup failed. Check the Julia project and diagnostics.\n" );
        fi;
        return fail;
    od;
    FP_LINEAR_HECKE.worker := proc;
    return true;
end );

InstallGlobalFunction( StartHeckeForFpLinearCategories, function( executable )
    return FP_LINEAR_START_HECKE( executable, false );
end );

BindGlobal( "FP_LINEAR_HAVE_HECKE", function()
    if ValueOption( "UseHecke" ) = false then
        return false;
    elif not FP_LINEAR_HECKE.attempted then
        return FP_LINEAR_START_HECKE( "julia", true ) = true;
    fi;
    return FP_LINEAR_HECKE.worker <> fail;
end );

InstallGlobalFunction( InstallHeckeForFpLinearCategories, function()
    local path, status;
    path := Filename( DirectoriesSystemPrograms(), "julia" );
    if path = fail then
        Print( "Julia was not found on PATH. GAP methods remain available.\n" );
        return fail;
    fi;
    if FP_LINEAR_HECKE.worker <> fail then
        return true;
    fi;
    status := Process( DirectoryCurrent(), path, InputTextNone(), OutputTextUser(),
        [ "--startup-file=no", "--project=@v#.#", "-e",
          "using Pkg; Pkg.add(PackageSpec(name=\"Hecke\",version=\"0.41.4-0.41\"); preserve=Pkg.PRESERVE_ALL)" ] );
    if status <> 0 then
        return fail;
    fi;
    return StartHeckeForFpLinearCategories( path );
end );

# matrices[j][i] contains the coordinates of b_i*b_j. The bridge
# exchanges decimal integers and rational pairs only, never GAP code.
BindGlobal( "FP_LINEAR_HECKE_REQUEST", function( op, matrices )
    local proc, line, reply;
    proc := FP_LINEAR_HECKE.worker;
    line := Concatenation( op, " ", String( Length( matrices ) ), " ",
        JoinStringsWithSeparator( List( Flat( matrices ), String ), " " ), "\n" );
    if ValueGlobal( "IO_Write" )( proc.stdin, line ) <> fail and
       ValueGlobal( "IO_Flush" )( proc.stdin ) = true then
        reply := ValueGlobal( "IO_ReadLine" )( proc.stdout );
        if reply <> fail and Length( reply ) > 0 and Last( reply ) = '\n' then
            reply := Chomp( reply );
            if reply = "miss" then
                return fail;
            elif reply = "error" then
                Error( "Hecke failed to compute ", op, " (see Julia diagnostic)" );
            fi;
            return reply;
        fi;
    fi;
    StopHeckeForFpLinearCategories();
    Error( "Hecke worker disconnected" );
end );

BindGlobal( "FP_LINEAR_HECKE_FAMILY", function( matrices )
    local n, reply, parse, entries, rows, es, i, j;
    n := Length( matrices );
    reply := FP_LINEAR_HECKE_REQUEST( "family", matrices );
    if reply = fail then
        return fail;
    fi;
    parse := function( value )
        local q;
        q := List( SplitString( value, "/" ), Int );
        if Length( q ) <> 2 or fail in q or q[2] <= 0 then
            Error( "invalid rational from Hecke" );
        fi;
        return q[1]/q[2];
    end;
    entries := List( SplitString( reply, " " ), parse );
    if IsEmpty( entries ) or Length( entries ) mod n <> 0 or Length( entries ) > n^2 then
        Error( "invalid projector family from Hecke" );
    fi;
    rows := List( [ 0 .. Length( entries ) / n - 1 ], i -> entries{[ i*n+1 .. (i+1)*n ]} );
    # Hecke certifies primitivity by the Schur index and regular rank
    # modulo the radical. Independently check the identities in GAP.
    es := List( rows, row -> Sum( ListN( row, matrices, { c, m } -> c*m ) ) );
    if not IsOne( Sum( es ) ) then
        Error( "incomplete Hecke projector family" );
    fi;
    for i in [ 1 .. Length( es ) ] do
        if IsZero( es[i] ) or es[i]^2 <> es[i] then
            Error( "invalid Hecke projector" );
        fi;
        for j in [ 1 .. i-1 ] do
            if not IsZero( es[i]*es[j] ) or not IsZero( es[j]*es[i] ) then
                Error( "nonorthogonal Hecke projectors" );
            fi;
        od;
    od;
    return rows;
end );
