#requires -Version 7.2
# Rebuild proofs from their sources; only .verified/ is written.
[CmdletBinding()]
param(
    [string]$Formal = 'F:/解个数学题玩玩/KQK-A225551/formal',
    [string]$Lean = '',
    [string]$Engine = '',
    [ValidateRange(1,8)][int]$Jobs = 3,
    [switch]$Quick,
    [switch]$LeanOnly
)
$ErrorActionPreference='Stop'
if ($Quick -and $LeanOnly) { throw 'Choose -Quick or -LeanOnly, not both.' }
$path0=$env:LEAN_PATH
$threads0=$env:LEAN_NUM_THREADS
$encoding0=$OutputEncoding
$OutputEncoding=[Text.UTF8Encoding]::new($false)
if ($Engine) { $Engine=(Resolve-Path -LiteralPath $Engine).Path }
if ($Lean) { $Lean=(Get-Command $Lean -CommandType Application | Select-Object -First 1).Source }
Push-Location -LiteralPath $PSScriptRoot
try {
    $root=$PSScriptRoot
    $src=(Resolve-Path -LiteralPath './input/src').Path
    $pins=[ordered]@{
        'input/src/OriginalSpec.lean'='B479229D36BFC2EC5636E92670717CB2068FD896417E1583147F5AC44696410E'
        '../axis-scan.py'='5A18A7CB7275D4805F550CF40ACF2D4A36560B05C990E87CA8F683F369D8D2A3'
        '../axis-scan.json'='F4D04F8D77EA2BBE065518D5B4F75F9BCDA0B9CF1864FAEDA5DF0BF5B576E164'
        '../bridge/check.py'='F5B6287995AD83E9AE461035E9A2A50150296757D9E8F5B011805DF6BC39859D'
    }
    foreach ($file in $pins.Keys) {
        if ((Get-FileHash -LiteralPath $file).Hash -ne $pins[$file]) { throw "Check upstream file: $file" }
        "$($pins[$file])  $file"
    }
    $files=Get-ChildItem -File | Where-Object Extension -in '.lean','.py','.html','.cjs','.ps1' | Sort-Object Name
    foreach ($f in $files) { "$((Get-FileHash -LiteralPath $f.FullName).Hash)  $($f.Name)" }
    if (!$LeanOnly) {
        '--- Computation (no Lean) ---'
        if ($IsWindows -and (Get-Command py -CommandType Application -ErrorAction Ignore)) {
            $python='py'
            $pyargs=@('-3.13')
        } else { $python='python3';$pyargs=@() }
        $pyargs+=@('-I','-B','-X','utf8')
        & $python @pyargs --version
        if ($LASTEXITCODE) { throw 'Python not available' }
        & node --version
        if ($LASTEXITCODE) { throw 'Node not available' }
        $engineArgs=@()
        if ($Engine) {
            $engineArgs=@('--engine',$Engine)
            "Scale (optional cross-check): $((Get-FileHash -LiteralPath $Engine).Hash)"
        }
        & $python @pyargs ./replay.py @engineArgs
        if ($LASTEXITCODE) { throw 'replay failed' }
        & $python @pyargs ./diamond.py @engineArgs
        if ($LASTEXITCODE) { throw 'crossing board failed' }
        & $python @pyargs ./arithmetic.py
        if ($LASTEXITCODE) { throw 'arithmetic bridge failed' }
        & $python @pyargs ./direct.py --check --threshold
        if ($LASTEXITCODE) { throw 'direct bounds failed' }
        & node ./two.cjs
        if ($LASTEXITCODE) { throw 'two-copy split check failed' }
        & $python @pyargs ./packets.py
        if ($LASTEXITCODE) { throw 'packet calculation failed' }
        & $python @pyargs ./window.py
        if ($LASTEXITCODE) { throw 'window failed' }
        & $python @pyargs ./site_cost.py --check
        if ($LASTEXITCODE) { throw 'site cost failed' }
        & $python @pyargs ./board_check.py @engineArgs
        if ($LASTEXITCODE) { throw 'offline board failed' }
        $ref=& $python @pyargs ./board_check.py --reference
        if ($LASTEXITCODE) { throw 'reference data failed' }
        $ref | & node ./lab_check.cjs
        if ($LASTEXITCODE) { throw 'UI check failed' }
    }
    if (!$Quick) {
        '--- Lean (not using results from Python or JS) ---'
        $groups=@(
            'Tents Peel Ray Balance Cycle Lift Clip Telescopes Inset Tactic TwoBills Hubs Checksum Logical Boost Smooth Buckets Ceiling Masks RectHubs BinaryColumns Spokes Holes'
            'Picture Stencil Graph Diagonal Twin Elbow Frobenius PacketTree FanCap OneSide BilinearMask'
            'Wires Sharp Game Pairs Code Alternatives TwinNetwork Switch Parity TiltCap'
            'Split Polygon Crown Prefix Transfer Diamond RectParity'
            'Dual Every Grid DiamondRate FilterMenu RectHash CleanRect'
            'Circular Rates ChessParity Trident FanMask Wedge'
            'Insertion Extreme DiamondCost HashCuts Partial Balanced FanCounts FanBound'
            'Exact Assemble FoldCap ThinSupport'
            'Tradeoff Layer Tiles Corner'
            'Exponent Slices Merge SixTiles'
            'FoldTable MaskedMerge Octet'
            'FoldRate Noisy RectLift'
            'Subcube'
            'Strip'
            'RectChess Contrast'
            'TwinsCost Thin'
            'PathDegree'
            'PathCutoff'
        )
        $order=($groups -join ' ').Split(' ')
        $sources=@($files | Where-Object Extension -eq '.lean')
        if (Compare-Object $order $sources.BaseName) { throw 'Adjust module list.' }
        if (Select-String -Path './*.lean','./input/src/*.lean' -Pattern '^\s*(axiom|opaque)\s|\b(admit|sorry|native_decide)\b') {
            throw 'Unexpected axiom, opaque, proof hole or native_decide'
        }
        $build=Join-Path $root '.verified'
        [IO.Directory]::CreateDirectory($build) | Out-Null
        if (!$Lean) {
            $Lean=(Resolve-Path -LiteralPath "$Formal/.runtime/lean-4.33.1-windows/bin/lean.exe").Path
            $libs=Get-ChildItem -Path "$Formal/.lake/packages/*/.lake/build/lib/lean" -Directory |
                Sort-Object FullName | Select-Object -ExpandProperty FullName
        } else {
            if (!$path0) { throw 'With -Lean, supply a LEAN_PATH containing built mathlib and its dependencies.' }
            $libs=$path0.Split([IO.Path]::PathSeparator)
        }
        $env:LEAN_PATH=(@($build)+@($libs)) -join [IO.Path]::PathSeparator
        $env:LEAN_NUM_THREADS='2'
        & $Lean --version
        if ($LASTEXITCODE) { throw 'Lean not available' }
        & $Lean -j2 -R $src -o "$build/OriginalSpec.olean" "$src/OriginalSpec.lean"
        if ($LASTEXITCODE) { throw 'OriginalSpec failed' }
        $checked=0
        foreach ($g in $groups) {
            $items=$g.Split(' ')
            "Layer: $g"
            $results=@($items | ForEach-Object -ThrottleLimit $Jobs -Parallel {
                $ErrorActionPreference='Stop'
                $name=$_
                $bin=$using:Lean
                $wd=$using:root
                $out=$using:build
                $lines=@(& $bin -j2 -DwarningAsError=true -R $wd -o "$out/$name.olean" "$wd/$name.lean" 2>&1 | ForEach-Object { "$_" })
                [PSCustomObject]@{Name=$name;Code=$LASTEXITCODE;Lines=$lines}
            })
            foreach ($item in $items) {
                $r=$results | Where-Object Name -eq $item
                if (!$r -or $r.Code -ne 0) { throw "$item failed: $($r.Lines -join [Environment]::NewLine)" }
                $r.Lines
                $reports=@($r.Lines | Where-Object {$_ -match 'depends on axioms:|does not depend on any axioms'})
                $requested=@(Select-String -Path "./$item.lean" -Pattern '^#print axioms\b').Count
                if ($reports.Count -ne $requested) { throw "Review axiom output in $item" }
                foreach ($line in $reports) {
                    if ($line -match 'depends on axioms: \[(.+)\]') {
                        foreach ($ax in ($Matches[1] -split ',\s*')) {
                            if ($ax -notin 'propext','Classical.choice','Quot.sound') { throw "Unexpected axiom: $ax" }
                        }
                    } elseif ($line -notmatch 'does not depend on any axioms') { throw "$item : $line" }
                }
                $checked+=$requested
            }
        }
        "Lean: OriginalSpec + $($order.Count) modules, $checked axiom reports; no new axioms."
    }
    'OK'
} finally {
    $env:LEAN_PATH=$path0
    $env:LEAN_NUM_THREADS=$threads0
    $OutputEncoding=$encoding0
    Pop-Location
}
