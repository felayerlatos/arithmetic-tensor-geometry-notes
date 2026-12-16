# PowerShell 7. Rebuild the two local imports and check the bridge; no writes to Orbit or KQK.
[CmdletBinding()]
param(
    [string] $Formal = 'F:/解个数学题玩玩/KQK-A225551/formal',
    [string] $Orbit = 'F:/解个数学题玩玩/MathWorkbench/release/Orbit',
    [string] $Engine = '',
    [switch] $LeanOnly
)
$ErrorActionPreference = 'Stop'
$prior = $env:LEAN_PATH
$priorThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $lean = (Resolve-Path -LiteralPath "$Formal/.runtime/lean-4.33.1-windows/bin/lean.exe").Path
    $src = (Resolve-Path -LiteralPath "$Orbit/src").Path
    $cc = (Resolve-Path -LiteralPath '../five-clock').Path
    $build = Join-Path $PSScriptRoot '.build'
    if (-not (Test-Path -LiteralPath $build -PathType Container)) {
        New-Item -ItemType Directory -Path $build | Out-Null
    }
    $libs = Get-ChildItem -Path "$Formal/.lake/packages/*/.lake/build/lib/lean" -Directory |
        Sort-Object FullName | Select-Object -ExpandProperty FullName
    $env:LEAN_PATH = (@($build) + @($libs)) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    $base = Join-Path $src 'OriginalSpec.lean'
    if ((Get-FileHash -LiteralPath $base).Hash -ne 'B479229D36BFC2EC5636E92670717CB2068FD896417E1583147F5AC44696410E') {
        throw 'OriginalSpec has changed since this note was written.'
    }
    & $lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean unavailable' }
    Get-FileHash -LiteralPath $base,"$cc/Crossing.lean","$cc/Threshold.lean","$cc/columns.py",'./AxisBridge.lean','./Network.lean','./Tagged.lean','./check.py' |
        ForEach-Object { "$($_.Hash)  $(Split-Path -Leaf $_.Path)" }
    & $lean -j1 -R $src -o "$build/OriginalSpec.olean" $base
    if ($LASTEXITCODE -ne 0) { throw 'OriginalSpec failed' }
    & $lean -j1 -DwarningAsError=true -R $cc -o "$build/Crossing.olean" "$cc/Crossing.lean"
    if ($LASTEXITCODE -ne 0) { throw 'Crossing failed' }
    & $lean -j1 -DwarningAsError=true -R $cc -o "$build/Threshold.olean" "$cc/Threshold.lean"
    if ($LASTEXITCODE -ne 0) { throw 'Threshold failed' }
    & $lean -j1 -DwarningAsError=true -o "$build/AxisBridge.olean" ./AxisBridge.lean
    if ($LASTEXITCODE -ne 0) { throw 'AxisBridge failed' }
    & $lean -j1 -DwarningAsError=true ./Network.lean
    if ($LASTEXITCODE -ne 0) { throw 'Network failed' }
    & $lean -j1 -DwarningAsError=true ./Tagged.lean
    if ($LASTEXITCODE -ne 0) { throw 'Tagged failed' }
    if (-not $LeanOnly) {
        py -3.13 -X utf8 -I -B "$cc/columns.py"
        if ($LASTEXITCODE -ne 0) { throw 'Column replay failed' }
        $options = @()
        if ($Engine) { $options = @('--engine', $Engine) }
        py -3.13 -X utf8 -I -B ./check.py @options
        if ($LASTEXITCODE -ne 0) { throw 'Numerical replay failed' }
    }
    'OK'
} finally {
    $env:LEAN_PATH = $prior
    $env:LEAN_NUM_THREADS = $priorThreads
    Pop-Location
}
