#requires -Version 7.2
[CmdletBinding()]
param(
  [ValidateSet('Quick','Bound','Full','Audit')][string]$Stage='Quick',
  [string]$Formal='F:/解个数学题玩玩/KQK-A225551/formal',
  [string]$Orbit='F:/解个数学题玩玩/MathWorkbench/release/Orbit',
  [ValidateRange(1,4)][int]$Jobs=3
)
$ErrorActionPreference='Stop'
[Console]::OutputEncoding=$OutputEncoding=[Text.UTF8Encoding]::new($false)
$env:PYTHONIOENCODING='utf-8'
$root=$PSScriptRoot
$timer=[Diagnostics.Stopwatch]::StartNew()
$oldLean=$env:LEAN_PATH
$oldThreads=$env:LEAN_NUM_THREADS
Push-Location -LiteralPath $root
try {
  function pythonCheck([string[]]$a) {
    & py -3.13 -X utf8 -B -I @a
    if($LASTEXITCODE){throw "Failed: $a ($LASTEXITCODE)"}
  }
  function lc([string]$p) {
    $name=Split-Path $p -Leaf
    $folder=Split-Path $p -Parent
    if(!$folder){ $folder='.' }
    $run=[Diagnostics.Stopwatch]::StartNew()
    & $bin -j2 -s 32768 -DwarningAsError=true -R $folder -o "./.verified/$name.olean" "$p.lean"
    if($LASTEXITCODE){throw "Lean: $name ($LASTEXITCODE)"}
    "$name OK $($run.Elapsed.TotalSeconds.ToString('f2'))s"
  }
  "UTC $([DateTime]::UtcNow.ToString('o')) stage=$Stage PS=$($PSVersionTable.PSVersion)"
  if($Stage -eq 'Quick') {
    foreach($check in 'audit','sharp','jumps','wedge_check','cove_check') {
      pythonCheck @("$check.py")
    }
    if(Test-Path -LiteralPath "$Orbit/src/Patterns.lean"){pythonCheck @('fork_verify.py',$Orbit)}
    else{pythonCheck @('fork_verify.py');"Orbit unavailable: price expression not compared."}
    pythonCheck @('race.py','--n','280')
    foreach($check in 'tame','edge_check','voyage','recount') {pythonCheck @("$check.py")}
    foreach($wall in 'flint','brim') {pythonCheck @('cove_check.py',"$wall.txt")}
    foreach($check in 'compass','spot','pulse','tide','shelf','shoal','guards','triple_scout','arc','selector','rain','sail_check') {
      pythonCheck @("$check.py")
    }
    pythonCheck @('pool.py','--check')
    pythonCheck @('loom.py','--full')
    pythonCheck @('prism.py','--full','--whole')
  } else {
    $bin="$Formal/.runtime/lean-4.33.1-windows/bin/lean.exe"
    $libs=Get-ChildItem -Path "$Formal/.lake/packages/*/.lake/build/lib/lean" -Directory |
      Sort-Object FullName |Select-Object -ExpandProperty FullName
    $out=[IO.Directory]::CreateDirectory("$root/.verified").FullName
    $libpath=@($out)
    if($Stage -eq 'Full'){
      if((Get-FileHash input/OriginalSpec.lean).Hash -ne (Get-FileHash "$Orbit/src/OriginalSpec.lean").Hash){throw 'OriginalSpec mismatch'}
      pythonCheck @("$Orbit/verify.py",'--formal',$Formal,'--out',"$root/.orbit",'--jobs',"$Jobs",'--ram','18800','FolioFork','FolioOracle','SquareQ')
    }
    if($Stage -ne 'Bound'){ $libpath+="$root/.orbit" }
    $env:LEAN_PATH=($libpath+@($libs)) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS='2'
    & $bin --version
    if($LASTEXITCODE){throw 'Lean 4.33.1 is required'}
    if($Stage -ne 'Audit'){
      foreach($k in './input/OriginalSpec','./input/Ray','R5Core','R5Test','R5Batch','R5Full','R5Data'){lc $k}
      & ./parts.ps1 -Lean $bin -Folder regions -Jobs $Jobs
      foreach($k in 'R5Cert','R5Basic','R5Geom','R5King','R5White','R5Black','R5Board','R5Chess','R5Meter','R5','R5Upper','R5Sharp','R5Run','R5Reply','R5Demo'){lc $k}
    }
    if($Stage -eq 'Full') {
      lc ReefTest; lc ReefData
      & ./parts.ps1 -Lean $bin -Folder reefparts -Jobs $Jobs
      foreach($k in 'ReefCert','ReefQueen','ReefKing','ReefPay','ReefStep','ReefBoard','ReefFour'){lc $k}
      lc TackTest; lc TackData
      & ./parts.ps1 -Lean $bin -Folder tackparts -Jobs $Jobs
      foreach($k in 'TackCert','TackGeometry','TackLift','TackEntry','TackLive','TackWalk','TackTurn','TackLane','TackOpen','ForkMatch','ForkBox','ForkGrid','ForkRate','ForkPoint','ForkMiss','ForkCount','ForkOptimal'){lc $k}
      lc Blind; lc TackExtra; lc FlintData; lc FlintAttack
      & ./parts.ps1 -Lean $bin -Folder flintparts -Jobs $Jobs
      foreach($k in 'FlintCert','FlintJump','SwitchGate','Braid','BraidSum','BraidCode','BraidReal','TameTest','TameData'){lc $k}
      & ./parts.ps1 -Lean $bin -Folder tameparts -Jobs $Jobs
      foreach($k in 'TameCert','TameShift','TameRun','TameOptimal','Tricolor','EdgeTest','EdgeData'){lc $k}
      & ./parts.ps1 -Lean $bin -Folder edgeparts -Jobs $Jobs
      foreach($k in 'EdgeCert','Endcap','EndcapData','EdgeBill','EdgeLower','EdgeClock'){lc $k}
      foreach($s in 'Peel','Elbow','Switch','Stencil','Pairs','Sharp','Diamond','DiamondRate','TwoBills','Frobenius','Parity','Hubs','ChessParity'){lc "./market/$s"}
      lc ClockPrice
      lc HarborTest; lc HarborData
      & ./parts.ps1 -Lean $bin -Folder harborparts -Jobs $Jobs
      foreach($k in 'HarborCert','HarborNear','HarborWindow','HarborLift','HarborEntry','HarborPost','HarborWhite','HarborMoves','HarborClock','HarborMeter','HarborReply','PulseMoves','Pulse','BrimData','BrimCert','BrimAttack','BrimTurn','BrimExact','BrimBare','BrimArray','BrimPrice','Hinges','HingeModel','BrimRank','BrimOpen','BrimStrip'){lc $k}
      . ./finish.ps1
    }
    if($Stage -ne 'Bound'){lc TempoAudit}
  }
  "$Stage OK $($timer.Elapsed.TotalSeconds.ToString('f2'))s"
} finally {
  $env:LEAN_PATH=$oldLean
  $env:LEAN_NUM_THREADS=$oldThreads
  Pop-Location
}
