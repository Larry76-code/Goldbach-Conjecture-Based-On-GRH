# Sequential build of the GHProof library (Windows / PowerShell).
$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")
$lake = if ($env:LAKE) { $env:LAKE } else { "lake" }
$mods = @("GHProof.Ladder","GHProof.E1E6","GHProof.FiniteCore","GHProof.BlockIdentity","GHProof.Newton","GHProof.Compression","GHProof.CycleClasses","GHProof.PositiveSublemmas","GHProof.CrossMap","GHProof.Reduction","GHProof.Statement","GHProof.PairedExplicit","GHProof.WeilIdentity","GHProof.PSD","GHProof.W1Sufficiency","GHProof.W1Spec")
$rob = New-Object System.Text.UTF8Encoding($false)
$all = New-Object System.Text.StringBuilder
foreach ($m in $mods) {
    Write-Host "==> build $m"
    $out = & $lake build $m 2>&1 | Out-String
    $code = $LASTEXITCODE
    [void]$all.Append("==> $m exit=$code" + [Environment]::NewLine + $out)
    if ($code -ne 0) { [IO.File]::WriteAllText("build.log", $all.ToString(), $rob); throw "FAILED: $m" }
}
Write-Host "==> build GHProof (library root)"
$out = & $lake build GHProof 2>&1 | Out-String
$code = $LASTEXITCODE
[void]$all.Append("==> GHProof exit=$code" + [Environment]::NewLine + $out)
[IO.File]::WriteAllText("build.log", $all.ToString(), $rob)
if ($code -ne 0) { throw "FAILED: GHProof" }
Write-Host "==> build complete"