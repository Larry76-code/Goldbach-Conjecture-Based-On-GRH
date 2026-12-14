# One-command build + verification for GHProof (Windows / PowerShell).
$ErrorActionPreference = "Stop"
Set-Location (Join-Path $PSScriptRoot "..")
$lake = if ($env:LAKE) { $env:LAKE } else { "lake" }
$python = if ($env:PYTHON) { $env:PYTHON } else { "python" }
Write-Host "==> lake exe cache get"
try { & $lake exe cache get } catch { Write-Warning "cache download failed" }
& (Join-Path $PSScriptRoot "build_sequential.ps1")
if ($LASTEXITCODE -ne 0) { throw "build failed" }
Write-Host "==> verify (no sorry / standard axioms only)"
& $python scripts/verify_build.py --log build.log
if ($LASTEXITCODE -ne 0) { throw "verify_build failed" }
Write-Host "==> verify Arb certificates"
& $python scripts/verify_certs.py
if ($LASTEXITCODE -ne 0) { throw "verify_certs failed" }
Write-Host "==> ALL CHECKS PASSED"