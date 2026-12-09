#!/usr/bin/env bash
# Run every verification script and record the combined output in verify/output.txt.
# Usage:  pip install -r verify/requirements.txt && bash verify/run_all.sh
# Exit status is nonzero if any script reports a failure.
# Expected total runtime: about 10 minutes on one core (almost all of it in verify_certificates.py:
# curve A 1-2 minutes, curve B 5-8 minutes).
set -u
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
out=output.txt
status=0
{
  echo "# Verification run for \"Proof of Z.-W. Sun's type X series for 1/pi\""
  echo "# $($PY --version 2>&1), sympy $($PY -c 'import sympy; print(sympy.__version__)'), mpmath $($PY -c 'import mpmath; print(mpmath.__version__)'), python-flint $($PY -c 'import flint; print(flint.__version__)')"
  echo "# started $(date -u '+%Y-%m-%d %H:%M:%S') UTC"
} > "$out"
for script in verify_statements.py verify_certificates.py verify_modular.py verify_cm.py verify_assembly.py ../paper_check.py; do
  {
    echo
    echo "################################################################################"
    echo "### $script"
    echo "################################################################################"
  } >> "$out"
  start=$(date +%s)
  if "$PY" "$script" >> "$out" 2>&1; then
    echo "OK    $script"
  else
    echo "FAIL  $script"
    status=1
  fi
  echo "### wall time for $script: $(( $(date +%s) - start )) s" >> "$out"
done
{
  echo
  if [ "$status" -eq 0 ]; then echo "SUMMARY: all scripts passed"; else echo "SUMMARY: FAILURES (see above)"; fi
  echo "PASS lines: $(grep -c '^PASS' "$out")    FAIL lines: $(grep -c '^FAIL' "$out")"
} >> "$out"
tail -n 2 "$out"
exit "$status"
