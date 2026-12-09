#!/usr/bin/env bash
# Run every verification script and record the combined output in verify/output.txt.
# Usage:  pip install -r verify/requirements.txt && bash verify/run_all.sh
# Exit status is nonzero if any script reports a failure.
set -u
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
out=output.txt
status=0
{
  echo "# Verification run for 'A proof of a conjecture of Z.-W. Sun on a series involving binom(4k,k) and harmonic numbers'"
  echo "# $($PY --version 2>&1), sympy $($PY -c 'import sympy; print(sympy.__version__)'), mpmath $($PY -c 'import mpmath; print(mpmath.__version__)')"
} > "$out"
for script in verify_conjecture.py verify_proof_T_minus1.py verify_family.py verify_independent.py ../paper_check.py; do
  {
    echo
    echo "################################################################################"
    echo "### $script"
    echo "################################################################################"
  } >> "$out"
  if "$PY" "$script" >> "$out" 2>&1; then
    echo "OK    $script"
  else
    echo "FAIL  $script"
    status=1
  fi
done
{
  echo
  if [ "$status" -eq 0 ]; then echo "SUMMARY: all scripts passed"; else echo "SUMMARY: FAILURES (see above)"; fi
  echo "PASS lines: $(grep -c '^PASS' "$out")    FAIL lines: $(grep -c '^FAIL' "$out")"
} >> "$out"
tail -n 2 "$out"
exit "$status"
