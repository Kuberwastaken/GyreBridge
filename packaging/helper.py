"""Frozen command dispatcher for the portable demo."""
import os
import runpy
import sys

if len(sys.argv)<2 or sys.argv[1] not in ('issue','test_bundle','test_reports','audit'):
    raise SystemExit("expected issue, test_bundle, test_reports or audit")
sys.argv.pop(0)
if getattr(sys, 'frozen', False):
    # Keep the bootloader library directory out of subprocesses.
    if 'LD_LIBRARY_PATH_ORIG' in os.environ:
        os.environ['LD_LIBRARY_PATH'] = os.environ['LD_LIBRARY_PATH_ORIG']
    else:
        os.environ.pop('LD_LIBRARY_PATH', None)
runpy.run_module(sys.argv[0], run_name='__main__')
