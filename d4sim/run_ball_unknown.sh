#!/bin/bash
# Resumable queue, ball frequency set and fixed taper. nu unknown, plus finite-N predictions.
cd "$(dirname "$0")"
done_log() { [ -f "$1" ] && [ $(grep -c "alpha^2=" "$1") -ge 2 ]; }
for m in 16 24 32; do
  r=200; [ $m = 32 ] && r=100
  done_log ball_live_unknown_m$m.out || python3 -u alpha_d4_unknown_nu.py $m $r > ball_live_unknown_m$m.out 2>&1
  done_log ball_predict_m$m.out || python3 -u predict_unknown_nu.py $m > ball_predict_m$m.out 2>&1
done
done_log ball_live_unknown_m32.out && echo DONE > ball_unknown_done.out
