#!/bin/bash
# Resumable queue, ball frequency set |k| <= 0.8 pi/h and fixed taper (Theorem 5). nu known.
cd "$(dirname "$0")"
done_log() { [ -f "$1" ] && [ $(grep -c "alpha^2=" "$1") -ge 2 ]; }
done_log ball_live_known_m16.out || python3 -u alpha_d4.py 16 400 1 > ball_live_known_m16.out 2>&1
done_log ball_live_known_m24.out || python3 -u alpha_d4.py 24 300 1 > ball_live_known_m24.out 2>&1
done_log ball_live_known_m32.out || python3 -u alpha_d4.py 32 150 1 > ball_live_known_m32.out 2>&1
done_log ball_live_known_m40.out || python3 -u alpha_d4.py 40 100 1 > ball_live_known_m40.out 2>&1
done_log ball_live_known_m40.out && echo DONE > ball_known_done.out
