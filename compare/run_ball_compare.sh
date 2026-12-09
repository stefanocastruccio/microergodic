#!/bin/bash
# Resumable queue for the comparison and d=1 studies with the ball frequency set (Theorem 5).
cd "$(dirname "$0")"
grep -q "m= 48" ball_live_phi_d2.out 2>/dev/null || python3 -u phi_d2.py 16,32,48 500 > ball_live_phi_d2.out 2>&1
grep -q "alpha^2= 64.0" ball_live_d5_m8.out 2>/dev/null || python3 -u alpha_d5.py 8 100 > ball_live_d5_m8.out 2>&1
grep -q "alpha^2= 64.0" ball_live_d5_m12.out 2>/dev/null || python3 -u alpha_d5.py 12 100 > ball_live_d5_m12.out 2>&1
cd ../verify
grep -q "n= 8192" ball_an_mc_06.out 2>/dev/null || python3 -u an_mc.py 0.6 2000 > ball_an_mc_06.out 2>&1
grep -q "n= 8192" ball_an_mc_075.out 2>/dev/null || python3 -u an_mc.py 0.75 2000 > ball_an_mc_075.out 2>&1
echo DONE > ../compare/ball_compare_done.out
