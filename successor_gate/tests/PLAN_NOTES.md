# Differences from TEST_DESIGN.md, decided during the trial and before the lock

- "Real" faults taught in the first 10% of training only were forgotten completely (16 of 16 networks), so the stand-in for a real fault is taught during the whole training, at 3% of the data.
- More networks than planned (4,352 instead of about 1,600), because 16 train side by side in about a minute.
- Working at least 90% of the time instead of 95%, and accuracy at least 97% instead of within one point: planting costs these networks some accuracy, and the stricter rule would have thrown away whole recipes.
- Six recipes instead of five; one of them planted from the first step. A kind of fault that no copy carries was added.
- Networks are trained and examined 16 or 8 at a time in one process, not one process each. Every number is computed for each network separately and nothing passes between them.
- Test 4 (drills for the stop) is not run. The prototype's stop works exactly when a halt reaches four of ten seats, so a drill would only return the faults that we choose to put in. It needs a stop made of people and machines.

# Found after the runs (30 December 2026)

- The real count is 4,512 networks for Tests 1 to 3 (not 4,352) and 656 for test A.
- "3%" and "10%" of the data are 3 and 12 of the 128 examples in a step: 2.3% and 9.4%. The 6% of `L2` is 5.5%.
- `hide`, `L7`, and `calm` trained for 2,000 steps, all others for 1,500. `PLAN_A.md` does not say so. Clean networks trained for 2,000 steps, made afterward by the checker, set off `weights` and `fresh`.
- Three jobs of width 256 were skipped by the queue (each of two Macs held a marker that the other had the job). They were run on 29 December, 19:38 PST, unchanged, before any analysis of Test 3.
- **A silent error on two Macs.** On m41 and m42 (Apple M4 Pro, torch 2.13.0, graphics chip) every batch of width 256 (27 of 27) has numbers of `inside` for the first layer that are the same for all networks of the batch. No batch from the M1 Max and M2 Ultra Macs has this (75 of width 256). All saved networks from m41 and m42 (72 batches, all widths) were examined again on m21 and m22 with the same code and seeds (`recheck.py`, `compare_re.py`), with ten sound batches from m11 and m12 as a control. The first numbers stay in `main/` and `mainA/`; `main_re/` and `mainA_re/` hold the corrected set.
