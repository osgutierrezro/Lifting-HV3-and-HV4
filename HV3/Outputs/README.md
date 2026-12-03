# HV3 — outputs

Output of every script in [`HV3/`](../), obtained with GAP 4.13.1 and GBNP.
Files of scripts that depend on q1 carry the case in their name.

| File | Script | Case | Result |
|---|---|---|---|
| `01_relations_in_J.txt` | 01 | q1 free | the 15 relations are in J |
| `02_presentation.txt` | 02 | q1 free | dim = 2304, Hilbert series as expected, the 15 relations are essential |
| `03_G_action.txt` | 03 | q1 free | all the identities hold |
| `04_corrections_q1=-1.txt` | 04 | q1 = −1 | corrections are needed in steps 6 and 7; the corrected t satisfy ρ(t) = t⊗1 + 1⊗r |
| `04_corrections_q1=1.txt` | 04 | q1 = 1 | correction is needed only in step 7 (λ4 = 0) |
| `05a_nonvanishing_E6_q1=-1.txt` | 05a | q1 = −1 | E_6(λ) ≠ 0 |
| `05a_nonvanishing_E6_q1=1.txt` | 05a | q1 = 1 | E_6(λ) ≠ 0 |
| `05b_nonvanishing_E7_dimension_q1=-1.txt` | 05b | q1 = −1 | E(λ) ≠ 0, dim E(λ) = 2304 |
| `05b_nonvanishing_E7_dimension_q1=1.txt` | 05b | q1 = 1 | E(λ) ≠ 0, dim E(λ) = 2304 |
| `06_u_normal.txt` | 06 | q1 free | u is normal in B_6 |
| `07_hat_a_q1=-1.txt` | 07 | q1 = −1 | â5 as in Remark `rem:hat-a5`; â6 printed |
| `07_hat_a_q1=1.txt` | 07 | q1 = 1 | â5 as in Remark `rem:hat-a5`; â6 printed |

In the files of script 04, the lines "without correction … NO" are expected:
they show that the correction term is necessary.
