# HV4 — outputs

Output of every script in [`HV4/`](../), obtained with GAP 4.13.1 and GBNP.
Files of scripts that depend on q1 carry the case in their name:
case A (q1 = −1), B (q1 = 1), C (q1 = i), D (q1 = −i).

| File | Script | Case | Result |
|---|---|---|---|
| `01_relations_in_J.txt` | 01 | q1 free | the 15 relations are in J |
| `02_presentation.txt` | 02 | q1 free | dim = 2304, Hilbert series as expected, the 15 relations are essential |
| `03_G_action.txt` | 03 | q1 free | all the identities hold |
| `04_corrections_caseA_q1=-1.txt` | 04 | A | corrections are needed in steps 6, 7 and 8 |
| `04_corrections_caseB_q1=1.txt` | 04 | B | correction is needed only in step 8 (λ4 = 0) |
| `04_corrections_caseC_q1=i.txt` | 04 | C | no correction is needed (λ3 = λ4 = 0) |
| `04_corrections_caseD_q1=-i.txt` | 04 | D | no correction is needed (λ3 = λ4 = 0) |
| `05a_nonvanishing_E7_case*.txt` | 05a | A, B, C, D | E_7(λ) ≠ 0 |
| `05b_nonvanishing_E8_dimension_case*.txt` | 05b | A, B, C, D | E(λ) ≠ 0, dim E(λ) = 2304 |
| `06_u_normal.txt` | 06 | q1 free | u is normal in B_7 |
| `07_hat_a_case*.txt` | 07 | A, B, C, D | â5 and â6 as in Remark `rem:hat-a5-HV4`; â7 printed (it vanishes in cases C and D) |

In the files of script 04, the lines "without correction … NO" are expected:
they show that the correction term is necessary.
