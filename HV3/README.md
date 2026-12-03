# HV3

Scripts for the Nichols algebra B(HV3) and its liftings (§3 and §6 of the paper).

* Field: Q(ω)(q1) or Q(ω)(λ1,…,λ6), where ω is a primitive cube root of 1 and q2 = q1⁻².
* Generators x1, x2, x3 (basis of V1) and x4, x5 (basis of V2).

## Scripts and results

| Script | Result in the paper | What it checks | Cases |
|---|---|---|---|
| `01_relations_in_J.py` | Lemma `lem:first-presentation` | Every relation of G is zero in B(HV3) (iterated skew derivations) | q1 free |
| `02_presentation.py` | Theorem `thm:presentation`, Algorithm `alg:redundant-relations` | dim T(HV3)/⟨G⟩ = 2304, Hilbert series, every relation of G is essential, for every q1 ≠ 0 | q1 free |
| `03_G_action.py` | Lemma `lemma:S-discard-prmitive-trivial`, §6.1 | g_r · r = r for r in G; action of g, ε, z on the strata G_0,…,G_6 | q1 free |
| `04_corrections.py` | Lemma `lem:cleft-Ek`, eq. `eq:u-tilde-def` | ρ(t) = t⊗1 + 1⊗r for t = y14² − λ4 y14 and t = ũ (without/with correction); ũ is G-invariant | q1 = −1, q1 = 1 |
| `05a_nonvanishing_E6.py` | Lemma `lem:cleft-Ek` (non-vanishing) | E_6(λ) ≠ 0 for every λ | q1 = −1, q1 = 1 |
| `05b_nonvanishing_E7_dimension.py` | Definition `def:E-lambda`, Lemma `lem:cleft-E` | E(λ) = E_7(λ) ≠ 0 and dim E(λ) = 2304 for every λ | q1 = −1, q1 = 1 |
| `06_u_normal.py` | Lemma `lem:u-normal` | (ad_c x_k)(u) = 0 in B_6, k = 1,…,5 | q1 free |
| `07_hat_a.py` | §6.3, eq. `eq:hat-a`, Remark `rem:hat-a5` | â5 (consistency and formula of the remark); â6 as reference | q1 = −1, q1 = 1 |

## Choosing the case

In 04, 05a, 05b and 07 change the line

```python
CASE = "q1=-1"
```

| `CASE` | q1 | Free parameters |
|---|---|---|
| `"q1=-1"` | −1 | λ1,…,λ6 |
| `"q1=1"`  | 1  | λ1,…,λ6, with λ4 = 0 |

For any other value of q1 all the λ's vanish and there is nothing to deform.

## Main formulas checked

Correction of the top relation (Y = y4 + q1 y5):

$$\tilde u = u_y-\tfrac{\lambda_3}{1-\omega}(y_{124}Y+Yy_{124})-\tfrac{\lambda_3}{1-\omega^2}(y_{134}Y+Yy_{134})-2\omega\lambda_4(y_{124}y_1+y_1y_{124}).$$

Deformed relation of the stratum G_5:

$$\hat a_5 = a_{14}^2-\lambda_4a_{14}-\lambda_1\lambda_2(1-g_1^2)\,g_4^2 .$$

The output of every script is in [`outputs/`](outputs/).
