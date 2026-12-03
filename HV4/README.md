# HV4

Scripts for the Nichols algebra B(HV4) and its liftings (§4 and §7 of the paper).

* Field: Q(q1) or Q(i)(λ0,…,λ7), with q2 = q1⁻² (ω does not appear in HV4).
* Generators x1, x2, x3 (basis of V1) and x4, x5 (basis of V2).
* In scripts 04, 05a, 05b and 07 the generators of the free algebra are ordered
  x4, x5, x1, x2, x3: with the order x1,…,x5 the Gröbner basis of E_5 does not
  terminate, with this order it takes seconds.

## Scripts and results

| Script | Result in the paper | What it checks | Cases |
|---|---|---|---|
| `01_relations_in_J.py` | Lemma `lem:first-presentation-HV4` | Every relation of G′ is zero in B(HV4) (iterated skew derivations) | q1 free |
| `02_presentation.py` | Theorem `thm:presentation-HV4`, Algorithm `alg:redundant-relations` | dim T(HV4)/⟨G′⟩ = 2304, Hilbert series, every relation of G′ is essential, for every q1 ≠ 0 | q1 free |
| `03_G_action.py` | Lemma `lemma:S-discard-prmitive-trivial`, §7.1 | g_r · r = r for r in G′; action of g, ε, z on the strata G′_0,…,G′_7 | q1 free |
| `04_corrections.py` | Lemma `lem:cleft-Ek-HV4`, §7.2 | ρ(t) = t⊗1 + 1⊗r for t = y14² − λ4 y14, t′2, t′3 and ũ (without/with correction); action of G on ũ | A, B, C, D |
| `05a_nonvanishing_E7.py` | Lemma `lem:cleft-Ek-HV4` (non-vanishing) | E_7(λ) ≠ 0 for every λ | A, B, C, D |
| `05b_nonvanishing_E8_dimension.py` | Definition `def:E-lambda-HV4`, Lemma `lem:cleft-E-HV4` | E(λ) = E_8(λ) ≠ 0 and dim E(λ) = 2304 for every λ | A, B, C, D |
| `06_u_normal.py` | Lemma `lem:u-normal-HV4` | (ad_c x_k)(u) = 0 in B_7, k = 1,…,5 | q1 free |
| `07_hat_a.py` | §7.3, eq. `eq:hat-a-HV4`, Remark `rem:hat-a5-HV4` | â5 and â6 (consistency and formulas of the remark); â7 as reference | A, B, C, D |

## Choosing the case

In 04, 05a, 05b and 07 change the line

```python
CASE = "A"
```

| `CASE` | q1 | Free parameters |
|---|---|---|
| `"A"` | −1 | λ0,…,λ7 |
| `"B"` | 1  | λ0,…,λ7, with λ4 = 0 |
| `"C"` | i  | only λ0 |
| `"D"` | −i | only λ0 |

For any other value of q1 all the λ's vanish and there is nothing to deform.

## Main formulas checked

Corrections of the stratum G′_6:

$$t'_2 = r'_2-\lambda_4(y_{14}+y_{24}+y_{34}),\qquad t'_3 = q_2^{-1}\,g\cdot t'_2 .$$

Correction of the top relation (Y = y4 + q1 y5, {a,b} = ab + ba):

$$\tilde u = u_y-\tfrac{2}{3}\lambda_3\big(\{y_{134},Y\}-\{y_{214},Y\}\big)+\lambda_4 D,$$

$$D = -\tfrac56\{y_{134},y_1\}-\tfrac83\{y_{214},y_1\}+2\{y_{134},y_2\}+\tfrac32\{y_{214},y_2\}-\tfrac13 y_{134}y_3+\tfrac13 y_3y_{214}-\tfrac13\lambda_4 y_1y_2+\tfrac23\lambda_4 y_1y_3 .$$

In cases C and D (λ3 = λ4 = 0) no correction is needed: ũ = u_y.

Deformed relations:

$$\hat a_5 = a_{14}^2-\lambda_4a_{14}+\lambda_0q_1\big(a_1a_2\,g_4^2+q_1^2\,a_3a_2\,g_5^2\big)-\lambda_1\lambda_2q_1^2(1-g_1^2)\,g_4g_5,$$

$$\hat a_6 = t'_2(a)+\lambda_0\lambda_3q_1(1-g_1g_3)\,g_4^2+3\lambda_0\lambda_2q_1^3(1-g_1^2)\,g_5^2-\lambda_1\lambda_3q_1^2(1-g_1g_2)\,g_4g_5 .$$

The output of every script is in [`outputs/`](outputs/).
