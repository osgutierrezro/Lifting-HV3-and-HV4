# ============================================================================
#  HV4 - 05a: E_7(lambda) is not zero  (Lemma lem:cleft-Ek-HV4, "Non-vanishing")
#
#  What it checks:  1 does not belong to the ideal defining E_7(lambda), i.e.
#     E_7(lambda) != 0, for EVERY value of the parameters of the chosen case.
#     Since E_1 ->> E_2 ->> ... ->> E_7 are surjective, this gives E_k != 0
#     for every k <= 7.  (E_7 is not finite dimensional: the last stratum
#     G'_7 = {u} is still missing; see 05b for E_8.)
#
#  How it is checked:
#    (1) We compute a Groebner basis J of the ideal, with the lambdas as
#        indeterminates (field Q(i)(lambda0,...)).
#    (2) If no element of J is constant, 1 is not in the ideal.
#    (3) For this to hold after SPECIALIZING the lambdas to arbitrary numbers,
#        we check that every element of J is monic and has coefficients that
#        are POLYNOMIALS in the lambdas (no denominators).  Then the whole
#        computation specializes without dividing by zero.
#
#  Definition of E_7 (§7.2):  in the y_i (written here x1,...,x5),
#     E_1:  y4^2 - lambda0, y5^2 - lambda0     E_2:  s - lambda1
#     E_3:  y_i^2 - lambda2                    E_4:  r_2, r_3 - lambda3
#     E_5:  R_i - lambda4                      E_6:  y14^2 - lambda4 y14 - lambda5
#     E_7:  t'_2 - lambda6,  t'_3 - lambda6
#
#  Technical detail:  GBNP orders monomials according to the order of the
#     generators; with the order x4, x5, x1, x2, x3 the Groebner basis takes
#     seconds (with x1,...,x5 it does not terminate).
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# ===========================================================================
# 0. CHOOSE THE CASE  (change only this line)
#    q2 = q1^(-2).  By eq:parameters-HV4:
#       "A" :  q1 = -1  ->  lambda0,...,lambda6 free
#       "B" :  q1 =  1  ->  lambda0,...,lambda6 free, except lambda4 = 0
#       "C" :  q1 =  i  ->  only lambda0 free
#       "D" :  q1 = -i  ->  only lambda0 free
#    For any other q1 all the lambdas are 0 and E_7 = B_7 != 0.
# ===========================================================================
CASE = "A"

# ---------------------------------------------------------------------------
# 1. Field of coefficients: Q(i)(lambda0,...,lambda6)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(CF(4), ["lambda0", "lambda1", "lambda2", "lambda3", "lambda4", "lambda5", "lambda6"]);;')
gap.eval('L := IndeterminatesOfFunctionField(R);;')
free = {"A": [0, 1, 2, 3, 4, 5, 6], "B": [0, 1, 2, 3, 5, 6], "C": [0], "D": [0]}[CASE]
q1_value = {"A": "-1", "B": "1", "C": "E(4)", "D": "-E(4)"}[CASE]
for k in range(7):
    gap.eval(f'lambda{k} := L[{k+1}];;' if k in free else f'lambda{k} := Zero(R);;')
gap.eval('q1 := ' + q1_value + ' * One(R);;')
gap.eval('q2 := q1^-2;;')

# ---------------------------------------------------------------------------
# 2. Free algebra.  Generators in the order x4, x5, x1, x2, x3 (see above).
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x4 := gens[2];; x5 := gens[3];; x1 := gens[4];; x2 := gens[5];; x3 := gens[6];;')

# ---------------------------------------------------------------------------
# 3. Elements (§4 and §7)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - x5*x2;;')
gap.eval('x34 := x3*x4 - x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - q2*x4*x2;;')
gap.eval('x35 := x3*x5 - q2*x4*x3;;')
gap.eval('s  := x4*x5 + x5*x4;;')
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('R1 := x14 + q1*x35;;  R2 := x24 + q1*x15;;  R3 := x34 + q1*x25;;')
gap.eval('rp2 := x14*x24 + x34*x14 + x24*x34;;')
#   t'_2 = r'_2 - lambda4 (y14 + y24 + y34);   t'_3 = q2^(-1) g.t'_2
gap.eval('tp2 := rp2 - lambda4*(x14 + x24 + x34);;')
gap.eval('tp3 := q2^-1*(x15*x35 + x25*x15 + x35*x25 + lambda4*(x15 + x25 + x35));;')

# ---------------------------------------------------------------------------
# 4. The ideal defining E_7
# ---------------------------------------------------------------------------
gap.eval('rels := [ x4^2 - lambda0*one, x5^2 - lambda0*one, '
         's - lambda1*one, '
         'x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, '
         'R1 - lambda4*one, R2 - lambda4*one, R3 - lambda4*one, '
         'x14^2 - lambda4*x14 - lambda5*one, '
         'tp2 - lambda6*one, tp3 - lambda6*one ];;')

# ---------------------------------------------------------------------------
# 5. Groebner basis and checks
# ---------------------------------------------------------------------------
print("Computing the Groebner basis of E_7 ...")
gap.eval('J := SGrobner(GP2NPList(rels));;')
gap.eval('if IsRecord(J) then J := J.G; fi;')

one_outside = gap.eval('StrongNormalFormNP(GP2NP(one), J) <> [[],[]];') == "true"
no_constants = gap.eval('ForAll(J, p -> p[1][1] <> []);') == "true"
monic = gap.eval('ForAll(J, p -> IsOne(p[2][1]));') == "true"
polynomial = gap.eval('ForAll(J, p -> ForAll(p[2], c -> IsOne(DenominatorOfRationalFunction(c))));') == "true"

def line(text, ok):
    print(f"   {text:.<62s} {'YES' if ok else 'NO'}")

print("=" * 76)
print(f" HV4 - non-vanishing of E_7(lambda)        case {CASE}:  q1 = {q1_value.replace('E(4)', 'i')}")
print("=" * 76)
print(f"   Groebner basis J with {gap.eval('Length(J);')} elements.")
line("no element of J is constant (1 is not in the ideal)", one_outside and no_constants)
line("every element of J is monic", monic)
line("coefficients of J are polynomials in the lambdas", polynomial)
print()
if one_outside and no_constants and monic and polynomial:
    print("   => E_7(lambda) != 0 for EVERY value of the lambdas in this case,")
    print("      hence E_k(lambda) != 0 for every k <= 7.")
else:
    print("   => Check the lines above marked NO.")
