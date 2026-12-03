# ============================================================================
#  HV3 - 05a: E_6(lambda) is not zero  (Lemma lem:cleft-Ek, "Non-vanishing")
#
#  What it checks:  1 does not belong to the ideal defining E_6(lambda), i.e.
#     E_6(lambda) != 0, for EVERY value of the parameters of the chosen case.
#     Since E_1 ->> E_2 ->> ... ->> E_6 are surjective, this gives E_k != 0
#     for every k <= 6.
#
#  How it is checked:
#    (1) We compute a Groebner basis J of the ideal, with the lambdas as
#        indeterminates (field Q(omega)(lambda1,...,lambda5)).
#    (2) If no element of J is constant, 1 is not in the ideal.
#    (3) For this to hold after SPECIALIZING the lambdas to arbitrary numbers,
#        we check that every element of J is monic and has coefficients that
#        are POLYNOMIALS in the lambdas (no denominators).  Then the whole
#        computation specializes without dividing by zero.
#
#  Definition of E_6 (§6.2):  in the y_i (written here x1,...,x5),
#     E_1:  y4^2, y5^2                     E_2:  s - lambda1
#     E_3:  y_i^2 - lambda2                E_4:  r_2, r_3 - lambda3
#     E_5:  P_i - lambda4                  E_6:  w_i^2 - lambda4 w_i - lambda5
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# ===========================================================================
# 0. CHOOSE THE CASE  (change only this line)
#    By eq:parameters, all the lambdas are 0 unless q1 = 1 or q1 = -1
#    (and with lambda = 0, E_6 = B_6 != 0).
#       "q1=-1" :  lambda1,...,lambda5 free
#       "q1=1"  :  lambda1,...,lambda5 free, except lambda4 = 0
# ===========================================================================
CASE = "q1=-1"

# ---------------------------------------------------------------------------
# 1. Field of coefficients: Q(omega)(lambda1,...,lambda5)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(CF(3), ["lambda1","lambda2","lambda3","lambda4","lambda5"]);;')
gap.eval('L := IndeterminatesOfFunctionField(R);;')
gap.eval('lambda1 := L[1];; lambda2 := L[2];; lambda3 := L[3];; lambda5 := L[5];;')
if CASE == "q1=-1":
    gap.eval('q1 := -One(R);;')
    gap.eval('lambda4 := L[4];;')
else:
    gap.eval('q1 := One(R);;')
    gap.eval('lambda4 := Zero(R);;')
gap.eval('w  := E(3) * One(R);;')       # omega
gap.eval('q2 := q1^-2;;')

# ---------------------------------------------------------------------------
# 2. Free algebra with generators x1,...,x5  (= y1,...,y5)
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x1 := gens[2];; x2 := gens[3];; x3 := gens[4];; x4 := gens[5];; x5 := gens[6];;')

# ---------------------------------------------------------------------------
# 3. Elements (§3 and §6.1)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - w*x5*x2;;')
gap.eval('x34 := x3*x4 - w^2*x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - w^2*q2*x4*x2;;')
gap.eval('x35 := x3*x5 - w*q2*x4*x3;;')
gap.eval('s  := x4*x5 + x5*x4;;')
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('P1 := x14 + q1*x15;;')
gap.eval('P2 := w*(x24 + w*q1*x25);;')
gap.eval('P3 := w^2*(x34 + w^2*q1*x35);;')
gap.eval('w1 := x14;; w2 := w*x24;; w3 := w^2*x34;;')

# ---------------------------------------------------------------------------
# 4. The ideal defining E_6
# ---------------------------------------------------------------------------
gap.eval('rels := [ x4^2, x5^2, '
         's - lambda1*one, '
         'x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, '
         'P1 - lambda4*one, P2 - lambda4*one, P3 - lambda4*one, '
         'w1^2 - lambda4*w1 - lambda5*one, w2^2 - lambda4*w2 - lambda5*one, w3^2 - lambda4*w3 - lambda5*one ];;')

# ---------------------------------------------------------------------------
# 5. Groebner basis and checks
# ---------------------------------------------------------------------------
print("Computing the Groebner basis of E_6 ...")
gap.eval('J := SGrobner(GP2NPList(rels));;')
gap.eval('if IsRecord(J) then J := J.G; fi;')

one_outside = gap.eval('StrongNormalFormNP(GP2NP(one), J) <> [[],[]];') == "true"
no_constants = gap.eval('ForAll(J, p -> p[1][1] <> []);') == "true"
monic = gap.eval('ForAll(J, p -> IsOne(p[2][1]));') == "true"
polynomial = gap.eval('ForAll(J, p -> ForAll(p[2], c -> IsOne(DenominatorOfRationalFunction(c))));') == "true"

def line(text, ok):
    print(f"   {text:.<62s} {'YES' if ok else 'NO'}")

print("=" * 76)
print(f" HV3 - non-vanishing of E_6(lambda)        case: {CASE}")
print("=" * 76)
print(f"   Groebner basis J with {gap.eval('Length(J);')} elements.")
line("no element of J is constant (1 is not in the ideal)", one_outside and no_constants)
line("every element of J is monic", monic)
line("coefficients of J are polynomials in the lambdas", polynomial)
print()
if one_outside and no_constants and monic and polynomial:
    print("   => E_6(lambda) != 0 for EVERY value of the lambdas in this case,")
    print("      hence E_k(lambda) != 0 for every k <= 6.")
else:
    print("   => Check the lines above marked NO.")
