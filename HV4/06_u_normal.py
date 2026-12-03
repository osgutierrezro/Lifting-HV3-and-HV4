# ============================================================================
#  HV4 - 06: u is "normal" in B_7  (Lemma lem:u-normal-HV4)
#
#  What it checks:  for every generator x_k, k = 1,...,5,
#
#         (ad_c x_k)(u) = x_k u - (g_k . u) x_k = 0      in B_7,
#
#     where u = x134 x214 + x214 x134 and B_7 = T(HV4)/<G'_0,...,G'_6>.
#     This is used in Lemma lem:cleft-E-HV4 (last step, Guenther (A)).
#
#  How it is checked:  the relations of B_7 are homogeneous, so a Groebner
#     basis truncated at the degree of (ad_c x_k)(u), which is 7, is enough.
#     Each (ad_c x_k)(u) is reduced and we check that it gives 0.
#
#  Parameters:  q1 is an indeterminate (field Q(q1)) and q2 = q1^(-2).
#     We also check that only powers of q1 appear as denominators in the
#     Groebner basis: then the result holds for EVERY q1 != 0.
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# GAP functions are written in several lines for readability;
# this joins them into a single line before sending them to GAP.
def define(code):
    gap.eval(" ".join(code.split()))

# ---------------------------------------------------------------------------
# 1. Field of coefficients: Q(q1)   (omega does not appear in HV4)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(Rationals, ["q1"]);;')
gap.eval('q1 := IndeterminatesOfFunctionField(R)[1];;')
gap.eval('q2 := q1^-2;;')               # q2 = q1^(-2)

# ---------------------------------------------------------------------------
# 2. Tensor algebra T(HV4) with generators x1,...,x5
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x1 := gens[2];; x2 := gens[3];; x3 := gens[4];; x4 := gens[5];; x5 := gens[6];;')
gap.eval('xs := [x1, x2, x3, x4, x5];;')

# ---------------------------------------------------------------------------
# 3. Action of the degrees g_k on the generators (eq:G-action-HV4)
#    degree[k] = [g_k.x1, ..., g_k.x5]
# ---------------------------------------------------------------------------
gap.eval('degree := [];;')
gap.eval('degree[1] := [ -x1, -x3, -x2, x5, q2*x4 ];;')
gap.eval('degree[2] := [ -x3, -x2, -x1, x5, q2*x4 ];;')
gap.eval('degree[3] := [ -x2, -x1, -x3, x5, q2*x4 ];;')
gap.eval('degree[4] := [ q1*x2, q1*x3, q1*x1, -x4, -x5 ];;')
gap.eval('degree[5] := [ q1*x3, q1*x1, q1*x2, -x4, -x5 ];;')

# Applies the element of G given by img = [h.x1,...,h.x5] to a polynomial p
# (it acts letter by letter).
define('''
ActG := function(img, p)
  local np, res, t;
  np := GP2NP(p);
  res := Zero(F);
  for t in [1..Length(np[1])] do
    if np[1][t] = [] then
      res := res + np[2][t] * one;
    else
      res := res + np[2][t] * Product(List(np[1][t], j -> img[j]));
    fi;
  od;
  return res;
end;
''')

# (ad_c x_k)(p) = x_k p - (g_k . p) x_k
define('''
AdC := function(k, p)
  return xs[k] * p - ActG(degree[k], p) * xs[k];
end;
''')

# ---------------------------------------------------------------------------
# 4. Elements (§4 and §7.1)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - x5*x2;;')
gap.eval('x34 := x3*x4 - x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - q2*x4*x2;;')
gap.eval('x35 := x3*x5 - q2*x4*x3;;')
gap.eval('x134 := x1*x34 - q1^-1*x34*x1;;')
gap.eval('x214 := x2*x14 - q1^-1*x14*x2;;')
gap.eval('u := x134*x214 + x214*x134;;')
gap.eval('s  := x4*x5 + x5*x4;;')
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('R1 := x14 + q1*x35;;  R2 := x24 + q1*x15;;  R3 := x34 + q1*x25;;')
gap.eval('rp2 := x14*x24 + x34*x14 + x24*x34;;')
gap.eval('rp3 := x14*x34 + x24*x14 + x34*x24;;')

# ---------------------------------------------------------------------------
# 5. B_7 = T(HV4)/<G'_0,...,G'_6>  (undeformed relations)
# ---------------------------------------------------------------------------
gap.eval('relB7 := [x4^2, x5^2, s, x1^2, x2^2, x3^2, r2, r3, R1, R2, R3, x14^2, rp2, rp3];;')
print("Computing the Groebner basis of B_7 (truncated at degree 7) ...")
gap.eval('GB := SGrobnerTrunc(GP2NPList(relB7), 7, [1,1,1,1,1]);;')
gap.eval('if IsRecord(GB) then GB := GB.G; fi;')

# Are the denominators of the coefficients only powers of q1?
only_powers = gap.eval('ForAll(GB, p -> ForAll(p[2], c -> '
                       'IsOne(DenominatorOfRationalFunction(c) / '
                       'q1^DegreeOfLaurentPolynomial(DenominatorOfRationalFunction(c)))));') == "true"

# ---------------------------------------------------------------------------
# 6. Results
# ---------------------------------------------------------------------------
def line(text, ok):
    print(f"   {text:.<58s} {'YES' if ok else 'NO'}")
    return ok

print("=" * 76)
print(" HV4 - u is normal in B_7:  is (ad_c x_k)(u) = 0 ?")
print("=" * 76)
all_zero = True
for k in range(1, 6):
    zero = gap.eval(f'StrongNormalFormNP(GP2NP(AdC({k}, u)), GB) = [[],[]];') == "true"
    all_zero = line(f"(ad_c x{k})(u) = 0 in B_7", zero) and all_zero
print()
line("denominators in the Groebner basis: only powers of q1", only_powers)
print()
if all_zero and only_powers:
    print("   => (ad_c x_k)(u) = 0 in B_7 for k = 1,...,5 and every q1 != 0,")
    print("      i.e. u is normal in B_7.")
else:
    print("   => Check the lines above marked NO.")
