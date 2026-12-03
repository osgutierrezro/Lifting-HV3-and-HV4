# ============================================================================
#  HV3 - 01: the relations of the set G hold in the Nichols algebra
#
#  What it checks:  every relation r of the set G (Theorem thm:presentation)
#                   is zero in B(HV3); that is, r belongs to the ideal J(HV3).
#
#  How it is checked:  an element r of degree n > 0 is zero in B(HV3) if and
#                   only if all its skew derivations d_k(r), k = 1,...,5, are
#                   zero in B(HV3) (eq:skew-derivation).  We differentiate
#                   level by level until degree 0: r lies in J if and only if
#                   everything vanishes.  At each level only a basis of the
#                   span of the derivatives is kept (so the computation does
#                   not grow exponentially).
#
#  Parameters:     q1 is an indeterminate (field Q(omega)(q1)) and q2 = q1^(-2).
#                  The formulas only divide by powers of q1, so if the result
#                  is 0 as a rational function of q1, it holds for EVERY
#                  q1 different from 0.
#
#  Expected output:  "in J: true" for the 15 relations.
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# GAP functions are written on several lines for readability;
# this function joins them into a single line before sending them to GAP.
def define(code):
    gap.eval(" ".join(code.split()))

# ---------------------------------------------------------------------------
# 1. Field of coefficients: Q(omega)(q1)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(CF(3), ["t1"]);;')
gap.eval('t1 := IndeterminatesOfFunctionField(R)[1];;')
gap.eval('w  := E(3) * One(R);;')       # omega
gap.eval('q1 := t1;;')                  # q1
gap.eval('q2 := t1^-2;;')               # q2 = q1^(-2)

# ---------------------------------------------------------------------------
# 2. Tensor algebra T(HV3) with generators x1,...,x5
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x1 := gens[2];; x2 := gens[3];; x3 := gens[4];; x4 := gens[5];; x5 := gens[6];;')
gap.eval('xs := [x1, x2, x3, x4, x5];;')

# ---------------------------------------------------------------------------
# 3. Action of the degrees g_k on the generators (§2.6)
#    act[k][j] = g_k . x_j     (indices of V_1 taken modulo 3)
#      g_i . x_j = - x_{2j-i}          (i, j in {1,2,3})
#      g_i . x_4 = w^(i-1) x_5
#      g_i . x_5 = w^(2(i-1)) q2 x_4
#      g_4 = g_5 = z:  x_i -> q1 x_i,  x_4 -> -x_4,  x_5 -> -x_5
# ---------------------------------------------------------------------------
gap.eval('act := [];;')
gap.eval('act[1] := [ -x1, -x3, -x2, x5,          q2*x4 ];;')
gap.eval('act[2] := [ -x3, -x2, -x1, w*x5,        w^2*q2*x4 ];;')
gap.eval('act[3] := [ -x2, -x1, -x3, w^2*x5,      w*q2*x4 ];;')
gap.eval('act[4] := [ q1*x1, q1*x2, q1*x3, -x4,   -x5 ];;')
gap.eval('act[5] := act[4];;')

# ---------------------------------------------------------------------------
# 4. Auxiliary functions (they work with the NP format of GBNP:
#    a polynomial is [ [monomial1, monomial2, ...], [coef1, coef2, ...] ],
#    and a monomial is the list of indices of its letters, e.g. [1,4] = x1*x4).
# ---------------------------------------------------------------------------
# Monomial -> element of F
define('''
Mon := function(m)
  if m = [] then return one; fi;
  return Product(List(m, j -> xs[j]));
end;
''')
# g_k applied to a monomial (g_k acts letter by letter)
define('''
ActMon := function(k, m)
  if m = [] then return one; fi;
  return Product(List(m, j -> act[k][j]));
end;
''')
# Skew derivation d_k: delete each occurrence of x_k and let g_k act on what
# was to its right:  d_k(x_{a1}...x_{an}) = sum over s with a_s = k of
#                    x_{a1}...x_{a(s-1)} * g_k.(x_{a(s+1)}...x_{an})
define('''
SkewDerivation := function(k, p)
  local np, res, t, m, s;
  np := GP2NP(p);
  res := Zero(F);
  for t in [1..Length(np[1])] do
    m := np[1][t];
    for s in [1..Length(m)] do
      if m[s] = k then
        res := res + np[2][t] * Mon(m{[1..s-1]}) * ActMon(k, m{[s+1..Length(m)]});
      fi;
    od;
  od;
  return res;
end;
''')
# Basis of the span of a list of polynomials
define('''
SpanBasis := function(list)
  local nps, mons, mat, basis;
  list := Filtered(list, p -> not IsZero(p));
  if list = [] then return []; fi;
  nps   := List(list, GP2NP);
  mons  := Set(Concatenation(List(nps, np -> np[1])));
  mat   := List(nps, np -> List(mons, m -> Sum(Filtered([1..Length(np[1])], t -> np[1][t] = m), t -> np[2][t], Zero(R))));
  basis := BaseMat(mat);
  return List(basis, row -> Sum([1..Length(mons)], i -> row[i] * Mon(mons[i])));
end;
''')
# r lies in J  <=>  differentiating down to degree 0 always gives 0
define('''
InNicholsIdeal := function(r)
  local level;
  level := SpanBasis([r]);
  while level <> [] do
    if ForAny(level, p -> [] in GP2NP(p)[1]) then return false; fi;
    level := SpanBasis(Concatenation(List(level, p -> List([1..5], k -> SkewDerivation(k, p)))));
  od;
  return true;
end;
''')

# ---------------------------------------------------------------------------
# 5. The elements x_{ij} and x_{ij4} (§3)
#    x_{i4} = x_i x_4 - w^(i-1) x_5 x_i
#    x_{i5} = x_i x_5 - w^(2(i-1)) q2 x_4 x_i                        (eq:zij)
#    x_{ij4} = x_i x_{j4} - w^(j-i) q1 q2 x_{(2j-i)4} x_i            (eq:xij4)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - w*x5*x2;;')
gap.eval('x34 := x3*x4 - w^2*x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - w^2*q2*x4*x2;;')
gap.eval('x35 := x3*x5 - w*q2*x4*x3;;')
gap.eval('x124 := x1*x24 - w*q1*q2*x34*x1;;')
gap.eval('x134 := x1*x34 - w^2*q1*q2*x24*x1;;')

# ---------------------------------------------------------------------------
# 6. The set G:  relations (rel1)-(rel8)
# ---------------------------------------------------------------------------
G = [
    ("x1^2",                 "x1^2"),                                  # (rel1)
    ("x2^2",                 "x2^2"),
    ("x3^2",                 "x3^2"),
    ("x4^2",                 "x4^2"),
    ("x5^2",                 "x5^2"),
    ("x1x2+x3x1+x2x3",       "x1*x2 + x3*x1 + x2*x3"),                 # (rel2)
    ("x1x3+x2x1+x3x2",       "x1*x3 + x2*x1 + x3*x2"),                 # (rel3)
    ("x4x5+x5x4",            "x4*x5 + x5*x4"),                         # (rel5)
    ("x14+q1 x15",           "x14 + q1*x15"),                          # (rel6)
    ("x24+w q1 x25",         "x24 + w*q1*x25"),
    ("x34+w^2 q1 x35",       "x34 + w^2*q1*x35"),
    ("x14^2",                "x14^2"),                                 # (rel7)
    ("x24^2",                "x24^2"),
    ("x34^2",                "x34^2"),
    ("x124x134+x134x124",    "x124*x134 + x134*x124"),                 # (rel8)
]

# ---------------------------------------------------------------------------
# 7. Verification
# ---------------------------------------------------------------------------
print("HV3: is every relation of G zero in B(HV3)?  (q1 free, q2 = q1^-2)")
for name, expr in G:
    print(f"  {name:22s} in J: " + gap.eval('InNicholsIdeal(' + expr + ');'))
