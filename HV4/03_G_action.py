# ============================================================================
#  HV4 - 03: action of G on the relations and on the strata
#
#  What it checks:
#   (A) g_r . r = r for every relation r in G', where g_r is the degree of r.
#       This is used for generation in degree one
#       (Lemma lemma:S-discard-prmitive-trivial).
#   (B) The action of the generators g, eps, z of G on each stratum
#       G'_0,...,G'_7 (§7.1), as stated in the paper.
#
#  How to read the output:  each identity is followed by
#       "holds in T"                    it holds in T(HV4);
#       "holds modulo previous strata"  it holds in T(HV4)/<G'_0,...,G'_{k-1}>,
#                                       which is what is needed.
#
#  Parameters:  q1 is an indeterminate (field Q(q1)) and q2 = q1^(-2),
#               so the results hold for every q1 != 0.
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

# ---------------------------------------------------------------------------
# 3. Action of G on the generators
#    Each element of G is given by the list [h.x1, h.x2, h.x3, h.x4, h.x5].
#      g  :  x_i -> -x_{g.i} (g.1=1, g.2=3, g.3=2),  x4 -> x5,  x5 -> q2 x4
#      eps:  x_i -> x_{i+1},  x4 -> x4,  x5 -> x5
#      z  :  x_i -> q1 x_i,   x4 -> -x4, x5 -> -x5
#    Degrees of the generators of T(HV4) (eq:G-action-HV4):
#      g_1 = g,  g_2 = g eps,  g_3 = g eps^2,  g_4 = eps z,  g_5 = eps^2 z
# ---------------------------------------------------------------------------
gap.eval('img_g   := [ -x1, -x3, -x2, x5, q2*x4 ];;')
gap.eval('img_eps := [ x2, x3, x1, x4, x5 ];;')
gap.eval('img_z   := [ q1*x1, q1*x2, q1*x3, -x4, -x5 ];;')

gap.eval('degree := [];;')
gap.eval('degree[1] := [ -x1, -x3, -x2, x5, q2*x4 ];;')
gap.eval('degree[2] := [ -x3, -x2, -x1, x5, q2*x4 ];;')
gap.eval('degree[3] := [ -x2, -x1, -x3, x5, q2*x4 ];;')
gap.eval('degree[4] := [ q1*x2, q1*x3, q1*x1, -x4, -x5 ];;')
gap.eval('degree[5] := [ q1*x3, q1*x1, q1*x2, -x4, -x5 ];;')

# Applies the element of G given by "img" to a polynomial p
# (the group element acts letter by letter).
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

# Applies g_r (the degree of r) to r.  g_r is the product of the degrees of
# the letters of any monomial of r; they are applied from right to left.
define('''
ActDegree := function(r)
  local m, k, p;
  m := GP2NP(r)[1][1];
  p := r;
  for k in Reversed(m) do
    p := ActG(degree[k], p);
  od;
  return p;
end;
''')

# Is p = 0 in T?  If not, is p = 0 modulo the "previous" relations?
define('''
Check := function(p, previous, d)
  local GB;
  if IsZero(p) then return "holds in T"; fi;
  if previous = [] then return "FAILS"; fi;
  GB := SGrobnerTrunc(GP2NPList(previous), d, [1,1,1,1,1]);
  if IsRecord(GB) then GB := GB.G; fi;
  if StrongNormalFormNP(GP2NP(p), GB) = [[],[]] then
    return "holds modulo previous strata";
  fi;
  return "FAILS";
end;
''')

# ---------------------------------------------------------------------------
# 4. Elements appearing in the strata (§4 and §7.1)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - x5*x2;;')
gap.eval('x34 := x3*x4 - x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - q2*x4*x2;;')
gap.eval('x35 := x3*x5 - q2*x4*x3;;')
gap.eval('x134 := x1*x34 - q1^-1*x34*x1;;')
gap.eval('x214 := x2*x14 - q1^-1*x14*x2;;')

gap.eval('s  := x4*x5 + x5*x4;;')                       # G'_1
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')               # G'_3
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('R1 := x14 + q1*x35;;')                        # G'_4:  R_i = x_{i4} + q1 x_{(i+2)5}
gap.eval('R2 := x24 + q1*x15;;')
gap.eval('R3 := x34 + q1*x25;;')
gap.eval('rp2 := x14*x24 + x34*x14 + x24*x34;;')        # G'_6:  r'_2, r'_3
gap.eval('rp3 := x14*x34 + x24*x14 + x34*x24;;')
gap.eval('u  := x134*x214 + x214*x134;;')               # G'_7

# ---------------------------------------------------------------------------
# 5. The strata G'_0,...,G'_7:  (name, [(label, element)], total degree)
# ---------------------------------------------------------------------------
strata = [
    ("G'0", [("x4^2", "x4^2"), ("x5^2", "x5^2")],                              2),
    ("G'1", [("s", "s")],                                                      2),
    ("G'2", [("x1^2", "x1^2"), ("x2^2", "x2^2"), ("x3^2", "x3^2")],            2),
    ("G'3", [("r2", "r2"), ("r3", "r3")],                                      2),
    ("G'4", [("R1", "R1"), ("R2", "R2"), ("R3", "R3")],                        2),
    ("G'5", [("x14^2", "x14^2")],                                              4),
    ("G'6", [("r'2", "rp2"), ("r'3", "rp3")],                                  4),
    ("G'7", [("u", "u")],                                                      6),
]

# ---------------------------------------------------------------------------
# 6. Formulas of §7.1
#    Values of the characters on the generators g, eps, z:
#      chi   : -1, 1, q1          chi45 : q2, 1, 1
#      chi12 : q1^-1, 1, -q1      sgn   : -1, 1, 1
#      chi'_4: 1, 1, -1           chi'_5: q2, 1, -1
#    Action of G on the indices:
#      h.i on {1,2,3}:  g: 1->1, 2->3, 3->2 ;  eps: i -> i+1 ;  z: i -> i
#      h*i on {1,2,3}:  g: 1->2, 2->1, 3->3 ;  eps: i -> i+1 ;  z: i -> i
#      on {4,5}      :  g: 4<->5 ;             eps, z: fixed
#    formula[(stratum, generator)] = { label: (scalar, label of the image) }
# ---------------------------------------------------------------------------
formula = {
  # G'0:  h . x_k^2 = chi'_k^2(h) x_{h.k}^2
  ("G'0","g"):   {"x4^2": ("1", "x5^2"), "x5^2": ("q2^2", "x4^2")},
  ("G'0","eps"): {"x4^2": ("1", "x4^2"), "x5^2": ("1",    "x5^2")},
  ("G'0","z"):   {"x4^2": ("1", "x4^2"), "x5^2": ("1",    "x5^2")},
  # G'1:  h . s = chi45(h) s
  ("G'1","g"):   {"s": ("q2", "s")},
  ("G'1","eps"): {"s": ("1",  "s")},
  ("G'1","z"):   {"s": ("1",  "s")},
  # G'2:  h . x_i^2 = chi^2(h) x_{h.i}^2
  ("G'2","g"):   {"x1^2": ("1", "x1^2"), "x2^2": ("1", "x3^2"), "x3^2": ("1", "x2^2")},
  ("G'2","eps"): {"x1^2": ("1", "x2^2"), "x2^2": ("1", "x3^2"), "x3^2": ("1", "x1^2")},
  ("G'2","z"):   {"x1^2": ("q1^2", "x1^2"), "x2^2": ("q1^2", "x2^2"), "x3^2": ("q1^2", "x3^2")},
  # G'3:  h . r_i = chi^2(h) r_i       if sgn(h) = 1
  #       h . r_i = chi^2(h) r_{5-i}   if sgn(h) = -1
  ("G'3","g"):   {"r2": ("1", "r3"), "r3": ("1", "r2")},
  ("G'3","eps"): {"r2": ("1", "r2"), "r3": ("1", "r3")},
  ("G'3","z"):   {"r2": ("q1^2", "r2"), "r3": ("q1^2", "r3")},
  # G'4:  h . R_i = sgn chi12(h) R_{h*i}
  ("G'4","g"):   {"R1": ("-q1^-1", "R2"), "R2": ("-q1^-1", "R1"), "R3": ("-q1^-1", "R3")},
  ("G'4","eps"): {"R1": ("1", "R2"), "R2": ("1", "R3"), "R3": ("1", "R1")},
  ("G'4","z"):   {"R1": ("-q1", "R1"), "R2": ("-q1", "R2"), "R3": ("-q1", "R3")},
  # G'5:  h . x14^2 = chi12^2(h) x14^2
  ("G'5","g"):   {"x14^2": ("q1^-2", "x14^2")},
  ("G'5","eps"): {"x14^2": ("1",     "x14^2")},
  ("G'5","z"):   {"x14^2": ("q1^2",  "x14^2")},
  # G'6:  h . r'_i = chi12^2(h) r'_i       if sgn(h) = 1
  #       h . r'_i = chi12^2(h) r'_{5-i}   if sgn(h) = -1
  ("G'6","g"):   {"r'2": ("q1^-2", "r'3"), "r'3": ("q1^-2", "r'2")},
  ("G'6","eps"): {"r'2": ("1", "r'2"), "r'3": ("1", "r'3")},
  ("G'6","z"):   {"r'2": ("q1^2", "r'2"), "r'3": ("q1^2", "r'3")},
  # G'7:  h . u = chi^4 chi45(h) u
  ("G'7","g"):   {"u": ("q2",   "u")},
  ("G'7","eps"): {"u": ("1",    "u")},
  ("G'7","z"):   {"u": ("q1^4", "u")},
}

# ---------------------------------------------------------------------------
# 7. Verification
# ---------------------------------------------------------------------------
print("=" * 76)
print(" HV4 - action of G        (q1 free, q2 = q1^-2)")
print("=" * 76)
all_ok = True

print("(A)  g_r . r = r  for every relation r in G'")
gap.eval('rels := [x1^2, x2^2, x3^2, r2, r3, x4^2, x5^2, s, R1, R2, R3, x14^2, rp2, rp3, u];;')
names = ["x1^2", "x2^2", "x3^2", "r2", "r3", "x4^2", "x5^2", "s",
         "R1", "R2", "R3", "x14^2", "r'2", "r'3", "u"]
for k, name in enumerate(names):
    res = gap.eval(f'Check(ActDegree(rels[{k+1}]) - rels[{k+1}], [], 0);').strip('"')
    all_ok = all_ok and res != "FAILS"
    print(f"   {name:8s} {res}")

print("\n(B)  Action of g, eps, z on the strata")
previous = []          # relations of the strata already visited
for name, elements, d in strata:
    print(f"   Stratum {name}:")
    labels = dict(elements)
    for h in ["g", "eps", "z"]:
        for label, expr in elements:
            scalar, target = formula[(name, h)][label]
            image = f'ActG(img_{h}, {expr})'
            plist = "[" + ", ".join(previous) + "]"
            res = gap.eval(f'Check({image} - ({scalar})*{labels[target]}, {plist}, {d});').strip('"')
            all_ok = all_ok and res != "FAILS"
            identity = f"{h} . {label} = ({scalar}) {target}"
            print(f"      {identity:34s} {res}")
    previous += [expr for _, expr in elements]

print()
print("   => All the identities hold." if all_ok else "   => Check the lines marked FAILS.")
