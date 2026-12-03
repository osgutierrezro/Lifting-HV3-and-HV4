# ============================================================================
#  HV4 - 04: correction terms in the cleft objects
#
#  What it checks:  condition (eq:delta-t) of the general pattern of
#     Lemma lem:cleft-Ek-HV4, written with the braided coaction rho:
#
#         rho(t) = t (x) 1  +  1 (x) r      in  E_k (x) B_k ,
#
#     for the strata whose relation r is NOT primitive in T(HV4):
#       step k = 6:  r = x14^2         t = y14^2 - lambda4 y14        (E_5 (x) B_5)
#       step k = 7:  r = r'_2, r'_3    t = t'_2, t'_3                  (E_6 (x) B_6)
#       step k = 8:  r = u             t = u~                          (E_7 (x) B_7)
#     For G'_0,...,G'_4 nothing is needed: those r are primitive in T(HV4).
#
#  What rho is:  rho(y_i) = y_i (x) 1 + 1 (x) x_i, extended as a braided
#     algebra map:  (a (x) b)(c (x) d) = a (g_b . c) (x) b d,  where g_b is
#     the degree of b.  On the left: E_k (relations deformed by the lambdas).
#     On the right: B_k (undeformed relations).  See [AG-tour, §4.8].
#
#  How it is checked:  we compute rho(t) - t (x) 1 - 1 (x) r; the right factor
#     is written in a basis of B_k (normal form with respect to a Groebner
#     basis of the previous strata) and each left coefficient is reduced with
#     a Groebner basis of E_k.  The identity holds if everything is 0.
#     The script also tries t WITHOUT correction, to show where it is needed.
#
#  Notation:  in the code the y_i are also written x1,...,x5.
#  Technical detail:  GBNP orders monomials according to the order of the
#     generators.  With the order x1,...,x5 the Groebner basis of E_5 does
#     not terminate; with the order x4, x5, x1, x2, x3 it takes seconds.
#     Hence the "letter" j of the free algebra is x_{L2X[j]}, L2X = [4,5,1,2,3].
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# GAP functions are written in several lines for readability;
# this joins them into a single line before sending them to GAP.
def define(code):
    gap.eval(" ".join(code.split()))

# ===========================================================================
# 0. CHOOSE THE CASE  (change only this line)
#    q2 = q1^(-2).  By eq:parameters-HV4:
#       "A" :  q1 = -1  ->  lambda0,...,lambda6 free
#       "B" :  q1 =  1  ->  lambda0,...,lambda6 free, except lambda4 = 0
#       "C" :  q1 =  i  ->  only lambda0 free
#       "D" :  q1 = -i  ->  only lambda0 free
#    For any other q1 all the lambdas are 0: there is nothing to correct.
# ===========================================================================
CASE = "A"

# ---------------------------------------------------------------------------
# 1. Field of coefficients: Q(i)(lambda0,...,lambda6)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(CF(4), ["lambda0","lambda1","lambda2","lambda3","lambda4","lambda5","lambda6"]);;')
gap.eval('L := IndeterminatesOfFunctionField(R);;')
free = {"A": [0,1,2,3,4,5,6], "B": [0,1,2,3,5,6], "C": [0], "D": [0]}[CASE]
q1_value = {"A": "-1", "B": "1", "C": "E(4)", "D": "-E(4)"}[CASE]
for k in range(7):
    gap.eval(f'lambda{k} := L[{k+1}];;' if k in free else f'lambda{k} := Zero(R);;')
gap.eval('q1 := ' + q1_value + ' * One(R);;')
gap.eval('q2 := q1^-2;;')

# ---------------------------------------------------------------------------
# 2. Free algebra.  Letters in the order x4, x5, x1, x2, x3 (see above).
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x4 := gens[2];; x5 := gens[3];; x1 := gens[4];; x2 := gens[5];; x3 := gens[6];;')
gap.eval('L2X := [4, 5, 1, 2, 3];;')          # letter j is x_{L2X[j]}
gap.eval('xs := [x4, x5, x1, x2, x3];;')      # xs[j] = letter j

# ---------------------------------------------------------------------------
# 3. Action of the degrees g_k on x1,...,x5 (eq:G-action-HV4), written as in
#    the paper: imgX[k] = [g_k.x1, ..., g_k.x5].  Then reordered by letters.
# ---------------------------------------------------------------------------
gap.eval('imgX := [];;')
gap.eval('imgX[1] := [ -x1, -x3, -x2, x5, q2*x4 ];;')
gap.eval('imgX[2] := [ -x3, -x2, -x1, x5, q2*x4 ];;')
gap.eval('imgX[3] := [ -x2, -x1, -x3, x5, q2*x4 ];;')
gap.eval('imgX[4] := [ q1*x2, q1*x3, q1*x1, -x4, -x5 ];;')
gap.eval('imgX[5] := [ q1*x3, q1*x1, q1*x2, -x4, -x5 ];;')
# Turns a list [h.x1,...,h.x5] into the order of the letters
define('''
ByLetters := function(img)
  return List(L2X, i -> img[i]);
end;
''')
gap.eval('degree := List([1..5], j -> ByLetters(imgX[L2X[j]]));;')

# ---------------------------------------------------------------------------
# 4. Auxiliary functions
# ---------------------------------------------------------------------------
# Applies the element of G given by img = [h.x1,...,h.x5] to a polynomial p.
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

# Braided coaction rho(p) = sum of  left (x) word.
# It is returned as [words, lefts]: rho(p) = sum lefts[i] (x) words[i].
# For each monomial we use  rho(m x_a) = rho(m) (x_a (x) 1 + 1 (x) x_a)  with
#   (left (x) word)(x_a (x) 1) = left (g_word . x_a) (x) word
#   (left (x) word)(1 (x) x_a) = left (x) word x_a
define('''
Coaction := function(p)
  local np, words, lefts, t, terms, a, newterms, pair, img, k, pos;
  np := GP2NP(p);
  words := []; lefts := [];
  for t in [1..Length(np[1])] do
    terms := [ [np[2][t] * one, []] ];
    for a in np[1][t] do
      newterms := [];
      for pair in terms do
        img := xs[a];
        for k in Reversed(pair[2]) do img := ActG(degree[k], img); od;
        Add(newterms, [pair[1] * img, pair[2]]);
        Add(newterms, [pair[1], Concatenation(pair[2], [a])]);
      od;
      terms := newterms;
    od;
    for pair in terms do
      pos := Position(words, pair[2]);
      if pos = fail then Add(words, pair[2]); Add(lefts, pair[1]);
      else lefts[pos] := lefts[pos] + pair[1]; fi;
    od;
  od;
  return [words, lefts];
end;
''')

# Checks  rho(t) = t (x) 1 + 1 (x) r  in  E (x) B.
#   GBE = Groebner basis of E (deformed relations, on the left)
#   GBB = Groebner basis of B (undeformed relations, on the right)
# Returns the list of left-over terms: [reduced left part, word].
define('''
CheckCoaction := function(t, r, GBE, GBB)
  local C, words, lefts, npr, i, basis, coefs, nf, j, pos, left_over, lft;
  C := Coaction(t);
  words := C[1]; lefts := C[2];
  Add(words, []); Add(lefts, -t);
  npr := GP2NP(r);
  for i in [1..Length(npr[1])] do
    Add(words, npr[1][i]); Add(lefts, -npr[2][i] * one);
  od;
  basis := []; coefs := [];
  for i in [1..Length(words)] do
    nf := StrongNormalFormNP([[words[i]], [One(R)]], GBB);
    for j in [1..Length(nf[1])] do
      pos := Position(basis, nf[1][j]);
      if pos = fail then Add(basis, nf[1][j]); Add(coefs, nf[2][j] * lefts[i]);
      else coefs[pos] := coefs[pos] + nf[2][j] * lefts[i]; fi;
    od;
  od;
  left_over := [];
  for j in [1..Length(basis)] do
    lft := StrongNormalFormNP(GP2NP(coefs[j]), GBE);
    if lft <> [[],[]] then Add(left_over, [NP2GP(lft, F), basis[j]]); fi;
  od;
  return left_over;
end;
''')

import re

def test(expr_t, expr_r, gbE, gbB):
    """Returns (holds, lambdas): whether rho(t) = t (x) 1 + 1 (x) r, and
    otherwise which lambdas appear in the left-over terms."""
    gap.eval(f'left_over := CheckCoaction({expr_t}, {expr_r}, {gbE}, {gbB});;')
    if gap.eval('left_over = [];') == "true":
        return True, []
    text = gap.eval('left_over;')
    lambdas = sorted(set(re.findall(r"lambda(\d)", text)))
    return False, ["lambda" + k for k in lambdas]

def line(text, result):
    holds, lambdas = result
    if holds:
        state = "YES"
    else:
        state = "NO" + (f"  (left-over terms with {', '.join(lambdas)})" if lambdas else "")
    print(f"   {text:.<52s} {state}")
    return holds

# ---------------------------------------------------------------------------
# 5. Elements (§4 and §7.2)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - x5*x2;;')
gap.eval('x34 := x3*x4 - x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - q2*x4*x2;;')
gap.eval('x35 := x3*x5 - q2*x4*x3;;')
gap.eval('x134 := x1*x34 - q1^-1*x34*x1;;')
gap.eval('x214 := x2*x14 - q1^-1*x14*x2;;')
gap.eval('s  := x4*x5 + x5*x4;;')
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('R1 := x14 + q1*x35;;  R2 := x24 + q1*x15;;  R3 := x34 + q1*x25;;')
gap.eval('rp2 := x14*x24 + x34*x14 + x24*x34;;')
gap.eval('rp3 := x14*x34 + x24*x14 + x34*x24;;')
gap.eval('u  := x134*x214 + x214*x134;;')
# Corrections of step k = 7 (§7.2):
#   t'_2 = r'_2 - lambda4 (y14 + y24 + y34)
#   t'_3 = q2^(-1) g.t'_2  (with g.x14 = -x15, g.x24 = -x35, g.x34 = -x25)
gap.eval('tp2 := rp2 - lambda4*(x14 + x24 + x34);;')
gap.eval('tp3 := q2^-1*(x15*x35 + x25*x15 + x35*x25 + lambda4*(x15 + x25 + x35));;')
# Correction of step k = 8, with Y = y4 + q1 y5 and {a,b} = ab + ba:
#   u~ = u_y - (2/3) lambda3 ( {y134, Y} - {y214, Y} ) + lambda4 D,
#   D  = - (5/6) {y134, y1} - (8/3) {y214, y1} + 2 {y134, y2} + (3/2) {y214, y2}
#        - (1/3) y134 y3 + (1/3) y3 y214 - (1/3) lambda4 y1 y2 + (2/3) lambda4 y1 y3.
# If lambda4 = 0 (q1 = 1), D disappears; if also lambda3 = 0 (q1 = +-i), u~ = u_y.
gap.eval('Y := x4 + q1*x5;;')
define('''
Anticomm := function(a, b)
  return a*b + b*a;
end;
''')
gap.eval('D := - 5/6*Anticomm(x134, x1) - 8/3*Anticomm(x214, x1) + 2*Anticomm(x134, x2) + 3/2*Anticomm(x214, x2) '
         '- 1/3*x134*x3 + 1/3*x3*x214 - 1/3*lambda4*x1*x2 + 2/3*lambda4*x1*x3;;')
gap.eval('utilde := u - 2/3*lambda3*(Anticomm(x134, Y) - Anticomm(x214, Y)) + lambda4*D;;')

# The formulas in LaTeX
tex_t6 = r"t = y_{14}^2-\lambda_4\,y_{14}"
tex_t7 = r"t'_2 = r'_2-\lambda_4\,(y_{14}+y_{24}+y_{34}),\qquad t'_3 = q_2^{-1}\,g\cdot t'_2"
tex_u = (r"\tilde u = u_y-\tfrac{2}{3}\lambda_3\big(y_{134}Y+Yy_{134}-y_{214}Y-Yy_{214}\big)"
         r"+\lambda_4\,D,\qquad Y=y_4+q_1y_5," "\n      "
         r"D = -\tfrac56\{y_{134},y_1\}-\tfrac83\{y_{214},y_1\}+2\{y_{134},y_2\}+\tfrac32\{y_{214},y_2\}"
         r"-\tfrac13\,y_{134}y_3+\tfrac13\,y_3y_{214}-\tfrac13\lambda_4\,y_1y_2+\tfrac23\lambda_4\,y_1y_3,"
         "\n      " r"\text{where } \{a,b\}=ab+ba.")
tex_u_B = r"\tilde u = u_y-\tfrac{2}{3}\lambda_3\big(y_{134}Y+Yy_{134}-y_{214}Y-Yy_{214}\big),\qquad Y=y_4+y_5"

# ---------------------------------------------------------------------------
# 6. The algebras E_k (deformed relations) and B_k (undeformed)
# ---------------------------------------------------------------------------
gap.eval('relB5 := [x4^2, x5^2, s, x1^2, x2^2, x3^2, r2, r3, R1, R2, R3];;')
gap.eval('relB6 := Concatenation(relB5, [x14^2]);;')
gap.eval('relB7 := Concatenation(relB6, [rp2, rp3]);;')
gap.eval('relE5 := [x4^2 - lambda0*one, x5^2 - lambda0*one, s - lambda1*one, '
         'x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, R1 - lambda4*one, R2 - lambda4*one, R3 - lambda4*one];;')
gap.eval('relE6 := Concatenation(relE5, [x14^2 - lambda4*x14 - lambda5*one]);;')
gap.eval('relE7 := Concatenation(relE6, [tp2 - lambda6*one, tp3 - lambda6*one]);;')

print("Computing Groebner bases ...")
gap.eval('GBE5 := SGrobner(GP2NPList(relE5));;')
gap.eval('GBE6 := SGrobner(GP2NPList(relE6));;')
gap.eval('GBE7 := SGrobner(GP2NPList(relE7));;')
gap.eval('GBB5 := SGrobnerTrunc(GP2NPList(relB5), 4, [1,1,1,1,1]);;')
gap.eval('GBB6 := SGrobnerTrunc(GP2NPList(relB6), 4, [1,1,1,1,1]);;')
gap.eval('GBB7 := SGrobnerTrunc(GP2NPList(relB7), 6, [1,1,1,1,1]);;')
for name in ['GBE5', 'GBE6', 'GBE7', 'GBB5', 'GBB6', 'GBB7']:
    gap.eval(f'if IsRecord({name}) then {name} := {name}.G; fi;')

# ---------------------------------------------------------------------------
# 7. Results
# ---------------------------------------------------------------------------
print("=" * 76)
print(f" HV4 - correction terms        case {CASE}:  q1 = {q1_value.replace('E(4)', 'i')}")
print("=" * 76)

print("\nStep k = 6   (stratum G'_5,  r = x14^2;  in E_5 (x) B_5)")
print("   Does rho(t) = t (x) 1 + 1 (x) r hold?")
line("without correction:  t = y14^2", test("x14^2", "x14^2", "GBE5", "GBB5"))
if line("with correction:     t = y14^2 - lambda4 y14", test("x14^2 - lambda4*x14", "x14^2", "GBE5", "GBB5")):
    print("      " + tex_t6)

print("\nStep k = 7   (stratum G'_6,  r = r'_2, r'_3;  in E_6 (x) B_6)")
print("   Does rho(t) = t (x) 1 + 1 (x) r hold?")
line("without correction:  t = r'_2", test("rp2", "rp2", "GBE6", "GBB6"))
ok2 = line("with correction:     t = t'_2", test("tp2", "rp2", "GBE6", "GBB6"))
ok3 = line("with correction:     t = t'_3", test("tp3", "rp3", "GBE6", "GBB6"))
if ok2 and ok3:
    print("      " + tex_t7)

print("\nStep k = 8   (stratum G'_7,  r = u;  in E_7 (x) B_7)")
print("   Does rho(t) = t (x) 1 + 1 (x) r hold?")
if line("without correction:  t = u_y", test("u", "u", "GBE7", "GBB7")):
    print("      no correction is needed in this case:  u~ = u_y")
elif line("with correction:     t = u~", test("utilde", "u", "GBE7", "GBB7")):
    print("      " + (tex_u_B if CASE == "B" else tex_u))

# Action of G on u~:  h.u~ = chi_u(h) u~, with chi_u = chi^4 chi45:
#   chi_u(g) = q2,  chi_u(eps) = 1,  chi_u(z) = q1^4.
gap.eval('img_g   := ByLetters([ -x1, -x3, -x2, x5, q2*x4 ]);;')
gap.eval('img_eps := ByLetters([ x2, x3, x1, x4, x5 ]);;')
gap.eval('img_z   := ByLetters([ q1*x1, q1*x2, q1*x3, -x4, -x5 ]);;')
chi_u = {"g": "q2", "eps": "1", "z": "q1^4"}
inv = all(gap.eval(f'StrongNormalFormNP(GP2NP(ActG(img_{h}, utilde) - ({c})*utilde), GBE7) = [[],[]];') == "true"
          for h, c in chi_u.items())
print()
line("action of G:  h.u~ = chi_u(h) u~ in E_7", (inv, []))
