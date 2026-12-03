# ============================================================================
#  HV3 - 04: correction terms in the cleft objects
#
#  What it checks:  condition (eq:delta-t) of the general pattern of
#     Lemma lem:cleft-Ek, written with the braided coaction rho:
#
#         rho(t) = t (x) 1  +  1 (x) r      in  E_k (x) B_k ,
#
#     for the two strata whose relation r is NOT primitive in T(HV3):
#       (1) step k = 6:  r = x14^2,   t = y14^2 - lambda4 y14      (E_5 (x) B_5)
#       (2) step k = 7:  r = u,       t = u~  (eq:u-tilde-def)      (E_6 (x) B_6)
#     For the strata G_0,...,G_4 nothing is needed: r is primitive in T(HV3).
#
#  What rho is:  rho(y_i) = y_i (x) 1 + 1 (x) x_i, extended as a braided
#     algebra map:  (a (x) b)(c (x) d) = a (g_b . c) (x) b d,  where g_b is
#     the degree of b.  On the left we work in E_k (the y_i, with the relations
#     deformed by the lambdas); on the right in B_k (the x_i, with the
#     undeformed relations).  See [AG-tour, §4.8].
#
#  How it is checked:  we compute rho(t) - t (x) 1 - 1 (x) r; the right factor
#     is written in a basis of B_k (normal form with respect to a Groebner
#     basis of the previous strata) and each left coefficient is reduced with
#     a Groebner basis of E_k.  The identity holds if everything is 0.
#
#  Why a correction is needed:  the script also tries t WITHOUT correction
#     (y14^2 and u_y); there some terms with lambda3 / lambda4 are left over.
#
#  Parameters:  the lambdas are indeterminates.  Choose the case of q1 below.
#     Notation: in the code the y_i are also written x1,...,x5 (the left and
#     right factors live in the same free algebra).
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# GAP functions are written in several lines for readability;
# this joins them into a single line before sending them to GAP.
def define(code):
    gap.eval(" ".join(code.split()))

# ===========================================================================
# 0. CHOOSE THE CASE  (change only this line)
#    By eq:parameters, all the lambdas are 0 unless q2 = 1, i.e. q1 = 1 or
#    q1 = -1.  With lambda = 0 there is nothing to correct.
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
gap.eval('q2 := q1^-2;;')               # q2 = q1^(-2) = 1

# ---------------------------------------------------------------------------
# 2. Free algebra with generators x1,...,x5
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x1 := gens[2];; x2 := gens[3];; x3 := gens[4];; x4 := gens[5];; x5 := gens[6];;')
gap.eval('xs := [x1, x2, x3, x4, x5];;')

# ---------------------------------------------------------------------------
# 3. Action of the degrees g_k on the generators (eq:G-action)
# ---------------------------------------------------------------------------
gap.eval('degree := [];;')
gap.eval('degree[1] := [ -x1, -x3, -x2, x5,     q2*x4 ];;')
gap.eval('degree[2] := [ -x3, -x2, -x1, w*x5,   w^2*q2*x4 ];;')
gap.eval('degree[3] := [ -x2, -x1, -x3, w^2*x5, w*q2*x4 ];;')
gap.eval('degree[4] := [ q1*x1, q1*x2, q1*x3, -x4, -x5 ];;')
gap.eval('degree[5] := degree[4];;')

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
# 5. Elements (§3 and §6.2)
# ---------------------------------------------------------------------------
gap.eval('x14 := x1*x4 - x5*x1;;')
gap.eval('x24 := x2*x4 - w*x5*x2;;')
gap.eval('x34 := x3*x4 - w^2*x5*x3;;')
gap.eval('x15 := x1*x5 - q2*x4*x1;;')
gap.eval('x25 := x2*x5 - w^2*q2*x4*x2;;')
gap.eval('x35 := x3*x5 - w*q2*x4*x3;;')
gap.eval('x124 := x1*x24 - w*q1*q2*x34*x1;;')
gap.eval('x134 := x1*x34 - w^2*q1*q2*x24*x1;;')
gap.eval('s  := x4*x5 + x5*x4;;')
gap.eval('r2 := x1*x2 + x3*x1 + x2*x3;;')
gap.eval('r3 := x1*x3 + x2*x1 + x3*x2;;')
gap.eval('P1 := x14 + q1*x15;;')
gap.eval('P2 := w*(x24 + w*q1*x25);;')
gap.eval('P3 := w^2*(x34 + w^2*q1*x35);;')
gap.eval('w1 := x14;; w2 := w*x24;; w3 := w^2*x34;;')
gap.eval('u  := x124*x134 + x134*x124;;')

# ---------------------------------------------------------------------------
# 6. The algebras E_5, E_6 (deformed relations) and B_5, B_6 (undeformed)
# ---------------------------------------------------------------------------
gap.eval('relB5 := [x4^2, x5^2, s, x1^2, x2^2, x3^2, r2, r3, P1, P2, P3];;')
gap.eval('relB6 := Concatenation(relB5, [w1^2, w2^2, w3^2]);;')
gap.eval('relE5 := [x4^2, x5^2, s - lambda1*one, x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, P1 - lambda4*one, P2 - lambda4*one, P3 - lambda4*one];;')
gap.eval('relE6 := Concatenation(relE5, [w1^2 - lambda4*w1 - lambda5*one, '
         'w2^2 - lambda4*w2 - lambda5*one, w3^2 - lambda4*w3 - lambda5*one]);;')

print("Computing Groebner bases ...")
gap.eval('GBE5 := SGrobner(GP2NPList(relE5));;')
gap.eval('GBE6 := SGrobner(GP2NPList(relE6));;')
gap.eval('GBB5 := SGrobnerTrunc(GP2NPList(relB5), 4, [1,1,1,1,1]);;')   # up to the degree of x14^2
gap.eval('GBB6 := SGrobnerTrunc(GP2NPList(relB6), 6, [1,1,1,1,1]);;')   # up to the degree of u
for name in ['GBE5', 'GBE6', 'GBB5', 'GBB6']:
    gap.eval(f'if IsRecord({name}) then {name} := {name}.G; fi;')

# ---------------------------------------------------------------------------
# 7. The correction u~ (eq:u-tilde-def), with Y = y4 + q1 y5:
#    u~ = u_y - lambda3/(1-w) (y124 Y + Y y124) - lambda3/(1-w^2) (y134 Y + Y y134)
#             - 2 w lambda4 (y124 y1 + y1 y124)
#    (if lambda4 = 0, i.e. in the case q1 = 1, the last term disappears)
# ---------------------------------------------------------------------------
gap.eval('Y := x4 + q1*x5;;')
gap.eval('utilde := u - lambda3/(1 - w)*(x124*Y + Y*x124) - lambda3/(1 - w^2)*(x134*Y + Y*x134) '
         '- 2*w*lambda4*(x124*x1 + x1*x124);;')

# The formulas in LaTeX
tex_t6 = r"t = y_{14}^2-\lambda_4\,y_{14}"
tex_u = (r"\tilde u = u_y-\tfrac{\lambda_3}{1-\omega}\big(y_{124}Y+Yy_{124}\big)"
         r"-\tfrac{\lambda_3}{1-\omega^2}\big(y_{134}Y+Yy_{134}\big)"
         r"-2\omega\lambda_4\big(y_{124}y_1+y_1y_{124}\big),\qquad Y=y_4+q_1y_5")

# ---------------------------------------------------------------------------
# 8. Results
# ---------------------------------------------------------------------------
print("=" * 76)
print(f" HV3 - correction terms        case: {CASE}")
print("=" * 76)

print("\nStep k = 6   (stratum G_5,  r = x14^2;  in E_5 (x) B_5)")
print("   Does rho(t) = t (x) 1 + 1 (x) r hold?")
line("without correction:  t = y14^2", test("x14^2", "x14^2", "GBE5", "GBB5"))
if line("with correction:     t = y14^2 - lambda4 y14", test("x14^2 - lambda4*x14", "x14^2", "GBE5", "GBB5")):
    print("      " + tex_t6)

print("\nStep k = 7   (stratum G_6,  r = u;  in E_6 (x) B_6)")
print("   Does rho(t) = t (x) 1 + 1 (x) r hold?")
line("without correction:  t = u_y", test("u", "u", "GBE6", "GBB6"))
if line("with correction:     t = u~", test("utilde", "u", "GBE6", "GBB6")):
    print("      " + tex_u)

# Action of G: since q2 = 1 and q1^4 = 1, chi_u is trivial, so h.u~ = u~.
gap.eval('img_g   := [ -x1, -x3, -x2, x5, q2*x4 ];;')
gap.eval('img_eps := [ x2, x3, x1, w*x4, w^2*x5 ];;')
gap.eval('img_z   := [ q1*x1, q1*x2, q1*x3, -x4, -x5 ];;')
inv = all(gap.eval(f'StrongNormalFormNP(GP2NP(ActG(img_{h}, utilde) - utilde), GBE6) = [[],[]];') == "true"
          for h in ["g", "eps", "z"])
print()
line("action of G:  g.u~ = eps.u~ = z.u~ = u~ in E_6", (inv, []))
