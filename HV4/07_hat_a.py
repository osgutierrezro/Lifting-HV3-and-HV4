# ============================================================================
#  HV4 - 07: the deformed relations hat a_k of the liftings
#             (§7.3, eq:hat-a-HV4 and Remark rem:hat-a5-HV4)
#
#  What it computes:  the element hat a_k of L_k(lambda) defined by
#
#        hat a_k (x) 1 = delta_k(t) - g_r (x) t,
#
#     where delta_k is the left coaction of A_k (eq:delta-left-HV4):
#        delta(y_i) = a_i (x) 1 + g_i (x) y_i,     delta(h) = h (x) h.
#     The lifting then has the relation  hat a_k = lambda (1 - g_r).
#     Three steps are computed:
#       - hat a_5, from t = y14^2 - lambda4 y14   (Remark rem:hat-a5-HV4);
#       - hat a_6, from t = t'_2                   (Remark rem:hat-a5-HV4);
#       - hat a_7, from t = u~                     (for reference).
#
#  How it is computed:
#    (1) delta(t) is expanded; the right factor is reduced in E_k (Groebner
#        basis of the deformed relations) and we keep the part whose right
#        factor is 1; then g_r (x) (constant term of t in E_k) is subtracted.
#    (2) The left factor lives in L_k = T(HV4)#kG / <r(a) = lambda_r (1-g_r)>.
#        Its parts of degree 4, 3, 2 are written using products u r(a) v of
#        the quadratic relations, which are replaced by lambda_r (1 - g_r).
#    (3) For hat a_5 and hat a_6 we also check consistency (the left factors
#        of the terms with right factor != 1 cancel in L_k) and compare with
#        the formulas of Remark rem:hat-a5-HV4.
#    (4) For hat a_7 the expression is printed in LaTeX.  It is correct in L_7,
#        but not necessarily the simplest one (the reduction does not use the
#        degree-4 relations defining L_7), so consistency is not checked there.
#
#  Elements of G:  written as eps^b g^a z^c
#     (g_1 = g, g_2 = g eps, g_3 = g eps^2, g_4 = eps z, g_5 = eps^2 z),
#     with the rules  g eps = eps^2 g,  z central,  eps^3 = 1.
#
#  Technical detail:  as in 04 and 05, the generators are in the order
#     x4, x5, x1, x2, x3 (with x1,...,x5 the Groebner basis of E_5 does not
#     terminate); the "letter" j is x_{L2X[j]}, with L2X = [4,5,1,2,3].
# ============================================================================

gap = gap   # interface with GAP (for instance, from SageMath)

gap.eval('LoadPackage("GBNP");')

# GAP functions are written in several lines for readability;
# this joins them into a single line before sending them to GAP.
def define(code):
    gap.eval(" ".join(code.split()))

# ===========================================================================
# 0. CHOOSE THE CASE  (change only this line)
#       "A" :  q1 = -1  ->  lambda0,...,lambda6 free
#       "B" :  q1 =  1  ->  lambda0,...,lambda6 free, except lambda4 = 0
#       "C" :  q1 =  i  ->  only lambda0 free
#       "D" :  q1 = -i  ->  only lambda0 free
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
# 2. Free algebra.  The same letters are used for the a_i (left factor, in
#    L_k) and for the y_i (right factor, in E_k).  Order x4, x5, x1, x2, x3.
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x4 := gens[2];; x5 := gens[3];; x1 := gens[4];; x2 := gens[5];; x3 := gens[6];;')
gap.eval('L2X := [4, 5, 1, 2, 3];;')          # letter j is x_{L2X[j]}
gap.eval('xs := [x4, x5, x1, x2, x3];;')      # xs[j] = letter j

# ---------------------------------------------------------------------------
# 3. The group G.  An element eps^b g^a z^c is stored as [b, a, c].
#    Action of the generators (§2.7), written on x1,...,x5 as in the paper
#    and then reordered by letters.
# ---------------------------------------------------------------------------
define('''
ByLetters := function(img)
  return List(L2X, i -> img[i]);
end;
''')
gap.eval('img_g   := ByLetters([ -x1, -x3, -x2, x5, q2*x4 ]);;')
gap.eval('img_eps := ByLetters([ x2, x3, x1, x4, x5 ]);;')
gap.eval('img_z   := ByLetters([ q1*x1, q1*x2, q1*x3, -x4, -x5 ]);;')
#   degreeX[k] = g_k:  g_1 = g, g_2 = eps^2 g, g_3 = eps g, g_4 = eps z, g_5 = eps^2 z
gap.eval('degreeX := [ [0,1,0], [2,1,0], [1,1,0], [1,0,1], [2,0,1] ];;')
gap.eval('degree := ByLetters(degreeX);;')    # degree[j] = degree of letter j

# Global variables used by the functions below (filled in later).  They must
# be created first: otherwise GAP warns "Unbound global variable".
gap.eval('Qs := [];; Cands := [];; GBd := [];; Mons := [];; Mat := [];;')

# ---------------------------------------------------------------------------
# 4. Auxiliary functions
# ---------------------------------------------------------------------------
# Product in G:  eps^b g^a z^c * eps^b' g^a' z^c' = eps^(b + 2^a b') g^(a+a') z^(c+c')
define('''
GMul := function(h, k)
  return [ (h[1] + (2^h[2] mod 3) * k[1]) mod 3, h[2] + k[2], h[3] + k[3] ];
end;
''')
# Applies to a polynomial p the substitution x_j -> img[j]
define('''
Subst := function(img, p)
  local np, res, t;
  np := GP2NP(p); res := Zero(F);
  for t in [1..Length(np[1])] do
    if np[1][t] = [] then res := res + np[2][t] * one;
    else res := res + np[2][t] * Product(List(np[1][t], j -> img[j])); fi;
  od;
  return res;
end;
''')
# Action of h = eps^b g^a z^c  (first z, then g, then eps)
define('''
ActG := function(h, p)
  local i;
  for i in [1..h[3]] do p := Subst(img_z, p); od;
  for i in [1..h[2]] do p := Subst(img_g, p); od;
  for i in [1..h[1]] do p := Subst(img_eps, p); od;
  return p;
end;
''')
# Left coaction delta(t) = sum (left_pol * h) (x) right_word.
# Returns a list of [left_pol, h, right_word].
#   (P h (x) m)(a_i (x) 1)     = P (h . a_i) h (x) m
#   (P h (x) m)(g_i (x) y_i)   = P (h g_i) (x) m y_i
define('''
LeftCoaction := function(t)
  local np, k, terms, a, newterms, tr, res;
  np := GP2NP(t); res := [];
  for k in [1..Length(np[1])] do
    terms := [ [np[2][k] * one, [0,0,0], []] ];
    for a in np[1][k] do
      newterms := [];
      for tr in terms do
        Add(newterms, [tr[1] * ActG(tr[2], xs[a]), tr[2], tr[3]]);
        Add(newterms, [tr[1], GMul(tr[2], degree[a]), Concatenation(tr[3], [a])]);
      od;
      terms := newterms;
    od;
    Append(res, terms);
  od;
  return res;
end;
''')
# Collects the terms with the same group element: list of [h, polynomial]
define('''
Collect := function(lst)
  local hs, ps, x, p;
  hs := []; ps := [];
  for x in lst do
    p := Position(hs, x[1]);
    if p = fail then Add(hs, x[1]); Add(ps, x[2]); else ps[p] := ps[p] + x[2]; fi;
  od;
  return Filtered(List([1..Length(hs)], i -> [hs[i], NP2GP(CleanNP(GP2NP(ps[i])), F)]),
                  x -> not IsZero(x[2]));
end;
''')
# Part of degree d of a polynomial
define('''
DegreePart := function(p, d)
  local np, idx;
  np := CleanNP(GP2NP(p));
  idx := Filtered([1..Length(np[1])], t -> Length(np[1][t]) = d);
  return NP2GP([np[1]{idx}, np[2]{idx}], F);
end;
''')
# Word -> element of F
define('''
Word := function(m)
  if m = [] then return one; fi;
  return Product(List(m, j -> xs[j]));
end;
''')
# For d = 2, 3, 4, prepares the products u r_j v (u, v words, |u|+|v| = d-2)
# of the quadratic relations r_j = Qs[j][1], their matrix of coefficients, and
# a truncated Groebner basis of the r_j.
define('''
PrepareL := function()
  local d, k, u, v, j, lst, QM;
  Cands := []; GBd := []; Mons := []; Mat := [];
  for d in [2..4] do
    lst := [];
    for k in [0..d-2] do
      for u in Tuples([1..5], k) do
        for v in Tuples([1..5], d-2-k) do
          for j in [1..Length(Qs)] do Add(lst, [u, j, v]); od;
        od;
      od;
    od;
    Cands[d] := lst;
    QM := List(lst, c -> CleanNP(GP2NP(Word(c[1]) * Qs[c[2]][1] * Word(c[3]))));
    Mons[d] := Set(Concatenation(List(QM, q -> q[1])));
    Mat[d] := List(QM, q -> List(Mons[d], m -> Sum(Filtered([1..Length(q[1])], t -> q[1][t] = m), t -> q[2][t], Zero(R))));
    GBd[d] := SGrobnerTrunc(GP2NPList(List(Qs, q -> q[1])), d, [1,1,1,1,1]);
    if IsRecord(GBd[d]) then GBd[d] := GBd[d].G; fi;
  od;
end;
''')
# Coordinates of p (homogeneous of degree d, in the ideal) in the products u r_j v
define('''
CoordD := function(p, d)
  local np, T;
  np := CleanNP(GP2NP(p));
  T := List(Mons[d], m -> Sum(Filtered([1..Length(np[1])], t -> np[1][t] = m), t -> np[2][t], Zero(R)));
  return SolutionMat(Mat[d], T);
end;
''')
# Reduces in L_k, from degree 4 down to degree 2: the part of degree d is
# written as  remainder + sum c u r_j(a) v,  and each  u r_j(a) v h  is
# replaced by  lambda_j ( u v h - u (g_j . v) g_j h ).
define('''
ReduceL := function(lst)
  local d, out, x, pd, rem, c, i, u, j, v;
  for d in [4, 3, 2] do
    out := [];
    for x in lst do
      pd := DegreePart(x[2], d);
      if IsZero(pd) then Add(out, x); else
        rem := NP2GP(StrongNormalFormNP(GP2NP(pd), GBd[d]), F);
        c := CoordD(pd - rem, d);
        Add(out, [x[1], x[2] - pd + rem]);
        for i in [1..Length(c)] do
          if not IsZero(c[i]) then
            u := Word(Cands[d][i][1]); j := Cands[d][i][2]; v := Word(Cands[d][i][3]);
            Add(out, [x[1], c[i] * Qs[j][2] * u * v]);
            Add(out, [GMul(Qs[j][3], x[1]), -c[i] * Qs[j][2] * u * ActG(Qs[j][3], v)]);
          fi;
        od;
      fi;
    od;
    lst := Collect(out);
  od;
  return Filtered(lst, x -> not IsZero(x[2]));
end;
''')
# hat a - t(a), already reduced in L_k.  Returns [ new_terms, consistency ],
# where consistency = true if delta(t) - g_r (x) t only has right factor 1
# (for each right word m != 1, the left factor, reduced in L_k, must be
#  coef_m(t) g_r).
define('''
HatA := function(t, gr, GBE)
  local C, ones, rest, tr, nf, j, cst, cst2, nft, U, ok, m;
  C := LeftCoaction(t);
  ones := []; rest := [];
  for tr in C do
    nf := StrongNormalFormNP([[tr[3]], [One(R)]], GBE);
    for j in [1..Length(nf[1])] do
      if nf[1][j] = [] then Add(ones, [tr[2], nf[2][j] * tr[1]]);
      else Add(rest, [[tr[2], nf[1][j]], nf[2][j] * tr[1]]); fi;
    od;
  od;
  nft := StrongNormalFormNP(GP2NP(t), GBE);
  cst := Sum(Filtered([1..Length(nft[1])], j -> nft[1][j] = []), j -> nft[2][j], Zero(R));
  ok := true;
  for m in Set(List(rest, x -> x[1][2])) do
    U := ReduceL(Collect(List(Filtered(rest, x -> x[1][2] = m), x -> [x[1][1], x[2]])));
    j := Position(nft[1], m);
    if j = fail then cst2 := Zero(R); else cst2 := nft[2][j]; fi;
    U := ReduceL(Concatenation(U, [[gr, -cst2 * one]]));
    if not ForAll(U, x -> IsZero(x[2])) then ok := false; fi;
  od;
  U := ReduceL(Collect(Concatenation(ones, [[gr, -cst * one], [[0,0,0], -t]])));
  return [ Filtered(U, x -> not IsZero(x[2])), ok ];
end;
''')
# Equality of two lists of terms (after reducing in L_k)
define('''
EqualInL := function(A, B)
  return ForAll(ReduceL(Concatenation(A, List(B, x -> [x[1], -x[2]]))), x -> IsZero(x[2]));
end;
''')

# ---------------------------------------------------------------------------
# 5. Writing in LaTeX
# ---------------------------------------------------------------------------
import re

def tex_scalar(c):
    c = c.replace("E(4)", "i")
    c = re.sub(r"lambda(\d)", r"\\lambda_\1", c).replace("*", "")
    return c

def tex_group(h):
    b, a, c = h
    parts = []
    if b: parts.append(r"\epsilon" + (f"^{b}" if b > 1 else ""))
    if a: parts.append("g" + (f"^{a}" if a > 1 else ""))
    if c: parts.append("z" + (f"^{c}" if c > 1 else ""))
    return " ".join(parts) if parts else "1"

def tex_terms(gap_list):
    """Turns a GAP list of [h, polynomial] into a sum in LaTeX.
    Two constant terms c h1 and -c h2 are written together as c (h1 - h2)."""
    n = int(gap.eval(f'Length({gap_list});'))
    used, pieces = set(), []
    is_cst = [gap.eval(f'CleanNP(GP2NP({gap_list}[{i}][2]))[1] = [[]];') == "true" for i in range(1, n + 1)]
    for i in range(1, n + 1):
        if i in used:
            continue
        h = eval(gap.eval(f'{gap_list}[{i}][1];'))
        if is_cst[i - 1]:
            partner = next((j for j in range(i + 1, n + 1) if j not in used and is_cst[j - 1] and
                            gap.eval(f'IsZero({gap_list}[{i}][2] + {gap_list}[{j}][2]);') == "true"), None)
            c = tex_scalar(gap.eval(f'String(CleanNP(GP2NP({gap_list}[{i}][2]))[2][1]);').strip('"'))
            if partner:
                used.add(partner)
                h2 = eval(gap.eval(f'{gap_list}[{partner}][1];'))
                pieces.append(f"({c})\\,\\big({tex_group(h)} - {tex_group(h2)}\\big)")
            else:
                pieces.append(f"({c})\\,{tex_group(h)}")
            continue
        np = f'CleanNP(GP2NP({gap_list}[{i}][2]))'
        m = int(gap.eval(f'Length({np}[1]);'))
        summands = []
        for j in range(1, m + 1):
            mon = eval(gap.eval(f'{np}[1][{j}];'))
            coef = tex_scalar(gap.eval(f'String({np}[2][{j}]);').strip('"'))
            letters = "".join(f"a_{gap.eval(f'L2X[{k}];')}" for k in mon)
            summands.append(f"({coef})\\,{letters}" if letters else f"({coef})")
        pieces.append("\\big(" + " + ".join(summands) + "\\big)\\," + tex_group(h))
    return "\n          + ".join(pieces) if pieces else "0"

def line(text, ok):
    print(f"   {text:.<58s} {'YES' if ok else 'NO'}")
    return ok

# ---------------------------------------------------------------------------
# 6. Elements and algebras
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
gap.eval('tp2 := rp2 - lambda4*(x14 + x24 + x34);;')
gap.eval('tp3 := q2^-1*(x15*x35 + x25*x15 + x35*x25 + lambda4*(x15 + x25 + x35));;')
gap.eval('x134 := x1*x34 - q1^-1*x34*x1;;')
gap.eval('x214 := x2*x14 - q1^-1*x14*x2;;')
gap.eval('u := x134*x214 + x214*x134;;')
gap.eval('Y := x4 + q1*x5;;')
gap.eval('D := - 5/6*(x134*x1 + x1*x134) - 8/3*(x214*x1 + x1*x214) + 2*(x134*x2 + x2*x134) '
         '+ 3/2*(x214*x2 + x2*x214) - 1/3*x134*x3 + 1/3*x3*x214 '
         '- 1/3*lambda4*x1*x2 + 2/3*lambda4*x1*x3;;')
gap.eval('utilde := u - 2/3*lambda3*((x134*Y + Y*x134) - (x214*Y + Y*x214)) + lambda4*D;;')

# Quadratic relations of L_k:  [r, lambda_r, g_r]
gap.eval('Qs := [ [x4^2, lambda0, GMul(degreeX[4],degreeX[4])], [x5^2, lambda0, GMul(degreeX[5],degreeX[5])], '
         '[s, lambda1, GMul(degreeX[4],degreeX[5])], '
         '[x1^2, lambda2, GMul(degreeX[1],degreeX[1])], [x2^2, lambda2, GMul(degreeX[2],degreeX[2])], '
         '[x3^2, lambda2, GMul(degreeX[3],degreeX[3])], '
         '[r2, lambda3, GMul(degreeX[1],degreeX[2])], [r3, lambda3, GMul(degreeX[1],degreeX[3])], '
         '[R1, lambda4, GMul(degreeX[1],degreeX[4])], [R2, lambda4, GMul(degreeX[2],degreeX[4])], '
         '[R3, lambda4, GMul(degreeX[3],degreeX[4])] ];;')
gap.eval('PrepareL();')

# E_5, E_6, E_7 (deformed relations)
gap.eval('relE5 := [x4^2 - lambda0*one, x5^2 - lambda0*one, s - lambda1*one, '
         'x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, R1 - lambda4*one, R2 - lambda4*one, R3 - lambda4*one];;')
gap.eval('relE6 := Concatenation(relE5, [x14^2 - lambda4*x14 - lambda5*one]);;')
gap.eval('relE7 := Concatenation(relE6, [tp2 - lambda6*one, tp3 - lambda6*one]);;')
print("Computing the Groebner bases of E_5, E_6 and E_7 ...")
for k in [5, 6, 7]:
    gap.eval(f'GBE{k} := SGrobner(GP2NPList(relE{k}));;')
    gap.eval(f'if IsRecord(GBE{k}) then GBE{k} := GBE{k}.G; fi;')

# Group elements that appear
gap.eval('g4g4 := GMul(degreeX[4],degreeX[4]);;  g5g5 := GMul(degreeX[5],degreeX[5]);;  g4g5 := GMul(degreeX[4],degreeX[5]);;')
gap.eval('g1g1 := GMul(degreeX[1],degreeX[1]);;  g1g2 := GMul(degreeX[1],degreeX[2]);;  g1g3 := GMul(degreeX[1],degreeX[3]);;')

print("=" * 76)
print(f" HV4 - relations of the liftings        case {CASE}:  q1 = {q1_value.replace('E(4)', 'i')}")
print("=" * 76)

# ---------------------------------------------------------------------------
# 7. hat a_5:  t = y14^2 - lambda4 y14,  g_r = (g_1 g_4)^2
# ---------------------------------------------------------------------------
gap.eval('gr5 := GMul(GMul(degreeX[1],degreeX[4]), GMul(degreeX[1],degreeX[4]));;')
gap.eval('res5 := HatA(x14^2 - lambda4*x14, gr5, GBE5);;')
gap.eval('new5 := res5[1];;')
# Remark rem:hat-a5-HV4:
#   hat a_5 - t(a) = lambda0 q1 (a1 a2 g4^2 + q1^2 a3 a2 g5^2) - lambda1 lambda2 q1^2 (1 - g1^2) g4 g5
gap.eval('formula5 := [ [g4g4, lambda0*q1*x1*x2], [g5g5, lambda0*q1^3*x3*x2], '
         '[g4g5, -lambda1*lambda2*q1^2*one], [GMul(g1g1, g4g5), lambda1*lambda2*q1^2*one] ];;')

print("\nStep k = 5   (stratum G'_5:  t = y14^2 - lambda4 y14,  g_r = (g_1 g_4)^2)")
line("delta_5(t) - g_r (x) t has right factor 1", gap.eval('res5[2];') == "true")
if line("hat a_5 equals the formula of Remark rem:hat-a5-HV4", gap.eval('EqualInL(new5, formula5);') == "true"):
    print("          " + r"\hat a_5 = a_{14}^2-\lambda_4a_{14}+\lambda_0q_1\big(a_1a_2\,g_4^2+q_1^2\,a_3a_2\,g_5^2\big)"
          r"-\lambda_1\lambda_2q_1^2(1-g_1^2)\,g_4g_5")
else:
    print("   Computed (eps^b g^a z^c):")
    print("          hat a_5 = a_{14}^2 - \\lambda_4 a_{14} + " + tex_terms('new5'))

# ---------------------------------------------------------------------------
# 8. hat a_6:  t = t'_2,  g_r = g_1 g_4 g_2 g_4
# ---------------------------------------------------------------------------
gap.eval('gr6 := GMul(GMul(degreeX[1],degreeX[4]), GMul(degreeX[2],degreeX[4]));;')
gap.eval('res6 := HatA(tp2, gr6, GBE6);;')
gap.eval('new6 := res6[1];;')
# Remark rem:hat-a5-HV4:
#   hat a_6 - t'_2(a) = lambda0 lambda3 q1 (1 - g1 g3) g4^2 + 3 lambda0 lambda2 q1^3 (1 - g1^2) g5^2
#                       - lambda1 lambda3 q1^2 (1 - g1 g2) g4 g5
gap.eval('formula6 := [ [g4g4, lambda0*lambda3*q1*one], [GMul(g1g3, g4g4), -lambda0*lambda3*q1*one], '
         '[g5g5, 3*lambda0*lambda2*q1^3*one], [GMul(g1g1, g5g5), -3*lambda0*lambda2*q1^3*one], '
         '[g4g5, -lambda1*lambda3*q1^2*one], [GMul(g1g2, g4g5), lambda1*lambda3*q1^2*one] ];;')

print("\nStep k = 6   (stratum G'_6:  t = t'_2,  g_r = g_1 g_4 g_2 g_4)")
line("delta_6(t) - g_r (x) t has right factor 1", gap.eval('res6[2];') == "true")
if line("hat a_6 equals the formula of Remark rem:hat-a5-HV4", gap.eval('EqualInL(new6, formula6);') == "true"):
    print("          " + r"\hat a_6 = r'_2(a)-\lambda_4\textstyle\sum_i a_{i4}+\lambda_0\lambda_3q_1(1-g_1g_3)\,g_4^2"
          r"+3\lambda_0\lambda_2q_1^3(1-g_1^2)\,g_5^2-\lambda_1\lambda_3q_1^2(1-g_1g_2)\,g_4g_5")
else:
    print("   Computed (eps^b g^a z^c):")
    print("          hat a_6 = t'_2(a) + " + tex_terms('new6'))

# ---------------------------------------------------------------------------
# 9. hat a_7:  t = u~ (see 04_corrections.py),  g_r = (g_1 g_3 g_4)^2
# ---------------------------------------------------------------------------
gap.eval('gr7 := GMul(GMul(GMul(degreeX[1],degreeX[3]),degreeX[4]), GMul(GMul(degreeX[1],degreeX[3]),degreeX[4]));;')
gap.eval('res7 := HatA(utilde, gr7, GBE7);;')
gap.eval('new7 := res7[1];;')

print("\nStep k = 7   (stratum G'_7:  t = u~,  g_r = (g_1 g_3 g_4)^2)   [reference]")
print("   hat a_7 = u~(a) + (the following terms),  with eps^b g^a z^c")
print("   (g_1 = g, g_2 = g eps, g_3 = g eps^2, g_4 = eps z, g_5 = eps^2 z):")
print("          " + tex_terms('new7'))
print("   (correct in L_7, not necessarily the simplest expression)")
