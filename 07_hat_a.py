# ============================================================================
#  HV4 - 07: las relaciones deformadas hat a_k de los levantes
#             (§7.3, eq:hat-a-HV4 y Observación rem:hat-a5-HV4)
#
#  Qué calcula:  los elementos hat a_5, hat a_6 de L_k(lambda) definidos por
#
#        hat a_k (x) 1 = delta_k(t) - g_r (x) t,
#
#     con  t = y14^2 - lambda4 y14   (k = 5)   y   t = t'_2   (k = 6),
#     donde delta_k es la coacción a izquierda de A_k (eq:delta-left-HV4):
#        delta(y_i) = a_i (x) 1 + g_i (x) y_i,     delta(h) = h (x) h.
#     El levante tiene entonces la relación  hat a_k = lambda_k (1 - g_r).
#
#  Cómo se calcula:
#    (1) Se expande delta(t); el factor derecho se reduce en E_k (base de
#        Gröbner de las relaciones deformadas) y se toma la parte cuyo factor
#        derecho es 1; se le resta g_r (x) (constante de t en E_k).
#    (2) El factor izquierdo vive en L_k = T(HV4)#kG / <r(a) = lambda_r (1-g_r)>.
#        Se reduce escribiendo sus partes de grado 4, 3, 2 con productos
#        u r(a) v de las relaciones cuadráticas, que se reemplazan por
#        lambda_r (1 - g_r).
#    (3) Se imprime  hat a_k - t(a)  (los "términos nuevos") en LaTeX y se
#        compara con la fórmula de la Observación rem:hat-a5-HV4.
#
#  Elementos de G:  se escriben como eps^b g^a z^c
#     (g_1 = g, g_2 = g eps, g_3 = g eps^2, g_4 = eps z, g_5 = eps^2 z),
#     con las reglas  g eps = eps^2 g,  z central,  eps^3 = 1.
#
#  hat a_7 (el que viene de u~) NO está en el paper.  Al final del script se
#  calcula igual (sección 9), como referencia: la expresión es correcta en L_7,
#  pero no necesariamente la más simple (la reducción no usa las relaciones de
#  grado 4 que definen L_7), y por eso no se chequea la consistencia.
#
#  Detalle técnico:  como en 04 y 05, los generadores van en el orden
#     x4, x5, x1, x2, x3 (con x1,...,x5 la base de Gröbner de E_5 no termina);
#     la "letra" j es x_{L2X[j]}, con L2X = [4,5,1,2,3].
# ============================================================================

gap = gap   # interfaz con GAP (por ejemplo, desde SageMath)

gap.eval('LoadPackage("GBNP");')

# Las funciones de GAP se escriben en varias líneas para que se lean mejor;
# esta función las junta en una sola línea antes de mandarlas a GAP.
def definir(codigo):
    gap.eval(" ".join(codigo.split()))

# ===========================================================================
# 0. ELEGIR EL CASO  (cambiar sólo esta línea)
#       "A" :  q1 = -1  ->  lambda0,...,lambda6 libres
#       "B" :  q1 =  1  ->  lambda0,...,lambda6 libres, salvo lambda4 = 0
#       "C" :  q1 =  i  ->  sólo lambda0 libre
#       "D" :  q1 = -i  ->  sólo lambda0 libre
# ===========================================================================
CASO = "A"

# ---------------------------------------------------------------------------
# 1. Cuerpo de coeficientes: Q(i)(lambda0,...,lambda6)
# ---------------------------------------------------------------------------
gap.eval('R := FunctionField(CF(4), ["lambda0","lambda1","lambda2","lambda3","lambda4","lambda5","lambda6"]);;')
gap.eval('L := IndeterminatesOfFunctionField(R);;')
libres = {"A": [0,1,2,3,4,5,6], "B": [0,1,2,3,5,6], "C": [0], "D": [0]}[CASO]
valor_q1 = {"A": "-1", "B": "1", "C": "E(4)", "D": "-E(4)"}[CASO]
for k in range(7):
    gap.eval(f'lambda{k} := L[{k+1}];;' if k in libres else f'lambda{k} := Zero(R);;')
gap.eval('q1 := ' + valor_q1 + ' * One(R);;')
gap.eval('q2 := q1^-2;;')

# ---------------------------------------------------------------------------
# 2. Álgebra libre.  Las mismas letras se usan para las a_i (factor izquierdo,
#    en L_k) y para las y_i (factor derecho, en E_k).  Orden x4, x5, x1, x2, x3.
# ---------------------------------------------------------------------------
gap.eval('F := FreeAssociativeAlgebraWithOne(R, 5);;')
gap.eval('gens := GeneratorsOfAlgebra(F);;')
gap.eval('one := One(F);;')
gap.eval('x4 := gens[2];; x5 := gens[3];; x1 := gens[4];; x2 := gens[5];; x3 := gens[6];;')
gap.eval('L2X := [4, 5, 1, 2, 3];;')          # la letra j es x_{L2X[j]}
gap.eval('xs := [x4, x5, x1, x2, x3];;')      # xs[j] = letra j

# ---------------------------------------------------------------------------
# 3. El grupo G.  Un elemento eps^b g^a z^c se guarda como [b, a, c].
#    Acción de los generadores (§2.7), escrita sobre x1,...,x5 como en el
#    paper y luego reordenada por letras.
# ---------------------------------------------------------------------------
definir('''
PorLetras := function(img)
  return List(L2X, i -> img[i]);
end;
''')
gap.eval('img_g   := PorLetras([ -x1, -x3, -x2, x5, q2*x4 ]);;')
gap.eval('img_eps := PorLetras([ x2, x3, x1, x4, x5 ]);;')
gap.eval('img_z   := PorLetras([ q1*x1, q1*x2, q1*x3, -x4, -x5 ]);;')
#   gradoX[k] = g_k:  g_1 = g, g_2 = eps^2 g, g_3 = eps g, g_4 = eps z, g_5 = eps^2 z
gap.eval('gradoX := [ [0,1,0], [2,1,0], [1,1,0], [1,0,1], [2,0,1] ];;')
gap.eval('grado := PorLetras(gradoX);;')      # grado[j] = grado de la letra j

# Variables globales que usan las funciones de abajo (se llenan más adelante).
# Hay que crearlas antes: si no, GAP avisa "Unbound global variable" y Sage
# lo toma como error.
gap.eval('Qs := [];; Cands := [];; GBd := [];; Mons := [];; Mat := [];;')

# ---------------------------------------------------------------------------
# 4. Funciones auxiliares (iguales en HV3 y HV4)
# ---------------------------------------------------------------------------
# Producto en G:  eps^b g^a z^c * eps^b' g^a' z^c' = eps^(b + 2^a b') g^(a+a') z^(c+c')
definir('''
GMul := function(h, k)
  return [ (h[1] + (2^h[2] mod 3) * k[1]) mod 3, h[2] + k[2], h[3] + k[3] ];
end;
''')
# Aplica a un polinomio p la sustitución x_j -> img[j]
definir('''
Actuar := function(img, p)
  local np, res, t;
  np := GP2NP(p); res := Zero(F);
  for t in [1..Length(np[1])] do
    if np[1][t] = [] then res := res + np[2][t] * one;
    else res := res + np[2][t] * Product(List(np[1][t], j -> img[j])); fi;
  od;
  return res;
end;
''')
# Acción de h = eps^b g^a z^c  (primero z, después g, después eps)
definir('''
ActG := function(h, p)
  local i;
  for i in [1..h[3]] do p := Actuar(img_z, p); od;
  for i in [1..h[2]] do p := Actuar(img_g, p); od;
  for i in [1..h[1]] do p := Actuar(img_eps, p); od;
  return p;
end;
''')
# Coacción a izquierda delta(t) = sum (pol_izq * h) (x) palabra_der.
# Devuelve una lista de [pol_izq, h, palabra_der].
#   (P h (x) m)(a_i (x) 1)     = P (h . a_i) h (x) m
#   (P h (x) m)(g_i (x) y_i)   = P (h g_i) (x) m y_i
definir('''
CoaccionIzq := function(t)
  local np, k, terminos, a, nuevos, tr, res;
  np := GP2NP(t); res := [];
  for k in [1..Length(np[1])] do
    terminos := [ [np[2][k] * one, [0,0,0], []] ];
    for a in np[1][k] do
      nuevos := [];
      for tr in terminos do
        Add(nuevos, [tr[1] * ActG(tr[2], xs[a]), tr[2], tr[3]]);
        Add(nuevos, [tr[1], GMul(tr[2], grado[a]), Concatenation(tr[3], [a])]);
      od;
      terminos := nuevos;
    od;
    Append(res, terminos);
  od;
  return res;
end;
''')
# Junta los términos con el mismo elemento de grupo: lista de [h, polinomio]
definir('''
Agrupar := function(lst)
  local hs, ps, x, p, i, res;
  hs := []; ps := [];
  for x in lst do
    p := Position(hs, x[1]);
    if p = fail then Add(hs, x[1]); Add(ps, x[2]); else ps[p] := ps[p] + x[2]; fi;
  od;
  res := List([1..Length(hs)], i -> [hs[i], NP2GP(CleanNP(GP2NP(ps[i])), F)]);
  return Filtered(res, x -> not IsZero(x[1]) or true and not IsZero(x[2]));
end;
''')
# Parte de grado d de un polinomio
definir('''
GradoD := function(p, d)
  local np, idx;
  np := CleanNP(GP2NP(p));
  idx := Filtered([1..Length(np[1])], t -> Length(np[1][t]) = d);
  return NP2GP([np[1]{idx}, np[2]{idx}], F);
end;
''')
# Palabra -> elemento de F
definir('''
Pal := function(m)
  if m = [] then return one; fi;
  return Product(List(m, j -> xs[j]));
end;
''')
# Prepara, para d = 2, 3, 4, los productos u r_j v (u, v palabras, |u|+|v| = d-2)
# de las relaciones cuadráticas r_j = Qs[j][1], su matriz de coeficientes, y una
# base de Gröbner truncada de las r_j.
definir('''
PrepararL := function()
  local d, k, u, v, j, lista, QM;
  Cands := []; GBd := []; Mons := []; Mat := [];
  for d in [2..4] do
    lista := [];
    for k in [0..d-2] do
      for u in Tuples([1..5], k) do
        for v in Tuples([1..5], d-2-k) do
          for j in [1..Length(Qs)] do Add(lista, [u, j, v]); od;
        od;
      od;
    od;
    Cands[d] := lista;
    QM := List(lista, c -> CleanNP(GP2NP(Pal(c[1]) * Qs[c[2]][1] * Pal(c[3]))));
    Mons[d] := Set(Concatenation(List(QM, q -> q[1])));
    Mat[d] := List(QM, q -> List(Mons[d], m -> Sum(Filtered([1..Length(q[1])], t -> q[1][t] = m), t -> q[2][t], Zero(R))));
    GBd[d] := SGrobnerTrunc(GP2NPList(List(Qs, q -> q[1])), d, [1,1,1,1,1]);
    if IsRecord(GBd[d]) then GBd[d] := GBd[d].G; fi;
  od;
end;
''')
# Coordenadas de p (homogéneo de grado d, en el ideal) en los productos u r_j v
definir('''
CoordD := function(p, d)
  local np, T;
  np := CleanNP(GP2NP(p));
  T := List(Mons[d], m -> Sum(Filtered([1..Length(np[1])], t -> np[1][t] = m), t -> np[2][t], Zero(R)));
  return SolutionMat(Mat[d], T);
end;
''')
# Reduce en L_k, de grado 4 a grado 2:  la parte de grado d se escribe como
# resto + sum c u r_j(a) v,  y cada  u r_j(a) v h  se reemplaza por
# lambda_j ( u v h - u (g_j . v) g_j h ).
definir('''
ReducirL := function(lst)
  local d, out, x, pd, resto, c, i, u, j, v;
  for d in [4, 3, 2] do
    out := [];
    for x in lst do
      pd := GradoD(x[2], d);
      if IsZero(pd) then Add(out, x); else
        resto := NP2GP(StrongNormalFormNP(GP2NP(pd), GBd[d]), F);
        c := CoordD(pd - resto, d);
        Add(out, [x[1], x[2] - pd + resto]);
        for i in [1..Length(c)] do
          if not IsZero(c[i]) then
            u := Pal(Cands[d][i][1]); j := Cands[d][i][2]; v := Pal(Cands[d][i][3]);
            Add(out, [x[1], c[i] * Qs[j][2] * u * v]);
            Add(out, [GMul(Qs[j][3], x[1]), -c[i] * Qs[j][2] * u * ActG(Qs[j][3], v)]);
          fi;
        od;
      fi;
    od;
    lst := Agrupar(out);
  od;
  return Filtered(lst, x -> not IsZero(x[2]));
end;
''')
# hat a - t(a), ya reducido en L_k.  Devuelve [ terminos_nuevos, consistencia ],
# donde consistencia = true si delta(t) - g_r (x) t  sólo tiene factor derecho 1
# (para cada palabra derecha m != 1, el factor izquierdo, reducido en L_k,
#  debe ser coef_m(t) g_r).
definir('''
HatA := function(t, gr, GBE)
  local C, uno, resto, tr, nf, j, cte, cte2, nft, U, ok, m;
  C := CoaccionIzq(t);
  uno := []; resto := [];
  for tr in C do
    nf := StrongNormalFormNP([[tr[3]], [One(R)]], GBE);
    for j in [1..Length(nf[1])] do
      if nf[1][j] = [] then Add(uno, [tr[2], nf[2][j] * tr[1]]);
      else Add(resto, [[tr[2], nf[1][j]], nf[2][j] * tr[1]]); fi;
    od;
  od;
  nft := StrongNormalFormNP(GP2NP(t), GBE);
  cte := Sum(Filtered([1..Length(nft[1])], j -> nft[1][j] = []), j -> nft[2][j], Zero(R));
  ok := true;
  for m in Set(List(resto, x -> x[1][2])) do
    U := ReducirL(Agrupar(List(Filtered(resto, x -> x[1][2] = m), x -> [x[1][1], x[2]])));
    j := Position(nft[1], m);
    if j = fail then cte2 := Zero(R); else cte2 := nft[2][j]; fi;
    U := ReducirL(Concatenation(U, [[gr, -cte2 * one]]));
    if not ForAll(U, x -> IsZero(x[2])) then ok := false; fi;
  od;
  U := ReducirL(Agrupar(Concatenation(uno, [[gr, -cte * one], [[0,0,0], -t]])));
  return [ Filtered(U, x -> not IsZero(x[2])), ok ];
end;
''')
# Igualdad de dos listas de términos (después de reducir en L_k)
definir('''
Iguales := function(A, B)
  return ForAll(ReducirL(Concatenation(A, List(B, x -> [x[1], -x[2]]))), x -> IsZero(x[2]));
end;
''')

# ---------------------------------------------------------------------------
# 5. Escritura en LaTeX
# ---------------------------------------------------------------------------
import re

def tex_escalar(c):
    c = c.replace("E(3)^2", r"\omega^2").replace("E(3)", r"\omega").replace("E(4)", "i")
    c = re.sub(r"lambda(\d)", r"\\lambda_\1", c).replace("*", "")
    return c

def tex_grupo(h):
    b, a, c = h
    partes = []
    if b: partes.append(r"\epsilon" + (f"^{b}" if b > 1 else ""))
    if a: partes.append("g" + (f"^{a}" if a > 1 else ""))
    if c: partes.append("z" + (f"^{c}" if c > 1 else ""))
    return " ".join(partes) if partes else "1"

def tex_terminos(nombre_lista):
    """Convierte una lista GAP de [h, polinomio] en una suma en LaTeX.
    Dos términos constantes c h1 y -c h2 se escriben juntos como c (h1 - h2)."""
    n = int(gap.eval(f'Length({nombre_lista});'))
    usados, piezas = set(), []
    es_cte = [gap.eval(f'CleanNP(GP2NP({nombre_lista}[{i}][2]))[1] = [[]];') == "true" for i in range(1, n + 1)]
    for i in range(1, n + 1):
        if i in usados:
            continue
        h = eval(gap.eval(f'{nombre_lista}[{i}][1];'))
        if es_cte[i - 1]:
            pareja = next((j for j in range(i + 1, n + 1) if j not in usados and es_cte[j - 1] and
                           gap.eval(f'IsZero({nombre_lista}[{i}][2] + {nombre_lista}[{j}][2]);') == "true"), None)
            c = tex_escalar(gap.eval(f'String(CleanNP(GP2NP({nombre_lista}[{i}][2]))[2][1]);').strip('"'))
            if pareja:
                usados.add(pareja)
                h2 = eval(gap.eval(f'{nombre_lista}[{pareja}][1];'))
                piezas.append(f"({c})\\,\\big({tex_grupo(h)} - {tex_grupo(h2)}\\big)")
            else:
                piezas.append(f"({c})\\,{tex_grupo(h)}")
            continue
        np = f'CleanNP(GP2NP({nombre_lista}[{i}][2]))'
        m = int(gap.eval(f'Length({np}[1]);'))
        sumandos = []
        for j in range(1, m + 1):
            mon = eval(gap.eval(f'{np}[1][{j}];'))
            coef = tex_escalar(gap.eval(f'String({np}[2][{j}]);').strip('"'))
            letras = "".join(f"a_{gap.eval(f'L2X[{k}];')}" for k in mon)
            sumandos.append(f"({coef})\\,{letras}" if letras else f"({coef})")
        piezas.append("\\big(" + " + ".join(sumandos) + "\\big)\\," + tex_grupo(h))
    return "\n          + ".join(piezas) if piezas else "0"

def linea(texto, ok):
    print(f"   {texto:.<56s} {'SÍ' if ok else 'NO'}")
    return ok

# ---------------------------------------------------------------------------
# 6. Elementos y álgebras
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

# Relaciones cuadráticas de L_5:  [r, lambda_r, g_r]
gap.eval('Qs := [ [x4^2, lambda0, GMul(gradoX[4],gradoX[4])], [x5^2, lambda0, GMul(gradoX[5],gradoX[5])], '
         '[s, lambda1, GMul(gradoX[4],gradoX[5])], '
         '[x1^2, lambda2, GMul(gradoX[1],gradoX[1])], [x2^2, lambda2, GMul(gradoX[2],gradoX[2])], '
         '[x3^2, lambda2, GMul(gradoX[3],gradoX[3])], '
         '[r2, lambda3, GMul(gradoX[1],gradoX[2])], [r3, lambda3, GMul(gradoX[1],gradoX[3])], '
         '[R1, lambda4, GMul(gradoX[1],gradoX[4])], [R2, lambda4, GMul(gradoX[2],gradoX[4])], '
         '[R3, lambda4, GMul(gradoX[3],gradoX[4])] ];;')
gap.eval('PrepararL();')
# E_5 y E_6
gap.eval('relE5 := [x4^2 - lambda0*one, x5^2 - lambda0*one, s - lambda1*one, '
         'x1^2 - lambda2*one, x2^2 - lambda2*one, x3^2 - lambda2*one, '
         'r2 - lambda3*one, r3 - lambda3*one, R1 - lambda4*one, R2 - lambda4*one, R3 - lambda4*one];;')
gap.eval('relE6 := Concatenation(relE5, [x14^2 - lambda4*x14 - lambda5*one]);;')
print("Calculando las bases de Gröbner de E_5 y E_6 ...")
gap.eval('GBE5 := SGrobner(GP2NPList(relE5));;')
gap.eval('GBE6 := SGrobner(GP2NPList(relE6));;')
gap.eval('if IsRecord(GBE5) then GBE5 := GBE5.G; fi;')
gap.eval('if IsRecord(GBE6) then GBE6 := GBE6.G; fi;')

# Elementos de G que aparecen
gap.eval('g4g4 := GMul(gradoX[4],gradoX[4]);;  g5g5 := GMul(gradoX[5],gradoX[5]);;  g4g5 := GMul(gradoX[4],gradoX[5]);;')
gap.eval('g1g1 := GMul(gradoX[1],gradoX[1]);;  g1g2 := GMul(gradoX[1],gradoX[2]);;  g1g3 := GMul(gradoX[1],gradoX[3]);;')

print("=" * 72)
print(f" HV4 - relaciones de los levantes        caso {CASO}:  q1 = {valor_q1.replace('E(4)', 'i')}")
print("=" * 72)

# ---------------------------------------------------------------------------
# 7. hat a_5
# ---------------------------------------------------------------------------
gap.eval('gr5 := GMul(GMul(gradoX[1],gradoX[4]), GMul(gradoX[1],gradoX[4]));;')     # (g_1 g_4)^2
gap.eval('res5 := HatA(x14^2 - lambda4*x14, gr5, GBE5);;')
gap.eval('nuevos5 := res5[1];;')
# Paper (rem:hat-a5-HV4):
#   hat a_5 - t(a) = lambda0 q1 (a1 a2 g4^2 + q1^2 a3 a2 g5^2) - lambda1 lambda2 q1^2 (1 - g1^2) g4 g5
gap.eval('paper5 := [ [g4g4, lambda0*q1*x1*x2], [g5g5, lambda0*q1^3*x3*x2], '
         '[g4g5, -lambda1*lambda2*q1^2*one], [GMul(g1g1, g4g5), lambda1*lambda2*q1^2*one] ];;')

print("\nPaso k = 5   (estrato G'_5:  t = y14^2 - lambda4 y14,  g_r = (g_1 g_4)^2)")
linea("delta_5(t) - g_r (x) t  tiene factor derecho 1", gap.eval('res5[2];') == "true")
tex5 = (r"\hat a_5 = a_{14}^2-\lambda_4a_{14}+\lambda_0q_1\big(a_1a_2\,g_4^2+q_1^2\,a_3a_2\,g_5^2\big)"
        r"-\lambda_1\lambda_2q_1^2(1-g_1^2)\,g_4g_5")
if linea("coincide con la Observación rem:hat-a5-HV4", gap.eval('Iguales(nuevos5, paper5);') == "true"):
    print("   => La fórmula del paper es correcta:")
    print("          " + tex5)
else:
    print("   => NO coincide.  Lo que da la cuenta (eps^b g^a z^c):")
    print("          hat a_5 = a_{14}^2 - \\lambda_4 a_{14} + " + tex_terminos('nuevos5'))

# ---------------------------------------------------------------------------
# 8. hat a_6
# ---------------------------------------------------------------------------
gap.eval('gr6 := GMul(GMul(gradoX[1],gradoX[4]), GMul(gradoX[2],gradoX[4]));;')     # g_1 g_4 g_2 g_4
gap.eval('res6 := HatA(tp2, gr6, GBE6);;')
gap.eval('nuevos6 := res6[1];;')
# Paper (rem:hat-a5-HV4):
#   hat a_6 - t'_2(a) = lambda0 lambda3 q1 (1 - g1 g3) g4^2 + 3 lambda0 lambda2 q1^3 (1 - g1^2) g5^2
#                       - lambda1 lambda3 q1^2 (1 - g1 g2) g4 g5
gap.eval('paper6 := [ [g4g4, lambda0*lambda3*q1*one], [GMul(g1g3, g4g4), -lambda0*lambda3*q1*one], '
         '[g5g5, 3*lambda0*lambda2*q1^3*one], [GMul(g1g1, g5g5), -3*lambda0*lambda2*q1^3*one], '
         '[g4g5, -lambda1*lambda3*q1^2*one], [GMul(g1g2, g4g5), lambda1*lambda3*q1^2*one] ];;')

print("\nPaso k = 6   (estrato G'_6:  t = t'_2,  g_r = g_1 g_4 g_2 g_4)")
linea("delta_6(t) - g_r (x) t  tiene factor derecho 1", gap.eval('res6[2];') == "true")
tex6 = (r"\hat a_6 = r'_2(a)-\lambda_4\textstyle\sum_a a_{a4}+\lambda_0\lambda_3q_1(1-g_1g_3)\,g_4^2"
        r"+3\lambda_0\lambda_2q_1^3(1-g_1^2)\,g_5^2-\lambda_1\lambda_3q_1^2(1-g_1g_2)\,g_4g_5")
if linea("coincide con la Observación rem:hat-a5-HV4", gap.eval('Iguales(nuevos6, paper6);') == "true"):
    print("   => La fórmula del paper es correcta:")
    print("          " + tex6)
else:
    print("   => NO coincide.  Lo que da la cuenta (eps^b g^a z^c):")
    print("          hat a_6 = t'_2(a) + " + tex_terminos('nuevos6'))

# ---------------------------------------------------------------------------
# 9. hat a_7  (NO está en el paper; sólo como referencia)
#    t = u~ (la corregida, ver 04_correccion.py), en E_7;  g_r = (g_1 g_3 g_4)^2.
# ---------------------------------------------------------------------------
gap.eval('rp3 := x14*x34 + x24*x14 + x34*x24;;')
gap.eval('tp3 := q2^-1*(x15*x35 + x25*x15 + x35*x25 + lambda4*(x15 + x25 + x35));;')
gap.eval('relE7 := Concatenation(relE6, [tp2 - lambda6*one, tp3 - lambda6*one]);;')
print("\nCalculando la base de Gröbner de E_7 ...")
gap.eval('GBE7 := SGrobner(GP2NPList(relE7));;')
gap.eval('if IsRecord(GBE7) then GBE7 := GBE7.G; fi;')
gap.eval('x134 := x1*x34 - q1^-1*x34*x1;;')
gap.eval('x214 := x2*x14 - q1^-1*x14*x2;;')
gap.eval('u := x134*x214 + x214*x134;;')
gap.eval('Y := x4 + q1*x5;;')
gap.eval('D := - 5/6*(x134*x1 + x1*x134) - 8/3*(x214*x1 + x1*x214) + 2*(x134*x2 + x2*x134) '
         '+ 3/2*(x214*x2 + x2*x214) - 1/3*x134*x3 + 1/3*x3*x214 '
         '- 1/3*lambda4*x1*x2 + 2/3*lambda4*x1*x3;;')
gap.eval('utilde := u - 2/3*lambda3*((x134*Y + Y*x134) - (x214*Y + Y*x214)) + lambda4*D;;')
gap.eval('gr7 := GMul(GMul(GMul(gradoX[1],gradoX[3]),gradoX[4]), GMul(GMul(gradoX[1],gradoX[3]),gradoX[4]));;')
gap.eval('res7 := HatA(utilde, gr7, GBE7);;')
gap.eval('nuevos7 := res7[1];;')

print("\nPaso k = 7   (estrato G'_7:  t = u~,  g_r = (g_1 g_3 g_4)^2)   [NO está en el paper]")
print("   => hat a_7 = u~(a) + (términos nuevos),  con eps^b g^a z^c")
print("      (g_1 = g, g_2 = g eps, g_3 = g eps^2, g_4 = eps z, g_5 = eps^2 z):")
print("          " + tex_terminos('nuevos7'))
print("      (expresión correcta en L_7, pero no necesariamente la más simple)")
