/- RiseOFB.lean : machine-checked algebra for
   "Output-Feedback RISE Control With Exponential Tracking".
   Core Lean 4 (4.34.0), no Mathlib. Ring theorems hold in every commutative ring and
   ordered-field theorems in every linearly ordered field, hence over the real numbers.
   Scalar-channel statements: vector steps follow componentwise or with the stated norms.

   Names (Lean -> manuscript): a1, a2 = alpha_1, alpha_2; ks or k = k; ke = k_e; b = beta_1;
   ao or a3 = alpha_3; bo = beta_2; dl = delta; zf = gamma_0; zN or g1 = gamma_1; g2 = gamma_2;
   qt = x-tilde; vt = e_2-tilde; so = sgn(x-tilde); s = sgn(e_2-hat) (element of K[sgn]);
   sig = sat(e_2/a); ra = zeta; nu (Part A) = mu; fd = f_B; Nd = N_B; psi = vartheta;
   lam_o = lambda_a; lam = lambda_V; om = omega.
   Equation numbers refer to the manuscript. -/
open Lean Grind

/-! ## Part A. Error system (Section III-C, IV-C) -/
section ErrorSystem
variable {R : Type} [CommRing R]

/-- (15): r = e_2-dot + a2 e_2 under the plant (1), the auxiliary errors (3)-(4), and the
    controller (9) with f-hat; e_2-hat = e_2 - vt by (12); xddd = second derivative of x_d. -/
theorem r_expression (f Sh e1 e2 vt a1 a2 xddd : R) :
    ((f + (xddd + a1 * a1 * e1 - (a1 + a2) * (e2 - vt) - Sh)) - xddd
        + a1 * (e2 - a1 * e1)) + a2 * e2
      = f - Sh + (a1 + a2) * vt := by grind

/-- (16)-(17): with f-hat = k e_2-hat + mu in (10), zeta = r - (a1 + a2 + k) vt = f - mu - k e_2. -/
theorem ra_expression (f nu e2 vt a1 a2 ks : R) :
    (f - (ks * (e2 - vt) + nu) + (a1 + a2) * vt) - (a1 + a2 + ks) * vt = f - nu - ks * e2 := by
  grind

/-- (20): derivative of zeta = f - mu - k e_2 along (11) and (19); the vt terms cancel. -/
theorem ra_dot (N ra e2 vt s a1 a2 ks b : R) :
    N - (ks * (a1 + a2 + ks) * (e2 - vt) + b * s)
        - ks * (ra - a2 * e2 + (a1 + a2 + ks) * vt)
      = N - ks * ra - ks * (a1 + ks) * e2 - b * s := by grind

/-- (14): derivative of vt = x-dot - nu - ao qt along (1), (6), (7) and (13); the input u cancels
    (nuo = observer state nu). -/
theorem observer_error (f u qt vt so ao bo : R) :
    (f + u) - (u + (ao * ao + 1) * qt + bo * so) - ao * (vt - ao * qt)
      = f - qt - ao * vt - bo * so := by grind

/-- (13): derivative of qt = x - x-hat along (6), with x-dot = vt + nuo + ao qt. -/
theorem xtilde_dot (vt nuo qt ao : R) :
    (vt + nuo + ao * qt) - (nuo + 2 * ao * qt) = vt - ao * qt := by grind

/-- (26): derivative of V_o = vt^2/2 + qt^2/2 + bo*so*qt - qt*fd along (13)-(14)
    (so constant on each interval where qt keeps its sign); the bo*so*vt terms cancel. -/
theorem Vo_dot (f fd Nd qt vt so ao bo : R) :
    vt * (f - qt - ao * vt - bo * so) + qt * (vt - ao * qt)
        + bo * so * (vt - ao * qt) - (vt - ao * qt) * fd - qt * Nd
      = -ao * (vt * vt + qt * qt) - ao * (bo * so * qt - qt * fd) - qt * Nd + vt * (f - fd) := by
  grind

/-- (40): e_2-dot in terms of eta = zeta + b chi. -/
theorem e2_dot_eta (eta chi e2 vt a1 a2 ks b : R) :
    (eta - b * chi) - a2 * e2 + (a1 + a2 + ks) * vt
      = eta - a2 * e2 + ((a1 + a2 + ks) * vt - b * chi) := by grind

/-- (41): (34) and (39) substituted into (20). -/
theorem eta_dot (N eta chi e2 s sig ep ks ke b : R) :
    (N - ks * (eta - b * chi) - ke * e2 - b * s) + b * (s - sig + ep)
      = -ks * eta - ke * e2 + N - b * sig + (ks * b * chi + b * ep) := by grind

/-- Acceleration error used for N-tilde in Lemma 3. -/
theorem accel_error (eta e1 e2 d1 a1 a2 : R) :
    (eta - a2 * e2 + d1) - a1 * (e2 - a1 * e1)
      = a1 * a1 * e1 - (a1 + a2) * e2 + eta + d1 := by grind
end ErrorSystem

/-! ## Part B. Auxiliary function Phi (Section IV-B); statements multiplied by a > 0 -/
section PhiRing
variable {R : Type} [CommRing R]

/-- Integral of sgn(y - s) - sat(y/a) over s in [-a, w] for w <= y with sat(y/a) = y/a,
    times a, equals a*Phi in (28). -/
theorem Phi_integral_left (a y w : R) :
    (a - y) * (w + a) = a * a - y * w - a * (y - w) := by grind
/-- The same integral for w >= y, times a, equals a*Phi in (28). -/
theorem Phi_integral_right (a y w : R) :
    (a - y) * (y + a) - (a + y) * (w - y) = a * a - y * w - a * (w - y) := by grind
/-- (29): Phi vanishes at w = a and at w = -a. -/
theorem Phi_zero_at_a (a y : R) : a * a - y * a - a * (a - y) = 0 := by grind
theorem Phi_zero_at_neg_a (a y : R) : a * a - y * (-a) - a * (y - (-a)) = 0 := by grind
/-- (30), dPhi/dw: a*Phi is affine in w with slope a - y (w < y) and -(a + y) (w > y),
    i.e. a*(sgn(y-w) - y/a). -/
theorem Phi_dw_left (a y w h : R) :
    (a * a - y * (w + h) - a * (y - (w + h))) - (a * a - y * w - a * (y - w)) = h * (a - y) := by
  grind
theorem Phi_dw_right (a y w h : R) :
    (a * a - y * (w + h) - a * ((w + h) - y)) - (a * a - y * w - a * (w - y)) = -(h * (a + y)) := by
  grind
/-- (30), dPhi/dy: slope -(w + a) (w < y) and a - w (w > y), i.e. a*(-sgn(y-w) - w/a). -/
theorem Phi_dy_left (a y w h : R) :
    (a * a - (y + h) * w - a * ((y + h) - w)) - (a * a - y * w - a * (y - w)) = -(h * (w + a)) := by
  grind
theorem Phi_dy_right (a y w h : R) :
    (a * a - (y + h) * w - a * (w - (y + h))) - (a * a - y * w - a * (w - y)) = h * (a - w) := by
  grind
end PhiRing

section Ordered
variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F]

theorem sq_nn (a : F) : 0 <= a * a := by
  have h := OrderedRing.sq_nonneg (a := a)
  have e : a ^ 2 = a * a := by grind
  rw [e] at h; exact h
theorem inv_pos' {a : F} (h : 0 < a) : 0 < Inv.inv a := Field.IsOrdered.inv_pos_iff.mpr h
theorem inv_nn {a : F} (h : 0 < a) : 0 <= Inv.inv a := Std.le_of_lt (inv_pos' h)

/-- (30), dPhi/db: exact difference quotient of a - y*w/a - c in a; its limit is 1 + y*w/a^2. -/
theorem Phi_da (a h y w c : F) (ha : Not (a = 0)) (hah : Not (a + h = 0)) :
    a * (a + h) * (((a + h) - y * w / (a + h) - c) - (a - y * w / a - c))
      = h * (a * (a + h) + y * w) := by grind

/-- (29): 0 <= Phi for w <= y and for w >= y (as a*Phi >= 0). -/
theorem Phi_nonneg_left (a y w : F) (hy : y <= a) (hw : -a <= w) :
    0 <= a * a - y * w - a * (y - w) := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= a - y) (by grind : (0:F) <= w + a)
  grind
theorem Phi_nonneg_right (a y w : F) (hy : -a <= y) (hw : w <= a) :
    0 <= a * a - y * w - a * (w - y) := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= a + y) (by grind : (0:F) <= a - w)
  grind
/-- (28): the second argument of the maximum is nonpositive for y >= a and for y <= -a,
    so Phi = 0 there (as a times the argument <= 0). -/
theorem Phi_outside_right (a y w : F) (hy : a <= y) (hw : -a <= w) :
    a * a - y * w - a * (y - w) <= 0 := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= y - a) (by grind : (0:F) <= w + a)
  grind
theorem Phi_outside_left (a y w : F) (hy : y <= -a) (hw : w <= a) :
    a * a - y * w - a * (w - y) <= 0 := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= -a - y) (by grind : (0:F) <= a - w)
  grind
/-- (29): Phi <= a (as a*Phi <= a*a). -/
theorem Phi_le_a_left (a y w : F) (hwy : w <= y) (hw : -a <= w) :
    a * a - y * w - a * (y - w) <= a * a := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= y - w) (by grind : (0:F) <= w + a)
  have s := sq_nn w
  grind
theorem Phi_le_a_right (a y w : F) (hwy : y <= w) (hy : -a <= y) :
    a * a - y * w - a * (w - y) <= a * a := by
  have h := OrderedRing.mul_nonneg (by grind : (0:F) <= w - y) (by grind : (0:F) <= y + a)
  have s := sq_nn y
  grind
/-- |dPhi/da| <= 2: |y*w| <= a^2 on |y| <= a, |w| <= a. -/
theorem yw_bound (a y w : F) (hy1 : -a <= y) (hy2 : y <= a) (hw1 : -a <= w) (hw2 : w <= a) :
    y * w <= a * a /\ -(a * a) <= y * w := by
  have h1 := OrderedRing.mul_nonneg (by grind : (0:F) <= a - y) (by grind : (0:F) <= a + w)
  have h2 := OrderedRing.mul_nonneg (by grind : (0:F) <= a + y) (by grind : (0:F) <= a - w)
  have h3 := OrderedRing.mul_nonneg (by grind : (0:F) <= a + y) (by grind : (0:F) <= a + w)
  have h4 := OrderedRing.mul_nonneg (by grind : (0:F) <= a - y) (by grind : (0:F) <= a - w)
  constructor <;> grind

/-! ## Part C. Auxiliary signal chi (Section IV-B) -/

/-- (31): the single-expression form equals -Phi/(bo*so - fd) when so^2 = 1. -/
theorem chi_forms (Phi bo fd so : F) (hs : so * so = 1) (hd : Not (bo - so * fd = 0)) :
    -(so * Phi) / (bo - so * fd) = -Phi / (bo * so - fd) := by
  have e : bo * so - fd = so * (bo - so * fd) := by grind
  have hso : Not (so = 0) := by grind
  have hd2 : Not (bo * so - fd = 0) := by
    intro h; rw [e] at h; grind
  grind

/-- Denominator of (31) lies in [delta, bo + zf] for so in {-1, 0, 1}. -/
theorem chi_denominator (bo fd zf so : F) (h1 : -zf <= fd) (h2 : fd <= zf)
    (hs : so = 1 \/ so = -1 \/ so = 0) (hz : 0 <= zf) :
    bo - zf <= bo - so * fd /\ bo - so * fd <= bo + zf := by
  rcases hs with h | h | h <;> subst h <;> constructor <;> grind

/-- (36)-(37): with chi = -Phi/b, Phi-dot = (s - sig)(-b + psi) + Py*yd + Pa*ad and
    b-dot = -Nd, the quotient rule gives chi-dot = (s - sig) + eps. -/
theorem chi_dot (s sig b psi Py yd Pa ad Phi Nd : F) (hb : Not (b = 0)) :
    -((s - sig) * (-b + psi) + Py * yd + Pa * ad) / b - Phi * Nd / (b * b)
      = (s - sig) + (-((s - sig) / b * psi) - (Py * yd + Pa * ad) / b - Phi * Nd / (b * b)) := by
  grind

/-- Two-sided product bound. -/
theorem prod_bound (c x C X : F) (hc1 : -C <= c) (hc2 : c <= C) (hx1 : -X <= x) (hx2 : x <= X) :
    c * x <= C * X /\ -(C * X) <= c * x := by
  have h1 := OrderedRing.mul_nonneg (by grind : (0:F) <= C - c) (by grind : (0:F) <= X - x)
  have h2 := OrderedRing.mul_nonneg (by grind : (0:F) <= C + c) (by grind : (0:F) <= X + x)
  have h3 := OrderedRing.mul_nonneg (by grind : (0:F) <= C - c) (by grind : (0:F) <= X + x)
  have h4 := OrderedRing.mul_nonneg (by grind : (0:F) <= C + c) (by grind : (0:F) <= X - x)
  constructor <;> grind

/-- |1/b| <= 1/delta when |b| >= delta > 0. -/
theorem inv_bound (b dl : F) (hd : 0 < dl) (hb : dl <= b \/ b <= -dl) :
    Inv.inv b <= Inv.inv dl /\ -(Inv.inv dl) <= Inv.inv b := by
  have hdn : Not (dl = 0) := by grind
  rcases hb with h | h
  . have hbp : 0 < b := by grind
    have hbn : Not (b = 0) := by grind
    have p := OrderedRing.mul_nonneg (by grind : (0:F) <= b - dl)
      (OrderedRing.mul_nonneg (inv_nn hd) (inv_nn hbp))
    have e : (b - dl) * (Inv.inv dl * Inv.inv b) = Inv.inv dl - Inv.inv b := by grind
    have q := inv_nn hbp
    have q2 := inv_nn hd
    constructor <;> grind
  . have hbp : 0 < -b := by grind
    have hbn : Not (b = 0) := by grind
    have hbn2 : Not (-b = 0) := by grind
    have p := OrderedRing.mul_nonneg (by grind : (0:F) <= -b - dl)
      (OrderedRing.mul_nonneg (inv_nn hd) (inv_nn hbp))
    have e : (-b - dl) * (Inv.inv dl * Inv.inv (-b)) = Inv.inv dl + Inv.inv b := by grind
    have e2 : Inv.inv (-b) = -(Inv.inv b) := by grind
    have q := inv_nn hbp
    have q2 := inv_nn hd
    constructor <;> grind

/-- (35): bound on eps in (37). ib = 1/b with |ib| <= id = 1/delta; |s - sig| <= 2,
    |Py| <= 2, |Pa| <= 2, 0 <= Phi <= a, |Nd| <= zN, |psi| <= PS, |yd| <= YD, |ad| <= AD. -/
theorem eps_bound (ib id c psi Py yd Pa ad Phi Nd a zN PS YD AD : F)
    (hib1 : -id <= ib) (hib2 : ib <= id)
    (hc1 : -2 <= c) (hc2 : c <= 2) (hPy1 : -2 <= Py) (hPy2 : Py <= 2)
    (hPa1 : -2 <= Pa) (hPa2 : Pa <= 2) (hPhi1 : 0 <= Phi) (hPhi2 : Phi <= a)
    (hN1 : -zN <= Nd) (hN2 : Nd <= zN)
    (hps1 : -PS <= psi) (hps2 : psi <= PS) (hy1 : -YD <= yd) (hy2 : yd <= YD)
    (ha1 : -AD <= ad) (ha2 : ad <= AD) :
    -(c * ib * psi) - (Py * yd + Pa * ad) * ib - Phi * Nd * (ib * ib)
        <= 2 * id * (PS + AD + YD) + zN * (id * id) * a
    /\ -(2 * id * (PS + AD + YD) + zN * (id * id) * a)
        <= -(c * ib * psi) - (Py * yd + Pa * ad) * ib - Phi * Nd * (ib * ib) := by
  have hPS : 0 <= PS := by grind
  have hYD : 0 <= YD := by grind
  have hAD : 0 <= AD := by grind
  have hzN : 0 <= zN := by grind
  have ha : 0 <= a := by grind
  have t1 := prod_bound c psi 2 PS hc1 hc2 hps1 hps2
  have t2 := prod_bound Py yd 2 YD hPy1 hPy2 hy1 hy2
  have t3 := prod_bound Pa ad 2 AD hPa1 hPa2 ha1 ha2
  have T : -(2 * PS + 2 * YD + 2 * AD) <= -(c * psi) - (Py * yd + Pa * ad)
      /\ -(c * psi) - (Py * yd + Pa * ad) <= 2 * PS + 2 * YD + 2 * AD := by
    constructor <;> grind
  have u1 := prod_bound ib (-(c * psi) - (Py * yd + Pa * ad)) id (2 * PS + 2 * YD + 2 * AD)
    hib1 hib2 T.1 T.2
  have u2 := prod_bound Phi Nd a zN (by grind) hPhi2 hN1 hN2
  have u3 := prod_bound ib ib id id hib1 hib2 hib1 hib2
  have hii : 0 <= ib * ib := sq_nn ib
  have u4 := prod_bound (ib * ib) (Phi * Nd) (id * id) (a * zN) (by grind) u3.1 u2.2 u2.1
  have e1 : -(c * ib * psi) - (Py * yd + Pa * ad) * ib - Phi * Nd * (ib * ib)
      = ib * (-(c * psi) - (Py * yd + Pa * ad)) - (ib * ib) * (Phi * Nd) := by grind
  have e2 : 2 * id * (PS + AD + YD) + zN * (id * id) * a
      = id * (2 * PS + 2 * YD + 2 * AD) + (id * id) * (a * zN) := by grind
  rw [e1, e2]
  constructor <;> grind

/-! ## Part D. Lemma 1 and Lemma 3 -/

/-- (27), first line, from (26): V = (vt^2 + qt^2)/2 + P, m = |qt| <= V/dl,
    -qt*Nd <= zN*m, vt*(f - fd) <= a*Dab. -/
theorem Vo_dot_bound (ao zN dl V P vq m a Dab qNd vD Vd : F)
    (hV : V = vq / 2 + P) (hvq : 0 <= vq) (hao : 0 <= ao)
    (hdl : 0 < dl) (hm : m * dl <= V) (hq : qNd <= zN * m) (hzN : 0 <= zN) (hD : vD <= a * Dab)
    (hVd : Vd = -ao * vq - ao * P + qNd + vD) :
    Vd <= -(ao - zN / dl) * V + a * Dab := by
  have hdn : Not (dl = 0) := by grind
  have k1 := OrderedRing.mul_le_mul_of_nonneg_left hm (OrderedRing.mul_nonneg hzN (inv_nn hdl))
  have e1 : zN * Inv.inv dl * (m * dl) = zN * m := by grind
  have e2 : zN * Inv.inv dl * V = zN / dl * V := by grind
  have k2 := OrderedRing.mul_nonneg hao hvq
  have e4 : ao * V = ao * vq / 2 + ao * P := by rw [hV]; grind
  have e3 : -(ao - zN / dl) * V = -(ao * vq / 2 + ao * P) + zN / dl * V := by
    rw [<- e4]; grind
  rw [e3, hVd]
  grind

/-- (25) from (27): a-dot * a = V-dot, V = a^2/2, a > 0, lam_o = (ao - zN/dl)/2. -/
theorem a_dot_bound (adot a Vd c D : F) (ha : 0 < a) (h1 : adot * a = Vd)
    (h2 : Vd <= -c * (a * a / 2) + a * D) : adot <= -(c / 2) * a + D := by
  have han : Not (a = 0) := by grind
  have h3 : adot * a <= -c * (a * a / 2) + a * D := by rw [h1]; exact h2
  have k := OrderedRing.mul_le_mul_of_nonneg_right h3 (inv_nn ha)
  have e1 : adot * a * Inv.inv a = adot := by grind
  have e2 : (-c * (a * a / 2) + a * D) * Inv.inv a = -(c / 2) * a + D := by grind
  grind

/-- lam_o >= ao/4 from delta >= 2 zN / ao (written as 2 zN <= dl * ao). -/
theorem lambda_o_bound (ao zN dl : F) (hdl : 0 < dl) (h : 2 * zN <= dl * ao) :
    ao / 4 <= (ao - zN / dl) / 2 := by
  have hdn : Not (dl = 0) := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_right h (inv_nn hdl)
  have e1 : dl * ao * Inv.inv dl = ao := by grind
  have e2 : 2 * zN * Inv.inv dl = 2 * (zN / dl) := by grind
  grind

/-- (44): |d_1| <= c_d a with c_d = a1 + a2 + ks + 1, using |chi| <= a/dl and 2 b <= dl. -/
theorem d1_bound (a1 a2 ks b dl a X : F) (hdl : 0 < dl) (hb : 2 * b <= dl)
    (ha : 0 <= a) (hX : X <= (a1 + a2 + ks) * a + b * (a / dl)) :
    X <= (a1 + a2 + ks + 1) * a := by
  have hdn : Not (dl = 0) := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_right hb (OrderedRing.mul_nonneg ha (inv_nn hdl))
  have e1 : dl * (a * Inv.inv dl) = a := by grind
  have e2 : 2 * b * (a * Inv.inv dl) = 2 * (b * (a / dl)) := by grind
  grind

/-- (43): coefficient of a_i collected from ks*b*chi and b*eps equals c_o. -/
theorem co_collect (ks b dl ao zN cd : F) (hD : Not (dl = 0)) :
    ks * b / dl + (2 * b / dl) * ((ao + 1) + (ao + zN / (2 * dl)) + cd) + b * zN / (dl * dl)
      = ks * b / dl + (2 * b / dl) * (2 * ao + 1 + cd) + 2 * b * zN / (dl * dl) := by grind

/-- (45): final step, t = 2 b / dl <= 1 and c_o <= 1. -/
theorem d2_final (t co X a : F) (ht : t <= 1) (hco : co <= 1) (hX : 0 <= X) (ha : 0 <= a) :
    t * X + co * a <= X + a := by
  have k1 := OrderedRing.mul_le_mul_of_nonneg_right ht hX
  have k2 := OrderedRing.mul_le_mul_of_nonneg_right hco ha
  grind

/-! ## Part E. P-function and Lyapunov analysis (Section IV-D, IV-E) -/

/-- (49), lower bound, interior branch: m - a/2 <= m^2/(2a), m = |y|. -/
theorem U_lower (m a : F) (ha : 0 < a) : m - a / 2 <= m * m / (2 * a) := by
  have h2 : (0:F) < 2 * a := by grind
  have hp := OrderedRing.mul_nonneg (inv_nn h2) (sq_nn (m - a))
  have hne : Not (a = 0) := by grind
  have key : m * m / (2 * a) - (m - a / 2) = Inv.inv (2 * a) * ((m - a) * (m - a)) := by grind
  grind
/-- (49), upper bound, interior branch: m^2/(2a) <= m for 0 <= m <= a. -/
theorem U_upper (m a : F) (ha : 0 < a) (hm : 0 <= m) (hma : m <= a) : m * m / (2 * a) <= m := by
  have h2 : (0:F) < 2 * a := by grind
  have hp := OrderedRing.mul_nonneg (inv_nn h2)
    (OrderedRing.mul_nonneg hm (by grind : (0:F) <= 2 * a - m))
  have hne : Not (a = 0) := by grind
  have key : m - m * m / (2 * a) = Inv.inv (2 * a) * (m * (2 * a - m)) := by grind
  grind
/-- Used for (63): y*sat(y/a) = m^2/a >= m - a/4 on the interior branch. -/
theorem sat_restoring (m a : F) (ha : 0 < a) : m - a / 4 <= m * m / a := by
  have hp := OrderedRing.mul_nonneg (inv_nn ha) (sq_nn (m - a / 2))
  have hne : Not (a = 0) := by grind
  have key : m * m / a - (m - a / 4) = Inv.inv a * ((m - a / 2) * (m - a / 2)) := by grind
  grind

/-- (62): cancellations in the derivative of V_L (scalar channel); sig, Ua, ad and the
    derivative e1nd of |e_1| are free. -/
theorem V_dot_identity {R : Type} [CommRing R]
    (a1 a2 ke k b e1 e2 eta NB NBd Nt d1 d2 sig Ua ad kap e1nd : R) :
    ke * e1 * (e2 - a1 * e1) + ke * e2 * (eta - a2 * e2 + d1)
      + eta * (-k * eta - ke * e2 + NB + Nt - b * sig + d2)
      + (b * sig - NB) * (eta - a2 * e2 + d1) - e2 * NBd
      + (b + Ua) * ad + kap * e1nd
    = ke * e1 * (e2 - a1 * e1) - a2 * ke * (e2 * e2) - k * (eta * eta)
      + eta * (Nt + d2) - a2 * e2 * (b * sig - NB) - e2 * NBd
      + (ke * e2 + b * sig - NB) * d1 + (b + Ua) * ad + kap * e1nd := by grind

/-- Young steps used between (66) and (67), each as a completed square. -/
theorem young_half (x y : F) : x * y <= x * x / 2 + y * y / 2 := by
  have h := sq_nn (x - y)
  grind
theorem young_weighted (c x y : F) (hc : 0 <= c) : c * x * y <= c / 2 * (x * x) + c / 2 * (y * y) := by
  have h := OrderedRing.mul_nonneg hc (sq_nn (x - y))
  grind
theorem young_rho (c n z : F) : c * n * z <= c * c / 2 * (n * n) + z * z / 2 := by
  have h := sq_nn (c * n - z)
  grind

/-- Gain consequence used in the proof: k >= 1 + a2/2 gives ke = k (a1 + k) >= k^2 >= 1 + a2. -/
theorem ke_lower (a1 a2 k : F) (ha1 : 0 <= a1) (ha2 : 0 <= a2) (hk : 1 + a2 / 2 <= k) :
    k * k <= k * (a1 + k) /\ 1 + a2 <= k * k := by
  have hk0 : (0:F) <= k := by grind
  have p1 := OrderedRing.mul_nonneg hk0 ha1
  have p2 := OrderedRing.mul_le_mul_of_nonneg_left hk hk0
  have p3 := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind : (0:F) <= 1 + a2 / 2)
  have p4 := sq_nn a2
  constructor <;> grind

/-- Region step: 2 V_L <= ke om^2 and ke >= 1 give |eta| <= ke om (n = |eta|, n^2 <= 2 V_L). -/
theorem eta_region (n ke om : F) (hn : 0 <= n) (ho : 0 <= om) (hke : 1 <= ke)
    (h : n * n <= ke * (om * om)) : n <= ke * om := by
  apply Std.not_lt.mp
  intro hc
  have hk0 : (0:F) <= ke := by grind
  have hko := OrderedRing.mul_nonneg hk0 ho
  have s1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hc) hko
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hc) hn
  have s3 := OrderedRing.mul_le_mul_of_nonneg_right hke (OrderedRing.mul_nonneg hko ho)
  have e1 : ke * (ke * om * om) = ke * om * (ke * om) := by grind
  have e2 : 1 * (ke * om * om) = ke * (om * om) := by grind
  have s4 := OrderedRing.mul_lt_mul_of_pos_right hc (by grind : (0:F) < n) <;> grind

/-- Region step in (65) and (66): |e_2| <= om and |eta| <= ke om give
    ke cd |e_2| A <= ke cd om A and (r3 cd + 1) |eta| A <= ke (r3 cd + 1) om A. -/
theorem region_products (ke cd r3 om y n A : F) (hke : 0 <= ke) (hcd : 0 <= cd) (hr3 : 0 <= r3)
    (hA : 0 <= A) (hyo : y <= om) (hno : n <= ke * om) :
    ke * cd * y * A <= ke * cd * om * A
    /\ (r3 * cd + 1) * n * A <= ke * (r3 * cd + 1) * om * A := by
  have c1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hke hcd) hA
  have s1 := OrderedRing.mul_le_mul_of_nonneg_left hyo c1
  have c2 : (0:F) <= r3 * cd + 1 := by
    have := OrderedRing.mul_nonneg hr3 hcd
    grind
  have s2 := OrderedRing.mul_le_mul_of_nonneg_left hno (OrderedRing.mul_nonneg c2 hA)
  constructor <;> grind

/-- (63)-(66) substituted into (62) imply (67) and, with the gain conditions
    (53)-(57), the first inequality in (68).
    e = |e_1|, y = |e_2|, y1 = |e_2|_1, n = |eta|, A = |a|_1, z = |z| with z^2 = e^2 + y^2;
    r1, r2, r3 = rho_1(om), rho_2(om), rho_3(om); g1, g2 = gamma_1, gamma_2; lam = lambda_V. -/
theorem lyapunov_estimate
    (a1 a2 a3 ke k b g1 g2 r1 r2 r3 rho kap c4 c5 cd om lam e y y1 n A z : F)
    (hlam : 0 <= lam) (hb : 0 <= b) (hr1 : 0 <= r1) (ha2n : 0 <= a2)
    (he : 0 <= e) (hy : 0 <= y) (hA : 0 <= A) (hke : 1 + a2 <= ke)
    (hz2 : z * z = e * e + y * y) (hze : z <= e + y) (hyy : y <= y1)
    (hkap : kap = b * r1) (hrho : rho = r3 + (r2 + 2 * r1) * (r2 + 2 * r1) / 2)
    (hc4 : c4 = a2 * b / 4 + (b + g1) * cd) (hc5 : c5 = ke * ((1 + r3) * cd + 1))
    (G1 : 2 * lam + 1 <= a1) (G2 : lam + 1 <= a2)
    (G3 : g2 + 2 * b * r1 + 2 * lam * (b + g1) <= a2 * (b - g1))
    (G4 : lam + 1 + a2 / 2 + rho <= k)
    (G5 : 16 * lam * b + 8 * (c4 + c5 * om) <= a3 * b) :
    ke * (e * y) - a1 * ke * (e * e) - a2 * ke * (y * y) - k * (n * n)
      + ((r3 + 1) * (n * n) + a2 * n * y + (r2 + 2 * r1) * n * z + ke * (r3 * cd + 1) * om * A)
      + (-(a2 * (b - g1) - g2) * y1 + a2 * b / 4 * A)
      + (ke * cd * om * A + (b + g1) * cd * A)
      + (-(a3 * b / 8) * A + b * r1 * z)
      + kap * (-a1 * e + y)
    <= -2 * lam * (ke / 2 * (e * e + y * y) + n * n / 2 + kap * e + (b + g1) * y1 + b * A) := by
  subst hkap hrho hc4 hc5
  have Y1 := young_half e y
  have Y2 := young_weighted a2 n y ha2n
  have Y3 := young_rho (r2 + 2 * r1) n z
  have hke0 : (0:F) <= ke := by grind
  have hke1 : (1:F) <= ke := by grind
  have hbr := OrderedRing.mul_nonneg hb hr1
  have Y1k := OrderedRing.mul_le_mul_of_nonneg_left Y1 hke0
  have L1 := OrderedRing.mul_le_mul_of_nonneg_left hze hbr
  have L2 := OrderedRing.mul_le_mul_of_nonneg_left hyy (by grind : (0:F) <= 2 * (b * r1))
  -- quadratic coefficients
  have Q1 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : lam + 1 / 2 <= a1 - lam - 1 / 2 + 0) hke0
  have Q1' := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (1:F) / 2 <= a1 - 1 / 2 - lam) hke0
  have Q2' := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (1:F) / 2 <= a2 - 1 / 2 - lam) hke0
  have E1 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (1:F) / 2 <= (a1 - 1 / 2 - lam) * ke) (sq_nn e)
  have E2 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (1 + a2) / 2 <= (a2 - 1 / 2 - lam) * ke) (sq_nn y)
  have E3 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : lam + 1 + a2 / 2 + (r3 + (r2 + 2 * r1) * (r2 + 2 * r1) / 2) <= k) (sq_nn n)
  -- linear coefficients
  have M1 := OrderedRing.mul_le_mul_of_nonneg_right G1 (OrderedRing.mul_nonneg hbr he)
  have hy1 : (0:F) <= y1 := by grind
  have M2 := OrderedRing.mul_le_mul_of_nonneg_right G3 hy1
  have M3 := OrderedRing.mul_le_mul_of_nonneg_right G5 hA
  grind

/-- (61), second inequality in (68): the bracket dominates V_L when
    V_L <= bracket; stated as monotonicity in the rate. -/
theorem rate_step (lam Vup V : F) (hlam : 0 <= lam) (h : V <= Vup) :
    -2 * lam * Vup <= -2 * lam * V := by
  have k := OrderedRing.mul_le_mul_of_nonneg_left h (by grind : (0:F) <= 2 * lam)
  grind

/-- Consequences of (58) used at the start of the proof: with dl = beta_2 - gamma_0,
    dl >= 2 g1 / a3 and dl >= b c6, c6 = 3k + 2 a1 + 2 a2 + 5 a3 + 4, give c_o <= 1
    and dl >= 2 b, where c_o is (43) with cd = a1 + a2 + k + 1. -/
theorem co_le_one (a1 a2 a3 k b g1 dl : F) (hdl : 0 < dl) (hb : 0 <= b)
    (ha1 : 0 <= a1) (ha2 : 0 <= a2) (ha3 : 0 <= a3) (hk : 0 <= k)
    (h1 : 2 * g1 <= dl * a3) (h2 : b * (3 * k + 2 * a1 + 2 * a2 + 5 * a3 + 4) <= dl) :
    k * b / dl + (2 * b / dl) * (2 * a3 + 1 + (a1 + a2 + k + 1)) + 2 * b * g1 / (dl * dl) <= 1
    /\ 2 * b <= dl := by
  have hdn : Not (dl = 0) := by grind
  have hi := inv_nn hdl
  have hbi := OrderedRing.mul_nonneg hb hi
  have t1 := OrderedRing.mul_le_mul_of_nonneg_left h1 (OrderedRing.mul_nonneg hbi hi)
  have e1 : b * Inv.inv dl * Inv.inv dl * (dl * a3) = b * a3 * Inv.inv dl := by grind
  have e2 : b * Inv.inv dl * Inv.inv dl * (2 * g1) = 2 * b * g1 / (dl * dl) := by grind
  have t2 := OrderedRing.mul_le_mul_of_nonneg_right h2 hi
  have e3 : dl * Inv.inv dl = 1 := by grind
  have e4 : b * (3 * k + 2 * a1 + 2 * a2 + 5 * a3 + 4) * Inv.inv dl
      = k * b / dl + (2 * b / dl) * (2 * a3 + 1 + (a1 + a2 + k + 1)) + b * a3 * Inv.inv dl := by
    grind
  have p1 := OrderedRing.mul_nonneg hb hk
  have p2 := OrderedRing.mul_nonneg hb ha1
  have p3 := OrderedRing.mul_nonneg hb ha2
  have p4 := OrderedRing.mul_nonneg hb ha3
  constructor <;> grind

/-- Used in Remark 1: (x - k e)^2 / 2 <= x^2 + k^2 e^2. -/
theorem half_square (x k e : F) :
    (x - k * e) * (x - k * e) / 2 <= x * x + k * k * (e * e) := by
  have h := sq_nn (x + k * e)
  grind

/-- (70): the upper bound in (61) at t_0, multiplied by 2 / ke, equals W^2 in (59).
    Z = |e_1(t_0)|^2 + |e_2(t_0)|^2, N = |eta(t_0)|^2, L = kap |e_1| + (b + g1) |e_2|_1 + b |a|_1 at t_0. -/
theorem V0_exact (ke Z N L : F) (hke : 0 < ke) :
    2 / ke * (ke / 2 * Z + N / 2 + L) = Z + 1 / ke * (N + 2 * L) := by
  have hne : Not (ke = 0) := by grind
  grind

/-- Remark 1: with x-hat(t_0) = x(t_0), W^2 <= E1 + 3 E2 + (2 / ke) (X + L). E1, E2 = squared norms of
    e_1(t_0), e_2(t_0); H = |eta(t_0)|^2 / 2 <= X + k^2 E2 with X = |f - mu|^2 at t_0; L = the linear terms
    kap |e_1| + (b + g1) |e_2|_1 + b |e_2-tilde|_1 at t_0. -/
theorem V0_bound (ke k E1 E2 H X L : F) (hke : 0 < ke) (hE2 : 0 <= E2)
    (hH : H <= X + k * k * E2) (hk : k * k <= ke) :
    2 / ke * (ke / 2 * (E1 + E2) + H + L) <= E1 + 3 * E2 + 2 / ke * (X + L) := by
  have hne : Not (ke = 0) := by grind
  have hi := inv_nn hke
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right hk hE2
  have s2 := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : H <= X + ke * E2) (by grind : (0:F) <= 2 * Inv.inv ke)
  have e1 : 2 / ke * (ke / 2 * (E1 + E2) + H + L)
      = E1 + E2 + 2 * Inv.inv ke * H + 2 * Inv.inv ke * L := by grind
  have e2 : 2 * Inv.inv ke * (X + ke * E2) = 2 * Inv.inv ke * X + 2 * E2 := by grind
  grind

/-- (71): |z|^2 <= 2 V_L / ke from the lower bound in (61). -/
theorem z_bound (ke Z V : F) (hke : 0 < ke) (h : ke / 2 * Z <= V) : Z <= 2 / ke * V := by
  have hne : Not (ke = 0) := by grind
  have s := OrderedRing.mul_le_mul_of_nonneg_left h (by
    have hi := inv_nn hke
    grind : (0:F) <= 2 * Inv.inv ke)
  have e1 : 2 * Inv.inv ke * (ke / 2 * Z) = Z := by grind
  grind

/-! ## Part F. Size of the set of initial errors (Remark 1) -/

/-- With om = 3 rho and ke > (rho + kap + (2 b + g1) sn) / (3 rho) (sn = sqrt n), every sigma with
    |sigma| <= rho has W(sigma)^2 < om^2. E = |s1|^2 + 3 |s2|^2 <= 3 rho^2;
    S = |s4|^2 + kap |s1| + (b + g1) |s2|_1 + b |s3|_1 <= rho (rho + kap + (2 b + g1) sn). -/
theorem semiglobal_set (ke rho c E S : F) (hke : 0 < ke) (hr : 0 < rho)
    (hE : E <= 3 * (rho * rho)) (hS : S <= rho * c) (hk : c < 3 * rho * ke) :
    E + 2 / ke * S < (3 * rho) * (3 * rho) := by
  have hne : Not (ke = 0) := by grind
  have hi := inv_pos' hke
  have s1 := OrderedRing.mul_le_mul_of_nonneg_left hS (by grind : (0:F) <= 2 * Inv.inv ke)
  have s2 := OrderedRing.mul_lt_mul_of_pos_left hk
    (by
      have := OrderedRing.mul_pos hr hi
      grind : (0:F) < 2 * (rho * Inv.inv ke))
  have e1 : 2 * (rho * Inv.inv ke) * (3 * rho * ke) = 6 * (rho * rho) := by grind
  have e2 : 2 * Inv.inv ke * (rho * c) = 2 * (rho * Inv.inv ke) * c := by grind
  have e3 : 2 / ke * S = 2 * Inv.inv ke * S := by grind
  grind

/-! ## Part G. Why the denominator of chi cannot be replaced by a constant -/

/-- With chi' = -so*Phi/bo, the leading term of chi'-dot is (s - sig)(1 - so*fd/bo):
    the mismatch is not cancelled with unit coefficient. -/
theorem constant_denominator (s sig so fd bo : F) (hs : so * so = 1) (hb : Not (bo = 0)) :
    -(so * ((s - sig) * (-(bo * so - fd)))) / bo = (s - sig) * (1 - so * fd / bo) := by
  have e : so * ((s - sig) * (-(bo * so - fd))) = (s - sig) * (so * fd - bo * (so * so)) := by
    grind
  rw [e, hs]; grind

/-- The exact factor is the sum of the geometric series in x = so*fd/bo (three-term check). -/
theorem geometric_partial (so fd bo : F) (hb : Not (bo = 0)) :
    (bo - so * fd) * ((1 + so * fd / bo + (so * fd / bo) * (so * fd / bo)) / bo)
      = 1 - (so * fd / bo) * (so * fd / bo) * (so * fd / bo) := by grind

/-- The residual factor s - sig does not shrink with a: for every a > 0 the point
    e_2 = 0, e_2-tilde = -a is admissible (|e_2-tilde| <= a) and has e_2 - e_2-tilde > 0,
    so sgn(e_2 - e_2-tilde) = 1, while e_2/a = 0, so sat(e_2/a) = 0. -/
theorem mismatch_not_small (a : F) (ha : 0 < a) :
    Exists fun e2 : F => Exists fun vt : F =>
      -a <= vt /\ vt <= a /\ 0 < e2 - vt /\ e2 / a = 0 := by
  refine Exists.intro 0 (Exists.intro (-a) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;> grind

/-! ## Part G. Feasibility of the gain conditions -/

/-- (55) is solvable: with r1 = rho_1(omega), any a2 > 2 (r1 + lam) and any
    b > (g1 a2 + g2 + 2 lam g1) / (a2 - 2 r1 - 2 lam), stated without division as hb,
    satisfy the gain condition (55) on beta_1. -/
theorem g3_feasible (a2 b g1 g2 r1 lam : F) (ha : 0 < a2)
    (hb : g1 * a2 + g2 + 2 * lam * g1 < b * (a2 - 2 * r1 - 2 * lam)) :
    g1 + (g2 + 2 * b * r1 + 2 * lam * (b + g1)) / a2 < b := by
  have hne : Not (a2 = 0) := by grind
  have hi := inv_pos' ha
  have hx : 0 < (b - g1) * a2 - (g2 + 2 * b * r1 + 2 * lam * (b + g1)) := by grind
  have s := OrderedRing.mul_pos hx hi
  have e : ((b - g1) * a2 - (g2 + 2 * b * r1 + 2 * lam * (b + g1))) * Inv.inv a2
      = (b - g1) - (g2 + 2 * b * r1 + 2 * lam * (b + g1)) / a2 := by grind
  grind

/-- (55) as stated in the manuscript: b > g1 and a2 > (g2 + 2 b r1 + 2 lam (b + g1)) / (b - g1),
    written without division as hb, give the inequality used in the proof,
    a2 (b - g1) - g2 - 2 b r1 >= 2 lam (b + g1), and the equivalent form b > g1 + (...)/a2. -/
theorem g3_alpha_form (a2 b g1 g2 r1 lam : F) (ha : 0 < a2)
    (hb : g2 + 2 * b * r1 + 2 * lam * (b + g1) < a2 * (b - g1)) :
    2 * lam * (b + g1) <= a2 * (b - g1) - g2 - 2 * b * r1
    /\ g1 + (g2 + 2 * b * r1 + 2 * lam * (b + g1)) / a2 < b := by
  have hne : Not (a2 = 0) := by grind
  have hi := inv_pos' ha
  have hx : 0 < (b - g1) * a2 - (g2 + 2 * b * r1 + 2 * lam * (b + g1)) := by grind
  have s := OrderedRing.mul_pos hx hi
  have e : ((b - g1) * a2 - (g2 + 2 * b * r1 + 2 * lam * (b + g1))) * Inv.inv a2
      = (b - g1) - (g2 + 2 * b * r1 + 2 * lam * (b + g1)) / a2 := by grind
  constructor <;> grind

end Ordered

#print axioms r_expression
#print axioms ra_dot
#print axioms chi_dot
#print axioms eps_bound
#print axioms lyapunov_estimate
#print axioms co_le_one
#print axioms V0_exact
#print axioms V0_bound
#print axioms semiglobal_set
#print axioms constant_denominator
#print axioms g3_feasible
#print axioms g3_alpha_form
