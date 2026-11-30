import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two distinct affine corrections to a polynomial of degree at least three
cannot both eliminate all simple roots over an algebraically closed field
of characteristic zero. This file proves the complex part of the manuscript. -/

namespace ExceptionalLines
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def NoSimple (p : K[X]) : Prop :=
  ∀ x : K, p.eval x = 0 → p.derivative.eval x = 0

private theorem divides_derivative_square {p : K[X]} (hp : p ≠ 0)
    (h : NoSimple p) : p ∣ p.derivative * p.derivative :=
  (Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul hp).mp h

private theorem divides_wronskian_square (p q : K[X]) (hp : p ≠ 0) (h : NoSimple p) :
    p ∣ (p * q.derivative - p.derivative * q)^2 := by
  obtain ⟨w, hw⟩ := divides_derivative_square hp h
  refine ⟨p*q.derivative^2 - 2*q.derivative*p.derivative*q + w*q^2, ?_⟩
  linear_combination q^2 * hw

theorem affine_difference_rigid (p q : K[X]) (a b : K)
    (hd : q-p = C a*X+C b) (deg : 3 ≤ p.natDegree)
    (pbad : NoSimple p) (qbad : NoSimple q) : p = q := by
  classical
  by_contra unequal
  have difference_ne : q-p ≠ 0 := sub_ne_zero.mpr (Ne.symm unequal)
  have small : (q-p).natDegree ≤ 1 := by rw [hd]; compute_degree!
  have qdeg : q.natDegree = p.natDegree := by
    have h := natDegree_add_eq_left_of_natDegree_lt (p := p) (q := q-p)
      (show (q-p).natDegree < p.natDegree by omega)
    simpa only [add_sub_cancel] using (show (p + (q-p)).natDegree = _ from h)
  have pn : p ≠ 0 := by intro hz; simp [hz] at deg
  have qn : q ≠ 0 := by intro hz; rw [hz,natDegree_zero] at qdeg; omega
  have derivative_difference : q.derivative-p.derivative = C a := by
    have h := congrArg Polynomial.derivative hd
    simpa using h
  have cop : IsCoprime p q := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K p q).mpr
    intro t
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
    by_contra! both
    have ep := pbad t both.1
    have eq := qbad t both.2
    have ha := congrArg (Polynomial.eval t) derivative_difference
    have hb := congrArg (Polynomial.eval t) hd
    simp only [eval_sub, eval_C, eq, ep, sub_self] at ha
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, both.1, both.2,
      ← ha, zero_mul, zero_add, sub_self] at hb
    exact difference_ne (by simp [hd, ← ha, ← hb])
  let W := p*q.derivative - p.derivative*q
  have wn : W ≠ 0 := by
    intro zero
    have cross : p*q.derivative = p.derivative*q := sub_eq_zero.mp zero
    have dv : p ∣ p.derivative := cop.dvd_of_dvd_mul_right (cross ▸ dvd_mul_right p q.derivative)
    have dn : p.derivative ≠ 0 := by
      intro dz
      have := natDegree_eq_zero_of_derivative_eq_zero dz
      omega
    have upper := natDegree_le_of_dvd dv dn
    have lower := natDegree_derivative_lt (p := p) (by omega)
    omega
  have wbound : W.natDegree ≤ p.natDegree := by
    have id : W = p*C a - p.derivative*(q-p) := by
      dsimp [W]
      rw [← derivative_difference]
      ring
    rw [id]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le (p := p) (q := C a)).trans (by simp)
    · have h := natDegree_derivative_lt (p := p) (by omega)
      exact (natDegree_mul_le (p := p.derivative) (q := q-p)).trans (by omega)
  have divp : p ∣ W^2 := divides_wronskian_square p q pn pbad
  have divq : q ∣ W^2 := by
    convert divides_wronskian_square q p qn qbad using 1
    dsimp [W]
    ring
  obtain ⟨h, factor⟩ := cop.mul_dvd divp divq
  have hn : h ≠ 0 := by intro hz; exact (pow_ne_zero 2 wn) (by simpa [hz] using factor)
  have degrees := congrArg Polynomial.natDegree factor
  rw [natDegree_pow, natDegree_mul (mul_ne_zero pn qn) hn,
    natDegree_mul pn qn, qdeg] at degrees
  have constant : h.natDegree = 0 := by omega
  let v := h.coeff 0
  have vh : h = C v := eq_C_of_natDegree_eq_zero constant
  have vn : v ≠ 0 := by intro z; exact hn (by simp [vh,z])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq v⁻¹ (by decide : 0 < 2)
  let T := C s * W
  have tsq : T^2 = p*q := by
    dsimp [T]
    rw [mul_pow, ← map_pow, hs, factor, vh]
    calc
      C v⁻¹ * (p*q*C v) = (C v⁻¹ * C v)*(p*q) := by ring
      _ = p*q := by rw [← map_mul, inv_mul_cancel₀ vn, map_one, one_mul]
  let U := p+q+2*T
  let V := p+q-2*T
  have prod : U*V = (q-p)^2 := by
    dsimp [U,V]
    linear_combination -4*tsq
  have nonzero : U*V ≠ 0 := prod ▸ pow_ne_zero 2 difference_ne
  have both := mul_ne_zero_iff.mp nonzero
  have sd := congrArg Polynomial.natDegree prod
  rw [natDegree_mul both.1 both.2, natDegree_pow] at sd
  have ub : U.natDegree ≤ 2 := by omega
  have vb : V.natDegree ≤ 2 := by omega
  have ob : (U+V-2*(q-p)).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ub vb)) ?_)
    have base : (2 : K[X]).natDegree = 0 := by simp
    exact (natDegree_mul_le (p := 2) (q := q-p)).trans (by omega)
  have id : U+V-2*(q-p) = C (4:K)*p := by
    dsimp [U,V]
    rw [show C (4:K) = (4:K[X]) from map_ofNat _ 4]
    ring
  rw [id,natDegree_C_mul (by norm_num : (4:K) ≠ 0)] at ob
  omega

theorem unique_exceptional_line (f : K[X]) (hn : 3 ≤ f.natDegree)
    (a b s t : K) (h₁ : NoSimple (f-(C a*X+C b)))
    (h₂ : NoSimple (f-(C s*X+C t))) : a = s ∧ b = t := by
  let p := f-(C a*X+C b)
  let q := f-(C s*X+C t)
  have low : (C a*X+C b : K[X]).natDegree ≤ 1 := by compute_degree!
  have d : p.natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have diff : q-p = C (a-s)*X+C (b-t) := by dsimp [p,q]; simp only [map_sub]; ring
  have same := affine_difference_rigid p q (a-s) (b-t) diff (by omega) h₁ h₂
  rw [same,sub_self] at diff
  have slope := congrArg (fun w : K[X] => w.coeff 1) diff
  have intercept := congrArg (fun w : K[X] => w.coeff 0) diff
  simp at slope intercept
  exact ⟨sub_eq_zero.mp slope.symm,sub_eq_zero.mp intercept.symm⟩

#print axioms unique_exceptional_line

/-- Multiplying the normalized real seed minus its target line by -2 gives this pencil. -/
def quintic {F : Type*} [CommRing F] (a b : F) : F[X] :=
  X^5-X^3+C a*X+C b

theorem quintic_complex_simple (a b : K) :
    ∃ t : K, (quintic a b).eval t = 0 ∧ (quintic a b).derivative.eval t ≠ 0 := by
  classical
  let p := quintic a b
  let r : K[X] := C (4-15*a)*X^4 - C (25*b)*X^3 - C a*X^2 + C (5*b)*X + C (a^2)
  have dp : p.degree = 5 := by dsimp [p,quintic]; compute_degree!
  have pn : p ≠ 0 := by intro z; rw [z,degree_zero] at dp; exact WithBot.bot_ne_coe dp
  have dr : r.degree ≤ 4 := by dsimp [r]; compute_degree!
  have id : p.derivative*p.derivative = p*(25*X^3-5*X) + r := by
    dsimp [p,quintic,r]
    apply Polynomial.funext
    intro t
    simp [derivative_sub, derivative_mul]
    ring
  by_contra! h
  have dv := divides_derivative_square pn h
  rw [id] at dv
  have rz := Polynomial.eq_zero_of_dvd_of_degree_lt
    ((dvd_add_right (dvd_mul_right _ _)).mp dv)
    (show r.degree < p.degree by rw [dp]; exact dr.trans_lt (by decide))
  have e := congrArg (fun w : K[X] => w.coeff 2) rz
  have d := congrArg (fun w : K[X] => w.coeff 4) rz
  change r.coeff 2 = (0 : K[X]).coeff 2 at e
  change r.coeff 4 = (0 : K[X]).coeff 4 at d
  simp only [r,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at e d
  norm_num at e d
  have az : a=0 := e
  rw [az] at d
  norm_num at d

theorem quintic_real_contact (r : ℝ) (hr : r^2 = 3/10) (t : ℝ) :
    (quintic (9/20) (-6*r/25)).eval t = 0 ↔ t = r := by
  have factor : (quintic (9/20) (-6*r/25)).eval t =
      (t-r)^3*((t+3*r/2)^2+1/8) := by
    simp only [quintic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    linear_combination (9*r^3/4-15*r^2*t/4+r*(4/5-5*t^2/4)+15*t^3/4-3*t/2)*hr
  rw [factor]
  have pos : 0 < (t+3*r/2)^2+1/8 := by nlinarith [sq_nonneg (t+3*r/2)]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with ht | hz
    · simpa [sub_eq_zero] using ht
    · exact False.elim (pos.ne' hz)
  · rintro rfl
    simp

theorem quintic_real_no_simple (r : ℝ) (hr : r^2 = 3/10) :
    NoSimple (quintic (9/20) (-6*r/25)) := by
  intro t h
  have ht := (quintic_real_contact r hr t).mp h
  subst t
  simp [quintic,derivative_sub,derivative_mul]
  linear_combination (5*r^2-3/2)*hr

#print axioms quintic_complex_simple
#print axioms quintic_real_no_simple

omit [IsAlgClosed K] in
/-- At gamma = 1/8 the residual quartic is a square only at the marked root 0. -/
theorem complex_quartic_square_iff (w : K) :
    (∃ h k : K, 2*h=w ∧ h^2+2*k=w^2-1 ∧ 2*h*k=w^3-w ∧
      k^2=1/4+2*w^2-4*w^4) ↔ w=0 := by
  constructor
  · rintro ⟨h,k,h₁,h₂,h₃,h₄⟩
    have eh : h=w/2 := by linear_combination h₁/2
    subst h
    have ek : k=3*w^2/8-1/2 := by linear_combination h₂/2
    subst k
    have s : w*(5*w^2-4)=0 := by linear_combination -8*h₃
    have v : w^2*(265*w^2-152)=0 := by linear_combination 64*h₄
    rcases mul_eq_zero.mp s with z | z
    · exact z
    · by_contra hn
      have z' := (mul_eq_zero.mp v).resolve_left (pow_ne_zero 2 hn)
      have absurd : (60:K)=0 := by linear_combination z' - 53*z
      norm_num at absurd
  · rintro rfl
    exact ⟨0,-1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Exact image of a surjection after deleting one possible source. -/
theorem deletion_of_one {S T U : Type*} (F : S → T) (G : T → U)
    (b : T) (y : U) (onto : Function.Surjective G)
    (imF : ∀ t, (∃ x, F x=t) ↔ t≠b) :
    (¬ ∃ x, G (F x)=y) ↔ G b=y ∧ ∀ t, G t=y → t=b := by
  constructor
  · intro lost
    have single : ∀ t, G t=y → t=b := by
      intro t ht
      by_contra hn
      obtain ⟨x,hx⟩ := (imF t).mpr hn
      exact lost ⟨x,(congrArg G hx).trans ht⟩
    obtain ⟨t,ht⟩ := onto y
    exact ⟨(congrArg G (single t ht)).symm.trans ht,single⟩
  · rintro ⟨_,single⟩ ⟨x,hx⟩
    exact ((imF (F x)).mp ⟨x,rfl⟩) (single _ hx)

#print axioms complex_quartic_square_iff
#print axioms deletion_of_one

/-- A point disappears after the next iterate iff all its predecessors were gone. -/
def Missing {X : Type*} (e : X → X) : ℕ → X → Prop
  | 0, _ => False
  | n+1, y => ∀ x, e x=y → Missing e n x

theorem missing_is_iterate_gap {X : Type*} (e : X → X) (n : ℕ) (y : X) :
    Missing e n y ↔ ¬ ∃ z, (e^[n]) z=y := by
  induction n generalizing y with
  | zero => simp [Missing]
  | succ n ih =>
    constructor
    · intro h ⟨z,hz⟩
      rw [Function.iterate_succ_apply'] at hz
      exact (ih _).mp (h _ hz) ⟨z,rfl⟩
    · intro h x hx
      apply (ih x).mpr
      rintro ⟨z,rfl⟩
      exact h ⟨z,by rw [Function.iterate_succ_apply']; exact hx⟩

/-- The assigned day is the first missing iterate on each finite chain;
    day zero describes all points outside the chosen vertices. -/
theorem exact_chain_days {X : Type*} (e : X → X) (day : X → ℕ)
    (edge : X → X → Prop)
    (holes : ∀ y, day y=1 ↔ ¬ ∃ x, e x=y)
    (interior : ∀ x y, edge x y →
      e x=y ∧ day y=day x+1 ∧ ∀ z, e z=y → z=x)
    (predecessor : ∀ y, 1<day y → ∃ x, 0<day x ∧ edge x y)
    (terminal : ∀ x, 0<day x → edge x (e x) ∨ ∃ z, e z=e x ∧ day z=0)
    (n : ℕ) (y : X) :
    (¬ ∃ z, (e^[n]) z=y) ↔ 0<day y ∧ day y≤n := by
  classical
  rw [← missing_is_iterate_gap]
  induction n generalizing y with
  | zero => simp [Missing]; omega
  | succ n ih =>
    constructor
    · intro h
      by_cases hr : day y=1
      · omega
      have existsPre : ∃ x, e x=y := by
        by_contra hn
        exact hr ((holes y).mpr hn)
      obtain ⟨x,hx⟩ := existsPre
      have hd := (ih x).mp (h x hx)
      rcases terminal x hd.1 with he | ⟨z,hz,zero⟩
      · rw [hx] at he
        have step := (interior x y he).2.1
        omega
      · have impossible := (ih z).mp (h z (hz.trans hx))
        omega
    · rintro ⟨hy,hb⟩ z hz
      by_cases hr : day y=1
      · exact False.elim ((holes y).mp hr ⟨z,hz⟩)
      obtain ⟨x,hx,he⟩ := predecessor y (by omega)
      obtain ⟨_,step,one⟩ := interior x y he
      rw [one z hz]
      exact (ih x).mpr ⟨hx,by omega⟩

#print axioms missing_is_iterate_gap
#print axioms exact_chain_days

/-- The cleared equations of the BGV plane seed on a nonzero vertical line.
    With exponent n+1 = d-1 this covers all d >= 2. -/
theorem vertical_plane_fibre {F : Type*} [Field F] (δ β γ x y : F)
    (g : F → F) (n : ℕ) (hb : β≠0) (hg : g β=0) :
    (y*(δ+x*y)=β ∧ γ*y=((δ+x*y)*g β)^(n+1)-1) ↔
      γ≠0 ∧ y=(-1)/γ ∧ x=(β/y-δ)/y := by
  simp only [hg,mul_zero,zero_pow (Nat.succ_ne_zero n),zero_sub]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hy : y≠0 := by intro h; exact hb (by simpa [h] using h₁.symm)
    have hc : γ≠0 := by intro h; simp [h] at h₂
    refine ⟨hc,(eq_div_iff hc).2 (by simpa [mul_comm] using h₂),?_⟩
    apply (eq_div_iff hy).2
    apply eq_sub_iff_add_eq.mpr
    apply (eq_div_iff hy).2
    calc
      (x*y+δ)*y = y*(δ+x*y) := by ring
      _ = β := h₁
  · rintro ⟨hc,hy,hx⟩
    have hn : y≠0 := by rw [hy]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hc
    constructor
    · rw [hx]
      field_simp [hn]
      ring
    · rw [hy]
      field_simp [hc]

#print axioms vertical_plane_fibre

section Binary
variable {L : Type*} [Field L]

def binarySeed (z : L × L) : L × L :=
  (z.2*(1+z.1*z.2), z.1+(1+z.1*z.2)^2)

def binaryMap (z : L × L) : L × L := binarySeed (z.2,z.1+z.2)

private theorem seed_identity (x y : L) :
    (binarySeed (x,y)).2*y^2+y =
    (binarySeed (x,y)).1^2+(binarySeed (x,y)).1 := by
  dsimp [binarySeed]
  ring

private theorem seed_from_root (b c y : L) (hy : y≠0)
    (he : c*y^2+y=b^2+b) : ∃ x, binarySeed (x,y)=(b,c) := by
  refine ⟨(b-y)/y^2,?_⟩
  have hu : 1+(b-y)/y^2*y=b/y := by field_simp; ring
  apply Prod.ext
  · change y*(1+(b-y)/y^2*y)=b
    rw [hu]
    field_simp
  · change (b-y)/y^2+(1+(b-y)/y^2*y)^2=c
    rw [hu]
    field_simp
    linear_combination -he

private theorem seed_coverage [IsAlgClosed L] (b c : L) (ok : b≠-1 ∨ c≠0) :
    ∃ z : L × L, binarySeed z=(b,c) := by
  by_cases hb : b=0
  · subst b
    exact ⟨(c-1,0), by simp [binarySeed]⟩
  have finish : ∀ y : L, y≠0 → c*y^2+y=b^2+b → ∃ z, binarySeed z=(b,c) := by
    intro y hy he
    obtain ⟨x,hx⟩ := seed_from_root b c y hy he
    exact ⟨(x,y),hx⟩
  by_cases hn : b=-1
  · obtain hc := ok.resolve_left (by simpa using hn)
    subst b
    apply finish (-(1:L)/c) (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hc)
    field_simp
    ring
  have hsum : b^2+b≠0 := by
    rw [show b^2+b=b*(b+1) by ring]
    exact mul_ne_zero hb (by intro h; apply hn; linear_combination h)
  by_cases hc : c=0
  · apply finish (b^2+b) hsum
    simp [hc]
  let q : L[X] := C c*X^2+X-C (b^2+b)
  have dq : q.degree=2 := by dsimp [q]; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root q (by rw [dq]; decide)
  have he : c*y^2+y=b^2+b := by
    apply sub_eq_zero.mp
    simpa [q,Polynomial.IsRoot] using hy
  apply finish y _ he
  intro hz
  apply hsum
  simpa [hz] using he.symm

private theorem seed_missing (x y : L) : binarySeed (x,y) ≠ (-1,0) := by
  intro bad
  have h := seed_identity x y
  rw [bad] at h
  simp at h
  have b := congrArg Prod.fst bad
  simp [binarySeed,h] at b

private theorem map_coverage [IsAlgClosed L] (b c : L) :
    (∃ z, binaryMap z=(b,c)) ↔ (b,c)≠(-1,0) := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩ eq
    exact seed_missing y (x+y) (h.trans eq)
  · intro good
    have ok : b≠-1 ∨ c≠0 := by
      by_contra! fail
      exact good (Prod.ext fail.1 fail.2)
    obtain ⟨⟨x,y⟩,h⟩ := seed_coverage b c ok
    exact ⟨(y-x,x), by simpa [binaryMap] using h⟩

private theorem seed_m1_one (x y : L) (h : binarySeed (x,y)=(-1,1)) :
    x=0 ∧ y=-1 := by
  have id := seed_identity x y
  rw [h] at id
  dsimp at id
  have yy : y*(y+1)=0 := by linear_combination id
  have hb := congrArg Prod.fst h
  change y*(1+x*y) = -1 at hb
  rcases mul_eq_zero.mp yy with hz | hy
  · simp [hz] at hb
  · have yn : y=-1 := by linear_combination hy
    rw [yn] at hb
    exact ⟨by linear_combination hb,yn⟩

private theorem seed_zero_zero (x y : L) (h : binarySeed (x,y)=(0,0)) :
    x=-1 ∧ y=0 := by
  have id := seed_identity x y
  rw [h] at id
  have hy : y=0 := by simpa using id
  have s := congrArg Prod.snd h
  change x+(1+x*y)^2=0 at s
  rw [hy] at s
  exact ⟨by linear_combination s,hy⟩

theorem binary_polynomial_coordinates [CharP L 2] (x y : L) :
    binaryMap (x,y)=(x+y+y*(x+y)^2,1+y+y^2*(x+y)^2) := by
  have two : (2:L)=0 := by exact_mod_cast CharP.cast_eq_zero L 2
  apply Prod.ext
  · dsimp [binaryMap,binarySeed]
    ring
  · dsimp [binaryMap,binarySeed]
    linear_combination (y*(x+y))*two

/-- Complete geometric iterate images of the explicit characteristic-two map,
    for all n and every point over every algebraically closed field of that characteristic. -/
theorem binary_all_iterates [IsAlgClosed L] [CharP L 2] (n : ℕ) (z : L × L) :
    (¬ ∃ u, (binaryMap^[n]) u=z) ↔
    (z=(1,0) ∧ 1≤n) ∨ (z=(1,1) ∧ 2≤n) ∨ (z=(0,0) ∧ 3≤n) := by
  classical
  let A : L × L := (1,0)
  let B : L × L := (1,1)
  let C₀ : L × L := (0,0)
  let D : L × L := (0,1)
  have two : (1:L)+1=0 := by
    rw [one_add_one_eq_two]
    exact_mod_cast CharP.cast_eq_zero L 2
  have negone : -(1:L)=1 := by linear_combination -two
  let day (p : L × L) : ℕ := if p=A then 1 else if p=B then 2 else if p=C₀ then 3 else 0
  let arrow (u v : L × L) : Prop := (u=A ∧ v=B) ∨ (u=B ∧ v=C₀)
  have values : day A=1 ∧ day B=2 ∧ day C₀=3 ∧ day D=0 := by
    simp [day,A,B,C₀,D]
  obtain ⟨da,db,dc,dd⟩ := values
  have ea : binaryMap A=B := by simp [A,B,binaryMap,binarySeed]
  have eb : binaryMap B=C₀ := by simp [B,C₀,binaryMap,binarySeed,two]
  have ec : binaryMap C₀=D := by simp [C₀,D,binaryMap,binarySeed]
  have ed : binaryMap D=D := by simp [D,binaryMap,binarySeed,two]
  have ub : ∀ q, binaryMap q=B → q=A := by
    rintro ⟨x,y⟩ h
    obtain ⟨hy,hs⟩ := seed_m1_one y (x+y) (by simpa [negone,B,binaryMap] using h)
    rw [hy,add_zero,negone] at hs
    exact Prod.ext hs hy
  have uc : ∀ q, binaryMap q=C₀ → q=B := by
    rintro ⟨x,y⟩ h
    obtain ⟨hy,hs⟩ := seed_zero_zero y (x+y) h
    rw [negone] at hy
    have hx : x=-1 := by linear_combination hs - hy
    exact Prod.ext (hx.trans negone) hy
  have holes (q : L × L) : day q=1 ↔ ¬ ∃ u, binaryMap u=q := by
    obtain ⟨x,y⟩ := q
    rw [map_coverage,not_not]
    rw [negone]
    by_cases h : (x,y)=A
    · change day (x,y)=1 ↔ (x,y)=A
      rw [h]
      simp [da]
    · simp [day,h,A] at *
      split_ifs <;> simp_all
  have classify (q : L × L) : q=A ∨ q=B ∨ q=C₀ ∨ day q=0 := by
    by_cases h : q=A
    · exact Or.inl h
    by_cases j : q=B
    · exact Or.inr (Or.inl j)
    by_cases k : q=C₀
    · exact Or.inr (Or.inr (Or.inl k))
    exact Or.inr (Or.inr (Or.inr (by simp [day,h,j,k])))
  have issued := exact_chain_days binaryMap day arrow holes
    (by
      rintro x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨ea,by omega,ub⟩
      · exact ⟨eb,by omega,uc⟩)
    (by
      intro y h
      rcases classify y with rfl | rfl | rfl | zero
      · omega
      · exact ⟨A,by omega,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨B,by omega,Or.inr ⟨rfl,rfl⟩⟩
      · omega)
    (by
      intro x h
      rcases classify x with rfl | rfl | rfl | zero
      · exact Or.inl (Or.inl ⟨rfl,ea⟩)
      · exact Or.inl (Or.inr ⟨rfl,eb⟩)
      · exact Or.inr ⟨D,ed.trans ec.symm,dd⟩
      · omega) n z
  rw [issued]
  change _ ↔ (z=A ∧ _) ∨ (z=B ∧ _) ∨ (z=C₀ ∧ _)
  by_cases h : z=A
  · subst z
    simp [da,A,B,C₀]
  by_cases j : z=B
  · subst z
    simp [db,A,B,C₀]
  by_cases k : z=C₀
  · subst z
    simp [dc,A,B,C₀]
  simp [day,h,j,k]

#print axioms binary_polynomial_coordinates
#print axioms binary_all_iterates
end Binary
end
end ExceptionalLines
