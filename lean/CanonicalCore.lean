import SimpleFibres

/-! Gallagher's displayed seed, with two adjacent leading terms and a cubic tail. -/
namespace CanonicalFibres
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def low (g h a b : K) : K[X] := C g*X^3+C h*X^2+C a*X+C b
def block (m : ℕ) (u v g h a b : K) : K[X] :=
  (C u*X^(m+2)+C v*X^(m+1))+low g h a b
def linearFactor (u v : K) : K[X] := C u*X+C v
def highDerivative (m : ℕ) (u v : K) : K[X] :=
  C (((m:K)+2)*u)*X+C (((m:K)+1)*v)
def quartic (m : ℕ) (u v g h a b : K) : K[X] :=
  C ((1-(m:K))*u*g)*X^4 +
  C (-(m:K)*u*h+(2-(m:K))*v*g)*X^3 +
  C ((-1-(m:K))*u*a+(1-(m:K))*v*h)*X^2 +
  C ((-2-(m:K))*u*b-(m:K)*v*a)*X +
  C ((-1-(m:K))*v*b)

theorem quartic_identity (m : ℕ) (u v g h a b : K) :
    (X*linearFactor u v)*(block m u v g h a b).derivative -
    highDerivative m u v*block m u v g h a b = quartic m u v g h a b := by
  apply Polynomial.funext
  intro t
  simp only [block,low,linearFactor,highDerivative,quartic,derivative_add,
    derivative_mul,derivative_X_pow,derivative_X,derivative_C,eval_add,eval_mul,
    eval_sub,eval_C,eval_X,eval_pow,eval_zero,eval_one,Nat.cast_add,Nat.cast_ofNat]
  simp only [show m+2-1=m+1 by omega,show m+1-1=m by omega,
    show t^(m+2)=t^m*t^2 by rw [pow_add],pow_succ t m]
  ring

omit [CharZero K] in
theorem degree_block {m : ℕ} (hm : 2≤m) {u : K} (hu : u≠0) (v g h a b : K) :
    (block m u v g h a b).degree=↑(m+2) := by
  have first := degree_C_mul_X_pow (m+2) hu
  have second : (C v*X^(m+1)).degree < (C u*X^(m+2)).degree := by
    rw [first]
    exact (degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (show m+1<m+2 by omega))
  have lead := (degree_add_eq_left_of_degree_lt second).trans first
  unfold block
  rw [degree_add_eq_left_of_degree_lt,lead]
  rw [lead]
  exact degree_cubic_le.trans_lt (WithBot.coe_lt_coe.mpr (show (3:ℕ)<m+2 by omega))

theorem square_dvd_of_no_simple [IsAlgClosed K] {p : K[X]} (hp : p≠0)
    (none : ¬∃ t : K, p.eval t=0 ∧ p.derivative.eval t≠0) :
    p ∣ p.derivative*p.derivative :=
  (Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul hp).mp (by
    intro t h
    by_contra hd
    exact none ⟨t,h,hd⟩)

theorem block_simple_root {m : ℕ} (hm : 7≤m) {u g : K} (hu : u≠0) (hg : g≠0)
    (v h a b : K) [IsAlgClosed K] :
    ∃ t : K, (block m u v g h a b).eval t=0 ∧
      (block m u v g h a b).derivative.eval t≠0 := by
  let P := block m u v g h a b
  let Q := quartic m u v g h a b
  let A := (X:K[X])*linearFactor u v
  let B := highDerivative m u v
  have pd : P.degree=↑(m+2) := degree_block (by omega) hu v g h a b
  have pn : P≠0 := fun z => by rw [z,degree_zero] at pd; exact WithBot.bot_ne_coe pd
  have qsmall : Q.degree≤4 := by dsimp only [Q,quartic]; compute_degree!
  have qn : Q≠0 := by
    intro z
    have hc := congrArg (fun p : K[X] => p.coeff 4) z
    simp only [Q,quartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hc
    norm_num at hc
    have hm1 : (1:K)≠(m:K) := by exact_mod_cast (show (1:ℕ)≠m by omega)
    rcases hc with (hm'|hu')|hg'
    · exact (sub_ne_zero.mpr hm1) hm'
    · exact hu hu'
    · exact hg hg'
  by_contra none
  obtain ⟨w,hw⟩ := square_dvd_of_no_simple pn none
  have he : A*P.derivative-B*P=Q := quartic_identity m u v g h a b
  have dv : P ∣ Q^2 := by
    refine ⟨A^2*w-2*A*P.derivative*B+B^2*P,?_⟩
    rw [←he]
    linear_combination A^2*hw
  have small := Polynomial.degree_le_of_dvd dv (pow_ne_zero 2 qn)
  rw [pd,pow_two,degree_mul] at small
  have bound : Q.degree+Q.degree≤(8:WithBot ℕ) := add_le_add qsmall qsmall
  exact (not_le_of_gt (show (8:WithBot ℕ)<↑(m+2) from
    WithBot.coe_lt_coe.mpr (show (8:ℕ)<m+2 by omega))) (small.trans bound)

def canonical (m : ℕ) (a b : K) : K[X] :=
  let n : K := (m:K)+2
  block m (-1/n) (1/(n-1)) (-((n-2)*(n+1))/(n*(n-1)))
    (1-3/(n*(n-1))) a b

theorem canonical_large {m : ℕ} (hm : 7≤m) (a b : K) [IsAlgClosed K] :
    ∃ t : K, (canonical m a b).eval t=0 ∧ (canonical m a b).derivative.eval t≠0 := by
  let n : K := (m:K)+2
  have hn : n≠0 := by
    have e : n=((m+2:ℕ):K) := by simp [n]
    rw [e]; exact Nat.cast_ne_zero.mpr (by omega)
  have h1 : n-1≠0 := by
    have e : n-1=((m+1:ℕ):K) := by dsimp only [n]; push_cast; ring
    rw [e]; exact Nat.cast_ne_zero.mpr (by omega)
  have h2 : n-2≠0 := by
    have e : n-2=(m:K) := by dsimp only [n]; ring
    rw [e]; exact Nat.cast_ne_zero.mpr (by omega)
  have h3 : n+1≠0 := by
    have e : n+1=((m+3:ℕ):K) := by dsimp only [n]; push_cast; ring
    rw [e]; exact Nat.cast_ne_zero.mpr (by omega)
  exact block_simple_root hm (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hn)
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 h3)) (mul_ne_zero hn h1)) _ _ _ _

theorem certificate_simple {p q r : K[X]} [IsAlgClosed K] (hp : p≠0)
    (id : p.derivative*p.derivative=p*q+r) (hr : r.degree<p.degree) (nz : r≠0) :
    ∃ t : K, p.eval t=0 ∧ p.derivative.eval t≠0 := by
  by_contra h
  have dv := square_dvd_of_no_simple hp h
  rw [id] at dv
  exact nz (Polynomial.eq_zero_of_dvd_of_degree_lt
    ((dvd_add_right (dvd_mul_right _ _)).mp dv) hr)

end
end CanonicalFibres
