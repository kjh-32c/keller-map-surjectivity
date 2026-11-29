import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Inverse polynomials and the explicit three-dimensional Gallagher seed
    with primitive (t² - tⁿ)/(n-2). The natural parameter m equals n-2. -/
namespace SimpleFibres
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def pencil (m : ℕ) (a b : K) : K[X] :=
  X^(m+2) + (C (-1)*X^2 + C a*X + C b)

def residue (m : ℕ) (a b : K) : K[X] :=
  C (m:K)*X^2 + C (-((m:K)+1)*a)*X + C (-((m:K)+2)*b)

theorem euler_identity (m : ℕ) (a b : K) :
    X*(pencil m a b).derivative - C ((m:K)+2)*pencil m a b = residue m a b := by
  apply Polynomial.funext
  intro t
  simp only [pencil,residue,derivative_add,derivative_mul,derivative_C,
    derivative_X,derivative_X_pow,eval_sub,eval_add,eval_mul,eval_C,eval_X,
    eval_pow,eval_zero,eval_one,Nat.cast_add,Nat.cast_ofNat]
  simp only [show m+2-1=m+1 by omega]
  rw [show t^(m+2)=t^(m+1)*t by rw [pow_succ]]
  ring

omit [CharZero K] in
theorem degree_pencil {m : ℕ} (hm : 0<m) (a b : K) :
    (pencil m a b).degree = ↑(m+2) := by
  unfold pencil
  rw [degree_add_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact lt_of_le_of_lt (degree_quadratic_le (a := (-1:K)) (b := a) (c := b))
    (WithBot.coe_lt_coe.mpr (show (2:ℕ) < m+2 by omega))

theorem simple_root_exists {m : ℕ} (hm : 3≤m) (a b : K) [IsAlgClosed K] :
    ∃ t : K, (pencil m a b).eval t=0 ∧ (pencil m a b).derivative.eval t≠0 := by
  classical
  let P := pencil m a b
  let Q := residue m a b
  have pd : P.degree=↑(m+2) := degree_pencil (by omega) a b
  have pn : P≠0 := fun z => by
    rw [z,degree_zero] at pd
    exact WithBot.bot_ne_coe pd
  have mn : (m:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have qd : Q.degree=2 := degree_quadratic mn
  have qn : Q≠0 := fun z => by simp [z] at qd
  by_contra none
  have subset : ∀ t, P.IsRoot t → P.derivative.IsRoot t := by
    intro t ht
    by_contra h
    exact none ⟨t,ht,h⟩
  obtain ⟨w,hw⟩ := (Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul pn).mp subset
  have he : X*P.derivative-C ((m:K)+2)*P=Q := euler_identity m a b
  have dv : P ∣ Q^2 := by
    refine ⟨X^2*w-2*X*P.derivative*C ((m:K)+2)+C ((m:K)+2)^2*P,?_⟩
    rw [←he]
    linear_combination X^2*hw
  have small := Polynomial.degree_le_of_dvd dv (pow_ne_zero 2 qn)
  rw [pd,degree_pow,qd] at small
  exact (not_le_of_gt (show (4:WithBot ℕ)<↑(m+2) from
      WithBot.coe_lt_coe.mpr (show (4:ℕ) < m+2 by omega)))
    (by simpa using small)

local instance : DecidableEq K := Classical.decEq K

def seedMap (m : ℕ) (p : K × K × K) : K × K × K :=
  let (x,y,z) := p
  let n : K := (m:K)+2
  let u := 1+x*y
  let g := 1-n/(n-1)*(x*y)+x^2*z
  if x=0 then
    (0,y/(n-1),(2*n^2-n+1)/(2*(n-1))*y^2-(n-1)*z)
  else
    (x*g, (1+u*(2-n*(g*u)^m)/(m:K))/x,
      (u+u^2*(1-(n-1)*(g*u)^m)/(m:K))/x^2)

theorem seed_surjective {m : ℕ} (hm : 3≤m) [IsAlgClosed K] :
    Function.Surjective (seedMap m : K × K × K → K × K × K) := by
  classical
  rintro ⟨c,d,e⟩
  let n : K := (m:K)+2
  have mn : (m:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have n1 : n-1≠0 := by
    have h : ((m+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert h using 1
    dsimp [n]
    push_cast
    ring
  by_cases hc : c=0
  · subst c
    let y := (n-1)*d
    let z := ((2*n^2-n+1)/(2*(n-1))*y^2-e)/(n-1)
    refine ⟨(0,y,z),?_⟩
    simp only [seedMap, if_true]
    change (0,y/(n-1),(2*n^2-n+1)/(2*(n-1))*y^2-(n-1)*z)=(0,d,e)
    congr 2
    · dsimp [y]; field_simp
    · dsimp [z]; field_simp; ring
  · obtain ⟨t,ht,hs⟩ := simple_root_exists hm ((m:K)*c*d) (-((m:K)*c^2*e))
    have poly : t^m*t^2-t^2+(m:K)*c*d*t-(m:K)*c^2*e=0 := by
      simpa [pencil,pow_add,sub_eq_add_neg,add_assoc] using ht
    have der : n*t^m*t-2*t+(m:K)*c*d ≠ 0 := by
      unfold pencil at hs
      simp only [derivative_add,derivative_mul,derivative_X_pow,derivative_X,derivative_C,
        eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero,eval_one] at hs
      convert hs using 1
      dsimp [n]
      simp [pow_succ]
      ring
    let g := (n*t^m*t-2*t+(m:K)*c*d)/(m:K)
    have hg : g≠0 := div_ne_zero der mn
    let x := c/g
    let u := t/g
    have hx : x≠0 := div_ne_zero hc hg
    let y := (u-1)/x
    let z := (g-1+n/(n-1)*(u-1))/x^2
    have xy : x*y=u-1 := by dsimp only [y]; field_simp
    have eg : 1-n/(n-1)*(x*y)+x^2*z=g := by rw [xy]; dsimp only [z]; field_simp; ring
    have eu : 1+x*y=u := by rw [xy]; ring
    have gu : g*u=t := by dsimp only [u]; field_simp
    have gx : x*g=c := by dsimp only [x]; field_simp
    have mg : (m:K)*g=n*t^m*t-2*t+(m:K)*c*d := by dsimp only [g]; field_simp
    refine ⟨(x,y,z),?_⟩
    change (if x=0 then _ else _) = _
    rw [if_neg hx]
    change (x*(1-n/(n-1)*(x*y)+x^2*z),_,_)=(c,d,e)
    rw [eg]
    change (x*g,(1+(1+x*y)*(2-n*(g*(1+x*y))^m)/(m:K))/x,
      ((1+x*y)+(1+x*y)^2*(1-(n-1)*(g*(1+x*y))^m)/(m:K))/x^2)=(c,d,e)
    rw [eu,gu,gx]
    congr 2
    · dsimp only [x,u]; field_simp; linear_combination mg
    · dsimp only [x,u]; field_simp
      dsimp only [n] at mg ⊢
      linear_combination t*mg+poly

end
end SimpleFibres

#print axioms SimpleFibres.simple_root_exists
#print axioms SimpleFibres.seed_surjective
