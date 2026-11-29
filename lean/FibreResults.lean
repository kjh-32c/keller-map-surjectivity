import SmallDegrees

namespace CanonicalFibres
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
local instance : DecidableEq K := Classical.decEq K

/-- Evaluate the normalized Gallagher formula in target order (C,B,A).
    k is the second derivative at 1; lambda the second derivative at 0;
    eta is the quadratic coefficient on the x=0 branch. -/
def liftMap (f : K[X]) (k lambda eta : K) (input : K × K × K) : K × K × K :=
  let (x,y,z) := input
  let u := 1+x*y
  let stage := -(1+k)/(2+k)
  let g := 1+stage*(x*y)+x^2*z
  let w := g*u
  if x=0 then (0,-y/(k+2),eta*y^2+(k+2)*z)
  else if g=0 then (0,(1+lambda*u)/x,(u+lambda*u^2/2)/x^2)
  else (x*g,(g+f.derivative.eval w)/(x*g),
    (g*w+w*f.derivative.eval w-f.eval w)/(x*g)^2)

omit [CharZero K] in
theorem lift_surjective (f : K[X]) (k lambda eta : K) (hk : k+2≠0)
    (roots : ∀ a b : K, ∃ t : K, (f+C a*X+C b).eval t=0 ∧
      (f+C a*X+C b).derivative.eval t≠0) :
    Function.Surjective (liftMap f k lambda eta) := by
  rintro ⟨c,d,e⟩
  by_cases hc : c=0
  · subst c
    let y := -(k+2)*d
    let z := (e-eta*y^2)/(k+2)
    refine ⟨(0,y,z),?_⟩
    simp only [liftMap,if_true]
    congr 2
    · dsimp only [y]; field_simp
    · dsimp only [z]; field_simp; ring
  · obtain ⟨t,ht,hd⟩ := roots (-(c*d)) (c^2*e)
    simp only [eval_add,eval_C,eval_mul,eval_X] at ht
    simp only [derivative_add,derivative_C,derivative_mul,derivative_X,
      zero_mul,zero_add,mul_one,add_zero,eval_add,eval_C] at hd
    let g := c*d-f.derivative.eval t
    have hg : g≠0 := by intro h; apply hd; dsimp only [g] at h; linear_combination -h
    let x := c/g
    have hx : x≠0 := div_ne_zero hc hg
    let u := t/g
    let A := -(1+k)/(2+k)
    let y := (u-1)/x
    let z := (g-1-A*(u-1))/x^2
    have xy : x*y=u-1 := by dsimp only [y]; field_simp
    have eg : 1+A*(x*y)+x^2*z=g := by rw [xy]; dsimp only [z]; field_simp; ring
    have eu : 1+x*y=u := by rw [xy]; ring
    have gu : g*u=t := by dsimp only [u]; field_simp
    have gx : x*g=c := by dsimp only [x]; field_simp
    refine ⟨(x,y,z),?_⟩
    change (if x=0 then _ else if 1+A*(x*y)+x^2*z=0 then _ else _) = _
    rw [if_neg hx,eg,if_neg hg]
    rw [eu,gu,gx]
    congr 2
    · dsimp only [g]; field_simp; ring
    · dsimp only [g]; field_simp; linear_combination -ht

def canonicalMap (m : ℕ) : K × K × K → K × K × K :=
  let n : K := (m:K)+2
  let f := canonical m (0:K) 0
  let k := -2-3*((n-2)*(n+1))/(n*(n-1))
  let A := -(1+k)/(2+k)
  let tau := f.derivative.derivative.derivative.eval 1
  let eta := k*A+(k+tau)*(1+A)^2/2-2*A*k*(1+A)-3*A^2
  liftMap f k (f.derivative.derivative.eval 0) eta

theorem canonical_surjective {m : ℕ} (hm : 3≤m) [IsAlgClosed K] :
    Function.Surjective (canonicalMap m : K × K × K → K × K × K) := by
  let n : K := (m:K)+2
  have h0 (i : ℕ) : ((m+i:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : n≠0 := by simpa [n] using h0 2
  have eq1 : n-1=((m+1:ℕ):K) := by dsimp only [n]; push_cast; ring
  have eq2 : n-2=((m+0:ℕ):K) := by dsimp only [n]; push_cast; ring
  have eq3 : n+1=((m+3:ℕ):K) := by dsimp only [n]; push_cast; ring
  apply lift_surjective
  · change -2-3*((n-2)*(n+1))/(n*(n-1))+2≠0
    rw [show -2-3*((n-2)*(n+1))/(n*(n-1))+2 =
      -(3*((n-2)*(n+1))/(n*(n-1))) by ring,eq1,eq2,eq3]
    exact neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (by norm_num) (mul_ne_zero (h0 0) (h0 3))) (mul_ne_zero hn (h0 1)))
  · intro a b
    have he : canonical m (0:K) 0+C a*X+C b=canonical m a b := by
      simp only [canonical,block,low,C_0,zero_mul,add_zero]; ring
    rw [he]
    exact canonical_simple_root hm a b

end
end CanonicalFibres

#print axioms CanonicalFibres.canonical_simple_root
#print axioms CanonicalFibres.canonical_surjective
