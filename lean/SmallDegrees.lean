import CanonicalCore

/-! Exact rational division certificates in degrees 5–8. -/
namespace CanonicalFibres
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem canonical_5 (a b : K) :
    ∃ t : K, (canonical 3 a b).eval t=0 ∧ (canonical 3 a b).derivative.eval t≠0 := by
  let p := canonical 3 a b
  let q : K[X] := C (-5)*X^3 +
    C (15/4)*X^2 +
    C (-77/16)*X +
    C (-9/64)
  let r : K[X] := C ((19200*a + 20521)/6400)*X^4 +
    C (-(5600*a - 16000*b + 16691)/3200)*X^3 +
    C (-(3760*a + 24000*b - 19261)/6400)*X^2 +
    C (11*(103*a + 140*b)/320)*X +
    C ((64*a^2 + 9*b)/64)
  have pd : p.degree=5 := by dsimp only [p,canonical]; apply degree_block <;> norm_num
  apply certificate_simple (p := p) (q := q) (r := r)
  · intro z; rw [z,degree_zero] at pd; contradiction
  · apply Polynomial.funext; intro w
    simp only [p,q,r,canonical,block,low,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,derivative_X,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero]
    norm_num
    ring
  · rw [pd]
    have bound : r.degree≤4 := by dsimp only [r]; compute_degree!
    exact bound.trans_lt (by decide)
  · intro zero
    have c4 : ((19200*a + 20521)/6400:K)=0 := by
      calc _ = r.coeff 4 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c3 : (-(5600*a - 16000*b + 16691)/3200:K)=0 := by
      calc _ = r.coeff 3 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c2 : (-(3760*a + 24000*b - 19261)/6400:K)=0 := by
      calc _ = r.coeff 2 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have impossible : (1:K)=0 := by
      linear_combination (60800/108317:K)*c4+(72000/108317:K)*c3+(96000/108317:K)*c2
    exact one_ne_zero impossible

theorem canonical_6 (a b : K) :
    ∃ t : K, (canonical 4 a b).eval t=0 ∧ (canonical 4 a b).derivative.eval t≠0 := by
  let p := canonical 4 a b
  let q : K[X] := C (-6)*X^4 +
    C (24/5)*X^3 +
    C (-6/25)*X^2 +
    C (-36/125)*X +
    C (-2766/625)
  let r : K[X] := C (4*(3125*a - 46)/3125)*X^5 +
    C (-(1750*a - 3750*b - 4867)/625)*X^4 +
    C (2*(375*a - 7500*b - 21799)/3125)*X^3 +
    C (-2*(8300*a - 375*b - 11286)/3125)*X^2 +
    C (12*(418*a + 15*b)/625)*X +
    C ((625*a^2 + 2766*b)/625)
  have pd : p.degree=6 := by dsimp only [p,canonical]; apply degree_block <;> norm_num
  apply certificate_simple (p := p) (q := q) (r := r)
  · intro z; rw [z,degree_zero] at pd; contradiction
  · apply Polynomial.funext; intro w
    simp only [p,q,r,canonical,block,low,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,derivative_X,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero]
    norm_num
    ring
  · rw [pd]
    have bound : r.degree≤5 := by dsimp only [r]; compute_degree!
    exact bound.trans_lt (by decide)
  · intro zero
    have c5 : (4*(3125*a - 46)/3125:K)=0 := by
      calc _ = r.coeff 5 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c4 : (-(1750*a - 3750*b - 4867)/625:K)=0 := by
      calc _ = r.coeff 4 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c3 : (2*(375*a - 7500*b - 21799)/3125:K)=0 := by
      calc _ = r.coeff 3 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have impossible : (1:K)=0 := by
      linear_combination (-3125/48444:K)*c5+(-1250/12111:K)*c4+(-3125/24222:K)*c3
    exact one_ne_zero impossible

theorem canonical_7 (a b : K) :
    ∃ t : K, (canonical 5 a b).eval t=0 ∧ (canonical 5 a b).derivative.eval t≠0 := by
  let p := canonical 5 a b
  let q : K[X] := C (-7)*X^5 +
    C (35/6)*X^4 +
    C (-7/36)*X^3 +
    C (-49/216)*X^2 +
    C (8297/1296)*X +
    C (-84913/7776)
  let r : K[X] := C ((1632960*a - 22073)/326592)*X^6 +
    C (-(2484*a - 4536*b + 23)/648)*X^5 +
    C ((37044*a - 1111320*b + 2756911)/190512)*X^4 +
    C ((259308*a + 222264*b - 30813623)/1143072)*X^3 +
    C (-(9233196*a - 172872*b - 10355371)/762048)*X^2 +
    C ((796567*a - 348474*b)/54432)*X +
    C ((7776*a^2 + 84913*b)/7776)
  have pd : p.degree=7 := by dsimp only [p,canonical]; apply degree_block <;> norm_num
  apply certificate_simple (p := p) (q := q) (r := r)
  · intro z; rw [z,degree_zero] at pd; contradiction
  · apply Polynomial.funext; intro w
    simp only [p,q,r,canonical,block,low,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,derivative_X,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero]
    norm_num
    ring
  · rw [pd]
    have bound : r.degree≤6 := by dsimp only [r]; compute_degree!
    exact bound.trans_lt (by decide)
  · intro zero
    have c6 : ((1632960*a - 22073)/326592:K)=0 := by
      calc _ = r.coeff 6 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c5 : (-(2484*a - 4536*b + 23)/648:K)=0 := by
      calc _ = r.coeff 5 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c4 : ((37044*a - 1111320*b + 2756911)/190512:K)=0 := by
      calc _ = r.coeff 4 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have impossible : (1:K)=0 := by
      linear_combination (2286144/54871009:K)*c6+(3175200/54871009:K)*c5+(3810240/54871009:K)*c4
    exact one_ne_zero impossible

theorem canonical_8 (a b : K) :
    ∃ t : K, (canonical 6 a b).eval t=0 ∧ (canonical 6 a b).derivative.eval t≠0 := by
  let p := canonical 6 a b
  let q : K[X] := C (-8)*X^6 +
    C (48/7)*X^5 +
    C (-8/49)*X^4 +
    C (-64/343)*X^3 +
    C (-512/2401)*X^2 +
    C (255212/16807)*X +
    C (-2299312/117649)
  let r : K[X] := C ((9882516*a - 114539)/1647086)*X^7 +
    C (-(11662*a - 19208*b + 61)/2401)*X^6 +
    C (8*(343*a - 14406*b - 61)/16807)*X^5 +
    C ((351232*a + 307328*b + 43695761)/1882384)*X^4 +
    C ((1404928*a + 1229312*b - 290998951)/6588344)*X^3 +
    C (-(276322760*a - 2809856*b - 290937935)/13176688)*X^2 +
    C ((5489395*a - 3572968*b)/235298)*X +
    C ((117649*a^2 + 2299312*b)/117649)
  have pd : p.degree=8 := by dsimp only [p,canonical]; apply degree_block <;> norm_num
  apply certificate_simple (p := p) (q := q) (r := r)
  · intro z; rw [z,degree_zero] at pd; contradiction
  · apply Polynomial.funext; intro w
    simp only [p,q,r,canonical,block,low,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,derivative_X,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero]
    norm_num
    ring
  · rw [pd]
    have bound : r.degree≤7 := by dsimp only [r]; compute_degree!
    exact bound.trans_lt (by decide)
  · intro zero
    have c7 : ((9882516*a - 114539)/1647086:K)=0 := by
      calc _ = r.coeff 7 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c6 : (-(11662*a - 19208*b + 61)/2401:K)=0 := by
      calc _ = r.coeff 6 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have c5 : (8*(343*a - 14406*b - 61)/16807:K)=0 := by
      calc _ = r.coeff 5 := by
             dsimp only [r]
             simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
             norm_num
           _ = 0 := by rw [zero]; simp
    have impossible : (1:K)=0 := by
      linear_combination (-1647086/240077:K)*c7+(-2117682/240077:K)*c6+(-2470629/240077:K)*c5
    exact one_ne_zero impossible

theorem canonical_simple_root {m : ℕ} (hm : 3≤m) (a b : K) :
    ∃ t : K, (canonical m a b).eval t=0 ∧ (canonical m a b).derivative.eval t≠0 := by
  by_cases large : 7≤m
  · exact canonical_large large a b
  · have small : m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases small with rfl|rfl|rfl|rfl
    · exact canonical_5 a b
    · exact canonical_6 a b
    · exact canonical_7 a b
    · exact canonical_8 a b

end
end CanonicalFibres

#print axioms CanonicalFibres.canonical_simple_root
