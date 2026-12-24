import EPDF.Distribution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.NumberField.Basic

namespace EPDF
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

noncomputable def X (χ : AddChar G ℂ) := ∑ i, ∑ x ∈ F.factors i, χ x

omit [DecidableEq G] in
theorem integral_char (χ : AddChar G ℂ) (x : G) : IsIntegral ℤ (χ x) := by
  apply IsIntegral.of_pow (Fintype.card_pos (α := G))
  rw [← χ.map_nsmul_eq_pow,card_nsmul_eq_zero,χ.map_zero_eq_one]
  exact isIntegral_one

omit [DecidableEq G] in
theorem integral_X (χ : AddChar G ℂ) : IsIntegral ℤ (X F χ) :=
  IsIntegral.sum _ fun _ _ => IsIntegral.sum _ fun x _ => integral_char χ x

/-- Rational algebraic integers are integers, also for character sums. -/
theorem int_lift {z : ℂ} {a b : ℤ} (hz : IsIntegral ℤ z) (hb : b ≠ 0)
    (h : (b:ℂ)*z = a) : ∃ k : ℤ, (k:ℂ) = z := by
  have e : algebraMap ℚ ℂ ((a:ℚ)/b) = z := by
    simp only [map_div₀,map_intCast]
    exact (div_eq_iff (by exact_mod_cast hb : (b:ℂ) ≠ 0)).mpr (by rw [mul_comm,h])
  rw [← e] at hz ⊢
  have hq : IsIntegral ℤ ((a:ℚ)/b) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hz
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨k,by rw [← hk]; simp⟩

theorem fourier_pair (i j : Fin m) (χ : AddChar G ℂ) :
    ∑ g, (diffCount (F.factors i) (F.factors j) g : ℂ)*χ g =
      (∑ x ∈ F.factors i, χ x)*(∑ y ∈ F.factors j, χ y) := by
  rw [weighted, sum_mul]
  have h : ∑ x ∈ F.factors i, χ (-x) = ∑ x ∈ F.factors i, χ x :=
    sum_bij' (fun x _ => -x) (fun x _ => -x) (fun x hx => F.symm i x hx)
      (fun x hx => F.symm i x hx) (fun x _ => neg_neg x) (fun x _ => neg_neg x) (fun _ _ => rfl)
  simp_rw [sub_eq_add_neg, χ.map_add_eq_mul, ← sum_mul, ← mul_sum, h]
  rw [mul_comm, sum_mul]

theorem quadratic {α b : ℕ}
    (hd : ∀ g : G, g ≠ 0 → internalCount F g = if g ∈ support F then α else b)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    X F χ ^ 2 = ((α:ℂ)+2-b)*X F χ + (b:ℂ)*n := by
  have zero : ∑ g, χ g = 0 := by rw [AddChar.sum_eq_ite,if_neg hχ]
  have hx : X F χ ^ 2 = ∑ g, (total F g : ℂ) * χ g := by
    unfold X
    rw [sq,sum_mul]
    simp only [total,Nat.cast_sum,sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun g i => (D F i g : ℂ)*χ g)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,mul_sum,sum_eq_single i]
    · exact (fourier_pair F i i χ).symm
    · intro j _ hji
      rw [← fourier_pair]
      simp [exact_count (F.pair_exact i j hji.symm),zero]
    · simp
  have dist (g : G) : (total F g : ℂ) = b + ((α:ℂ)+2-b)*∑ i, (hit (F.factors i) g : ℂ)
      + (if g = 0 then (b:ℂ)*n else 0) := by
    have h := distribution F hd g
    rw [balance F hd] at h
    simpa using congrArg (Int.cast : ℤ → ℂ) h
  rw [hx]
  simp only [dist,add_mul,sum_add_distrib,← mul_sum,zero,mul_zero,zero_add,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,χ.map_zero_eq_one,mul_one,mul_assoc]
  simp only [sum_mul]
  rw [sum_comm]
  simp [sum_hit,X]

noncomputable def dual (G : Type*) [AddCommGroup G] [Fintype G] :=
  (univ : Finset (AddChar G ℂ)).erase 0

omit [DecidableEq G] in
include F in
theorem dual_size : (dual G).card = n*n-1 := by
  simp [dual,card_erase_of_mem,AddChar.card_eq,F.group_size]

theorem invert (g : G) :
    ∑ χ ∈ dual G, X F χ * χ (-g) =
      (n:ℂ)*n * ∑ i, (hit (F.factors i) g : ℂ) - (m:ℂ)*n := by
  have h (i : Fin m) : ∑ x ∈ F.factors i, ∑ χ : AddChar G ℂ, χ (x + -g) =
      (n:ℂ)*n*(hit (F.factors i) g : ℂ) := by
    simp [AddChar.sum_apply_eq_ite,F.group_size,← sub_eq_add_neg,sub_eq_zero,hit]
  apply eq_sub_iff_add_eq.mpr
  have t : X F 0 * (0 : AddChar G ℂ) (-g) = (m:ℂ)*n := by simp [X,F.size]
  rw [← t,dual,sum_erase_add _ _ (mem_univ _)]
  simp only [X,sum_mul,← AddChar.map_add_eq_mul]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => by rw [sum_comm,h]

end EPDF
