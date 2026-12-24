import EPDF.General

namespace EPDF.General
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {n m : ℕ}
variable (F : Family G n m) (i j : Fin m)

def defect : ℤ := ∑ g, ((diffCount (F.T i) (F.T j) g : ℤ)-1)^2

theorem defect_iff : defect F i j = 0 ↔ exactDifference (F.T i : Set G) (F.T j) := by
  constructor
  · intro h
    have e := (sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg
      ((diffCount (F.T i) (F.T j) g : ℤ)-1))).mp h
    intro g
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (e g (mem_univ _)))
    obtain ⟨p,hp⟩ := card_eq_one.mp (show diffCount (F.T i) (F.T j) g = 1 by exact_mod_cast he)
    have aux (q : G × G) : q.1 ∈ F.T i ∧ q.2 ∈ F.T j ∧ q.2-q.1=g ↔ q=p := by
      conv_rhs => rw [← mem_singleton,← hp,mem_filter,mem_product,and_assoc]
    exact ⟨p,(aux p).mpr rfl,fun q hq => (aux q).mp hq⟩
  · intro h
    simp [defect,exact_count h]

theorem defect_cross :
    defect F i j = ↑(∑ g ∈ univ.erase 0, diffCount (F.T i) (F.T i) g *
      diffCount (F.T j) (F.T j) g) := by
  have t := sum_erase_add univ
    (fun g => diffCount (F.T i) (F.T i) g * diffCount (F.T j) (F.T j) g) (mem_univ 0)
  rw [← cross_energy] at t
  have hz (a : Fin m) : diffCount (F.T a) (F.T a) 0 = n := by simp [count_sum,F.size]
  rw [hz,hz] at t
  simp only [defect,sub_sq,sum_add_distrib,sum_sub_distrib,mul_one,← mul_sum,← Nat.cast_pow,
    ← Nat.cast_sum,← t,mass_diff,F.size,sum_const,card_univ,F.group_size,nsmul_eq_mul]
  push_cast
  ring

theorem defect_formula (h : i ≠ j) :
    defect F i j = ↑(∑ g ∈ univ.erase 0,
      (diffCount (A F i) (A F i) g * diffCount (A F j) (A F j) g +
      2 * diffCount (A F i) (A F i) g * hit (F.T j) g +
      2 * diffCount (A F j) (A F j) g * hit (F.T i) g)) := by
  rw [defect_cross]
  rw [Int.ofNat_inj]
  apply Finset.sum_congr rfl
  intro g hg
  have ne := (mem_erase.mp hg).1
  rw [remove F i i ne,remove F j j ne]
  by_cases hi : g ∈ F.T i
  · have hj : g ∉ F.T j := fun hj => ne (F.dis i j h g hi hj)
    simp only [hit,hj,if_false]; ring
  · simp only [hit,hi,if_false]; ring

omit [DecidableEq G] in
theorem parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, (∑ g, f g * χ g) * (∑ g, f g * χ (-g)) =
      (Fintype.card G : ℂ) * ∑ g, f g ^ 2 := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [show ∀ χ : AddChar G ℂ, ∀ y, f x * χ x * (f y * χ (-y)) =
      f x * f y * χ (x-y) from fun χ y => by rw [sub_eq_add_neg,χ.map_add_eq_mul];ring]
  simp [← mul_sum, AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite]
  ring

theorem defect_spectrum :
    (Fintype.card G : ℂ) * defect F i j =
      ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, (X F i χ)^2*(X F j χ)^2 := by
  let f := fun g => (diffCount (F.T i) (F.T j) g : ℂ) - 1
  have tr (χ : AddChar G ℂ) : ∑ g, f g * χ g =
      X F i χ * X F j χ - ∑ g, χ g := by simp [f,sub_mul,sum_sub_distrib,transform]
  have tr' (χ : AddChar G ℂ) : ∑ g, f g * χ (-g) =
      X F i χ * X F j χ - ∑ g, χ g := by
    have e (k : Fin m) : X F k (-χ) = X F k χ := by
      simpa [X,AddChar.neg_apply] using negX F k χ
    have u := tr (-χ)
    rw [AddChar.sum_eq_ite] at u ⊢
    simpa [e,AddChar.neg_apply] using u
  have e : (defect F i j : ℂ) = ∑ g, f g ^ 2 := by simp [defect,f]
  rw [e,← parseval,← sum_erase_add _ _ (mem_univ 0)]
  have z : ∑ g, f g * (0 : AddChar G ℂ) g = 0 := by
    rw [tr]; simp [X,F.size,F.group_size]
  rw [z,zero_mul,add_zero]
  exact sum_congr rfl fun χ h => by
    rw [tr,tr',AddChar.sum_eq_ite,if_neg (mem_erase.mp h).1]; ring
end EPDF.General
