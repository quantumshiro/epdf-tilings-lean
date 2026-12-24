import EPDF.Factorization
import EPDF.Targets

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

omit [Fintype G] in
theorem count_sum (A B : Finset G) (g : G) :
    diffCount A B g = ∑ x ∈ A, if g+x ∈ B then 1 else 0 := by
  unfold diffCount
  rw [card_filter, sum_product]
  simp [sub_eq_iff_eq_add]

omit [Fintype G] in
theorem count_pos {A B : Finset G} {g : G} :
    0 < diffCount A B g ↔ ∃ x ∈ A, ∃ y ∈ B, y-x=g := by
  simp [diffCount, card_pos, Finset.Nonempty]
  grind

omit [Fintype G] in
theorem exact_count {A B : Finset G} (h : exactDifference (A : Set G) B) (g : G) :
    diffCount A B g = 1 := by
  obtain ⟨p,hp,hu⟩ := h g
  apply card_eq_one.mpr
  refine ⟨p, ?_⟩
  ext q
  rw [mem_singleton,mem_filter,mem_product]
  exact ⟨fun hq => hu q ⟨hq.1.1,hq.1.2,hq.2⟩, by rintro rfl; exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩

def hit (A : Finset G) (g : G) : ℕ := if g ∈ A then 1 else 0

theorem remove_origins (i j : Fin m) {g : G} (hg : g ≠ 0) :
    diffCount (F.factors i) (F.factors j) g =
      diffCount (blocks F i) (blocks F j) g + hit (F.factors i) g + hit (F.factors j) g := by
  rw [count_sum, count_sum, ← sum_erase_add _ _ (F.zero_mem i)]
  simp only [add_zero]
  unfold hit blocks
  congr 1
  have hi : -g ∈ (F.factors i).erase 0 ↔ g ∈ F.factors i := by
    rw [mem_erase]
    exact ⟨fun h => by simpa using F.symm i _ h.2,
      fun h => ⟨neg_ne_zero.mpr hg,F.symm i _ h⟩⟩
  simp only [← hi]
  rw [← sum_ite_eq' ((F.factors i).erase 0) (-g) (fun _ => (1 : ℕ)), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = -g
  · simp [h, F.zero_mem]
  · have hx : g + x ≠ 0 := by simpa [add_comm, eq_neg_iff_add_eq_zero] using h
    simp [h,hx]

theorem hits {g : G} (hg : g ≠ 0) :
    ∑ i, hit (F.factors i) g = hit (support F) g := by
  by_cases h : g ∈ support F
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    have hi' := (mem_erase.mp hi).2
    rw [sum_eq_single i]
    · simp [hit,h,hi']
    · intro j _ hji
      have hj : g ∉ F.factors j := fun hj =>
        hg (exact_inter_only_zero (F.zero_mem j) (F.zero_mem i) (F.pair_exact j i hji) hj hi')
      simp [hit,hj]
    · simp
  · have hh : ∀ i, g ∉ F.factors i := fun i hi =>
      h (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hg,hi⟩⟩)
    simp [hit,h,hh]

theorem off_diag (f : Fin m → ℕ) (i : Fin m) :
    ∑ j, (if i = j then 0 else f j) = (∑ j, f j) - f i := by
  apply Nat.eq_sub_of_add_eq
  rw [← sum_erase_add _ f (mem_univ i), ← sum_erase_add _ (fun j => if i = j then 0 else f j) (mem_univ i)]
  simp only [↓reduceIte,add_zero]
  congr 1
  exact sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1.symm

theorem puncturing : PuncturingTarget (G := G) n m := by
  intro F g hg
  have hs : externalCount F g + (m-1) * hit (support F) g + (m-1) * hit (support F) g =
      m * (m-1) := by
    have one (i : Fin m) : ∑ j : Fin m, (if i = j then 0 else 1 : ℕ) = m-1 := by
      simpa using off_diag (fun _ => 1) i
    have col : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else hit (F.factors i) g) =
        (m-1) * hit (support F) g := by
      rw [← hits F hg, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← one i, sum_mul]
      simp [ite_mul]
    have row : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else hit (F.factors j) g) =
        (m-1) * hit (support F) g := by
      rw [sum_comm]; simpa [eq_comm] using col
    have tot : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else 1 : ℕ) = m*(m-1) := by
      simp [one]
    unfold externalCount
    rw [← tot, ← col]
    conv_lhs => rhs; rw [col, ← row]
    rw [ ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp
    · rw [← remove_origins F i j hg, exact_count (F.pair_exact i j hij)]
  have hm := F.nontrivial_m
  by_cases h : g ∈ support F
  · simp [hit,h] at hs ⊢
    have h2 : m = m-2+2 := by omega
    conv_rhs at hs => lhs; rw [h2]
    rw [add_mul,mul_comm (m-2)] at hs
    omega
  · simpa [hit,h] using hs

end EPDF
