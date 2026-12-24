import EPDF.GoldSpan
import EPDF.Quintic
namespace EPDF.Critical
open Finset
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]

theorem graph_bound (f : V → V) (c : ℕ) (bound : ∀ a : V, a ≠ 0 → ∀ x, freq f a x ≤ c)
    (g : V × V) (hg : g ≠ 0) : diffCount (graph f) (graph f) g ≤ c := by
  obtain ⟨a,b⟩ := g
  by_cases z : 0 < diffCount (graph f) (graph f) (a,b)
  · rw [graph_counts,card_pos] at z
    obtain ⟨x,hx⟩ := z
    have e := (mem_filter.mp hx).2
    subst b
    exact bound a (fun h => hg (by simp [h])) x
  omega

theorem distance_bound (A : Finset V) (pos : 0<A.card) (c : ℕ)
    (bound : ∀ g : V, g ≠ 0 → diffCount A A g ≤ c) :
    2-(1+Real.sqrt (1+4*c*(A.card-1:ℝ)))/A.card ≤ 2*(1-(best A:ℝ)/A.card) := by
  classical
  have h : (best A:ℝ)^2 ≤ best A + (c:ℝ)*(A.card-1:ℝ) := by
    by_cases ne : (candidates A).Nonempty
    · obtain ⟨H,hh,e⟩ := exists_mem_eq_sup _ ne (fun H => (A ∩ H).card)
      obtain ⟨size,cl⟩ := (mem_filter.mp hh).2
      have h0 : (0:V) ∈ H := by
        obtain ⟨x,hx⟩ := card_pos.mp (size.symm ▸ pos : 0<H.card)
        simpa using cl x hx x hx
      let T := A ∩ H
      have r := (mass T H cl).1
      have d : T ∩ H=T := inter_eq_left.mpr inter_subset_right
      have b (g) (hg : g ∈ H.erase 0) : diffCount T T g ≤ c := by
        refine le_trans (card_le_card ?_) (bound g (mem_erase.mp hg).1)
        intro p hp
        obtain ⟨h1,h2⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp h1).1).1,
          (mem_inter.mp (mem_product.mp h1).2).1⟩,h2⟩
      rw [d,← sum_erase_add _ _ h0,show diffCount T T 0=T.card by simp [count_sum]] at r
      have s := sum_le_sum b
      rw [sum_const,smul_eq_mul,card_erase_of_mem h0,size] at s
      have h : T.card^2 ≤ T.card+c*(A.card-1) := by rw [mul_comm c]; omega
      unfold best
      rw [e,← Nat.cast_one (R:=ℝ),← Nat.cast_sub pos]
      exact_mod_cast h
    · simp [best,not_nonempty_iff_eq_empty.mp ne]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast pos))
  have hp : (0:ℝ)<A.card := by exact_mod_cast pos
  have l : (2*(best A:ℝ)-1)^2 ≤ 1+4*c*(A.card-1:ℝ) := by nlinarith
  have r := (Real.le_sqrt_of_sq_le l)
  field_simp
  linarith

end EPDF.Critical

namespace EPDF.Quintic
open Finset Critical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [DecidableEq K]
theorem cap (ns : ¬IsSquare (-1:K)) (a : K) (ha : a ≠ 0) (x : K) :
    freq (fun z => z^5) a x ≤ 4 := by
  let S := univ.filter fun u : K => (x-a)^2+u^2=a^2
  have b : S.card ≤ 2 := by
    by_cases h : S.Nonempty
    · obtain ⟨y,hy⟩ := h
      have sub : S ⊆ {y,-y} := by
        intro u hu
        have e := add_left_cancel (((mem_filter.mp hu).2).trans ((mem_filter.mp hy).2).symm)
        simpa using sq_eq_sq_iff_eq_or_eq_neg.mp e
      exact (card_le_card sub).trans (by simpa using card_insert_le y ({-y}:Finset K))
    simp [not_nonempty_iff_eq_empty.mp h]
  have r := row ns ha (x-a)
  rw [sub_add_cancel] at r
  unfold S at b
  omega
end EPDF.Quintic
