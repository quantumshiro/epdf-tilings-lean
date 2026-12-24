import EPDF.Bounds

namespace EPDF.Critical
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

/-- At most three types of errors are caused by replacing points of a subgroup. -/
theorem reverse_stability : leak F ≤ 3 * (1 - overlap F) := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  have aux (i : Fin m) :
      (loss (F.factors i) : ℝ) ≤ 3 * ((n:ℝ) - best (F.factors i)) * n := by
    let T := F.factors i
    have sz : T.card = n := F.size i
    change (loss T : ℝ) ≤ 3 * ((n:ℝ) - best T) * n
    by_cases ne : (candidates T).Nonempty
    · obtain ⟨H, hH, e⟩ := exists_mem_eq_sup _ ne (fun H => (T ∩ H).card)
      obtain ⟨size, cl⟩ := (mem_filter.mp hH).2
      have up := (sharp T H cl size _ rfl).2
      have eq := card_sdiff_add_card_inter T H
      rw [sz] at eq up
      unfold best
      rw [e]
      have eq' : ((T \ H).card : ℝ) + (T ∩ H).card = n := by exact_mod_cast eq
      have up' : (loss T : ℝ) ≤ 3 * ((T \ H).card : ℝ) * n := by
        exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) up)
      rw [show (n:ℝ) - (T ∩ H).card = (T \ H).card by linarith]
      exact up'
    · have empty := not_nonempty_iff_eq_empty.mp ne
      have bd : loss T ≤ ∑ _x ∈ T, T.card := sum_le_sum fun _ _ => Nat.sub_le _ _
      simp only [sum_const, smul_eq_mul, sz] at bd
      have bd' : (loss T : ℝ) ≤ (n:ℝ)*n := by exact_mod_cast bd
      simp [best,empty]
      nlinarith
  have sum := sum_le_sum (s := univ) fun i _ => aux i
  rw [← sum_mul, ← mul_sum, sum_sub_distrib] at sum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  unfold leak overlap
  field_simp
  nlinarith

theorem matching_bound :
    |distance F - 2 * leak F| ≤
      18 * (leak F * (1-leak F)) + 3 * min (distance F) (2-distance F) := by
  obtain ⟨hl, hu, ho, hv⟩ := ranges F (means F)
  have a := mul_le_mul_of_nonneg_right (stable F) (sub_nonneg.mpr hu)
  have b := mul_le_mul_of_nonneg_right (reverse_stability F) ho
  have c := mul_nonneg hl ho
  have d := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)
  have e := mul_nonneg hl (sub_nonneg.mpr hu)
  unfold distance
  rw [abs_le]
  rcases min_choice (2*(1-overlap F)) (2-2*(1-overlap F)) with h|h <;>
    rw [h] <;> constructor <;> nlinarith [sq_nonneg (1-overlap F)]

theorem matched_limit {V : ℕ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => distance (A j) - 2 * leak (A j)) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := critical_dichotomy A grow lim
  have upper := (a.const_mul 18).add (b.const_mul 3)
  simp only [mul_zero,add_zero] at upper
  have lower := upper.neg
  rw [neg_zero] at lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
    (fun j => (abs_le.mp (matching_bound (A j))).1)
    (fun j => (abs_le.mp (matching_bound (A j))).2)

#print axioms reverse_stability
#print axioms matching_bound
#print axioms matched_limit
end EPDF.Critical
