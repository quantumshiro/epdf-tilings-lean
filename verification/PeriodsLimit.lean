import SharpCutoff
import EPDF.Periods
import OddClosure

namespace EPDF.Critical
open Finset Filter Topology

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

/-- All translations fixing a set, including zero. -/
def translations (T : Finset G) : Finset G :=
  univ.filter fun h => T.image (fun x => h + x) = T

/-- The paper's P counts nonzero translations. -/
def periodCount : ℕ := ∑ i, ((translations (F.factors i)).card - 1)

theorem periods_eq_erase (i : Fin m) :
    periods F i = (translations (F.factors i)).erase 0 := by
  ext h
  rw [period_iff, mem_erase, translations, mem_filter, and_iff_right (mem_univ h)]
  apply and_congr_right
  intro _
  constructor
  · intro hsub
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hsub) ?_
    rw [card_image_of_injective _ (fun _ _ e => add_left_cancel e)]
  · intro e x hx
    exact e ▸ (mem_image_of_mem (fun y => h+y) hx)

theorem periodCount_eq : periodCount F = ∑ i, (periods F i).card := by
  refine sum_congr rfl fun i _ => ?_
  rw [periods_eq_erase, card_erase_of_mem (by simp [translations]; ext; simp)]

/-- Section 8.1, including the exact unnormalised coefficient for any fitted means. -/
theorem period_residual {a b : ℝ} (fit : Fit F a b) :
    (periodCount F : ℝ) * (n-a)^2 =
      (periodCount F : ℝ) * n^4 / ((n:ℝ)-1)^2 * leak F ^ 2 ∧
    (periodCount F : ℝ) * (n-a)^2 ≤ cost F a b := by
  constructor
  · have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
    have np : (0:ℝ) < n := by linarith
    have ne : (n:ℝ)-1 ≠ 0 := by linarith
    rw [leakage_formula F fit.support_zero]
    field_simp
  · rw [periodCount_eq, Nat.cast_sum, sum_mul]
    exact (sum_le_sum fun i _ => period_part F a i).trans (parts F a b)

/-- A relaxed normalized estimate convenient for limits. -/
theorem period_leak :
    (periodCount F : ℝ) / m * leak F ^ 2 ≤ critical F := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  rw [periodCount_eq, Nat.cast_sum]
  apply le_trans _ (period_bound F)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos (show 0 < (n:ℝ)-1 by linarith))]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- The Hajós property quantifies over the two given summands of every
unique-sum tiling, with no symmetry or cardinality assumptions. -/
def Hajos (V : Type*) [AddCommGroup V] [DecidableEq V] [Fintype V] : Prop :=
  ∀ A B : Finset V, (∀ g : V, ∃! p : V × V, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = g) →
    ((translations A).erase 0).Nonempty ∨ ((translations B).erase 0).Nonempty

theorem hajos_pair (h : Hajos G) (i j : Fin m) (ne : i ≠ j) :
    (periods F i).Nonempty ∨ (periods F j).Nonempty := by
  rw [periods_eq_erase, periods_eq_erase]
  apply h
  intro g
  obtain ⟨⟨x,y⟩,⟨hx,hy,e⟩,uniq⟩ := F.pair_exact i j ne g
  change y-x = g at e
  refine ⟨(-x,y), ⟨F.symm i _ hx,hy,by simpa [sub_eq_add_neg,add_comm] using e⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,eq⟩
  change u+v=g at eq
  have k := uniq (-u,v) ⟨F.symm i _ hu,hv, by simpa [sub_eq_add_neg,add_comm] using eq⟩
  simpa using congrArg (fun p : G × G => (-p.1,p.2)) k

theorem hajos_count (h : Hajos G) : m - 1 ≤ periodCount F := by
  let I := univ.filter fun i => (periods F i).Nonempty
  have lone : Iᶜ.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    rcases hajos_pair F h i j ne with a | b
    · exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,a⟩)
    · exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,b⟩)
  rw [card_compl, Fintype.card_fin] at lone
  rw [periodCount_eq]
  calc
    m - 1 ≤ I.card := by omega
    _ = ∑ _i ∈ I, 1 := by simp
    _ ≤ ∑ i ∈ I, (periods F i).card := sum_le_sum fun i hi =>
      card_pos.mpr (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ I)

/-- Finite-size estimate for a group with the Hajós property. -/
theorem hajos_bound (h : Hajos G) : distance F ≤ 9 * Real.sqrt (2 * critical F) := by
  have m2 := F.nontrivial_m
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have t : m ≤ 2 * periodCount F := by have := hajos_count F h; omega
  have half : (1:ℝ)/2 ≤ (periodCount F : ℝ) / m := by
    rw [le_div_iff₀ mp]
    have tt : (m:ℝ) ≤ 2 * periodCount F := by exact_mod_cast t
    linarith
  have sq : leak F ^ 2 ≤ 2 * critical F := by
    linarith [mul_le_mul_of_nonneg_right half (sq_nonneg (leak F)), period_leak F]
  exact (TilingGap.average_bound F).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le sq) (by norm_num))

variable {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (V j)] {N M : ℕ → ℕ}

/-- On the far subsequence the total number of nonzero periods is o(m). -/
theorem far_periods (A : ∀ j, ExactFamily (G := V j) (N j) (M j))
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0))
    (far : Tendsto (fun j => leak (A j)) atTop (𝓝 1)) :
    Tendsto (fun j => (periodCount (A j) : ℝ) / M j) atTop (𝓝 0) := by
  have upper := lim.div (far.pow 2) (by norm_num : (1:ℝ)^2 ≠ 0)
  rw [zero_div] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun j => by positivity) ?_
  filter_upwards [far.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j hj
  exact (le_div_iff₀ (sq_pos_of_pos hj)).mpr (period_leak (A j))

/-- For a fixed number of factors, no nonzero period can persist on that subsequence. -/
theorem far_aperiodic (A : ∀ j, ExactFamily (G := V j) (N j) m)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0))
    (far : Tendsto (fun j => leak (A j)) atTop (𝓝 1)) :
    ∀ᶠ j in atTop, ∀ i, periods (A j) i = ∅ := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have z := far_periods (M := fun _ => m) A lim far
  filter_upwards [z.eventually (gt_mem_nhds (show (0:ℝ)<1/m by positivity))] with j hj
  have t : (periodCount (A j) : ℝ) < 1 := (div_lt_div_iff_of_pos_right mp).mp hj
  have r : periodCount (A j) < 1 := by exact_mod_cast t
  rw [periodCount_eq] at r
  intro i
  have s := single_le_sum (f := fun k => (periods (A j) k).card)
    (fun k _ => Nat.zero_le _) (mem_univ i)
  exact card_eq_zero.mp (by omega)

/-- The positive-density argument does not require a growth condition on n. -/
theorem period_stability (A : ∀ j, ExactFamily (G := V j) (N j) (M j))
    {c : ℝ} (pos : 0 < c)
    (density : ∀ᶠ j in atTop, c ≤ (periodCount (A j) : ℝ) / M j)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)) atTop (𝓝 0) ∧
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have up := (lim.div_const c).sqrt
  rw [zero_div, Real.sqrt_zero] at up
  have low : Tendsto (fun j => leak (A j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (Eventually.of_forall fun j => (ranges (A j) (means _)).1) ?_
    filter_upwards [density] with j hj
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans (period_leak (A j))
  refine ⟨low, ?_⟩
  have d := low.const_mul 18
  rw [mul_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d ?_ ?_
  · exact Eventually.of_forall fun j => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (ranges (A j) (means _)).2.2.2)
  · exact Eventually.of_forall fun j => by unfold distance; linarith [stable (A j)]

/-- Question 19 for groups with the Hajós property and varying m. -/
theorem hajos_stability (A : ∀ j, ExactFamily (G := V j) (N j) (M j))
    (h : ∀ j, Hajos (V j))
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  refine (period_stability A (c := 1/2) (by norm_num) ?_ lim).2
  apply Eventually.of_forall
  intro j
  have hm := (A j).nontrivial_m
  have mp : (0:ℝ) < M j := by exact_mod_cast (show 0 < M j by omega)
  have t : M j ≤ 2 * periodCount (A j) := by
    have := hajos_count (A j) (h j)
    omega
  have tt : (M j : ℝ) ≤ 2 * periodCount (A j) := by exact_mod_cast t
  rw [le_div_iff₀ mp]
  linarith

/-- One periodic factor suffices for eventual subgroup closure when m is fixed. -/
theorem periodic_eventually_closed (A : ∀ j, ExactFamily (G := V j) (N j) m)
    (periodic : ∀ᶠ j in atTop, ∃ i, (periods (A j) i).Nonempty)
    (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ i, diffClosed ((A j).factors i : Set (V j)) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have lower : ∀ᶠ j in atTop, (1:ℝ)/m ≤ (periodCount (A j) : ℝ)/m := by
    filter_upwards [periodic] with j hj
    obtain ⟨i,hi⟩ := hj
    have t : 1 ≤ periodCount (A j) := by
      rw [periodCount_eq]
      exact (card_pos.mpr hi).trans_le (single_le_sum
        (f := fun k => (periods (A j) k).card) (fun k _ => Nat.zero_le _) (mem_univ i))
    exact div_le_div_of_nonneg_right (by exact_mod_cast t) mp.le
  have van := (period_stability (M := fun _ => m) A (by positivity : (0:ℝ)<1/m) lower lim).1
  filter_upwards [grow.eventually (eventually_ge_atTop (8*m)),
    van.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    lim.eventually (gt_mem_nhds (show 0<1/(12*m:ℝ) by positivity))] with j big low err
  exact small_error_closed (A j) big low err

#print axioms periods_eq_erase
#print axioms periodCount_eq
#print axioms period_residual
#print axioms period_leak
#print axioms hajos_pair
#print axioms hajos_count
#print axioms hajos_bound
#print axioms far_periods
#print axioms far_aperiodic
#print axioms period_stability
#print axioms hajos_stability
#print axioms periodic_eventually_closed
end EPDF.Critical
