import EPDF.DualGap
namespace EPDF.Critical
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

noncomputable def tr (i : Fin m) (f : G → ℝ) (g : G) := ∑ z ∈ F.factors i, f (g+z)
noncomputable def freqSum (i : Fin m) (χ : AddChar G ℂ) := ∑ z ∈ F.factors i, χ (-z)

omit [DecidableEq G] in
lemma hat_tr (i : Fin m) (f : G → ℝ) (χ : AddChar G ℂ) :
    hat (tr F i f) χ = freqSum F i χ * hat f χ := by
  simp only [tr,hat,freqSum,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  refine (sum_congr rfl (g:=fun g => χ (-z)*((f (g+z):ℂ)*χ (g+z))) ?_).trans
    (Equiv.sum_comp (Equiv.addRight z) (fun x => χ (-z)*((f x:ℂ)*χ x)))
  intro g _
  rw [mul_left_comm,← χ.map_add_eq_mul,show -z+(g+z)=g by abel]

omit [DecidableEq G] in
lemma freq_le (i : Fin m) (χ : AddChar G ℂ) : ‖freqSum F i χ‖ ≤ n := by
  have e (z : G) : ‖χ z‖=1 := by
    have h : ‖χ z‖^2=1 := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← χ.map_neg_eq_conj,
        ← χ.map_add_eq_mul,add_neg_cancel,χ.map_zero_eq_one,Complex.ofReal_one]
    nlinarith [norm_nonneg (χ z)]
  unfold freqSum
  exact (norm_sum_le _ _).trans (by simp [e,F.size])

omit [DecidableEq G] in
lemma freq_total (χ : AddChar G ℂ) (ne : χ ≠ 0) :
    ∑ i, ‖freqSum F i χ‖^2 ≤ (n:ℝ)^2 := by
  by_cases ex : ∃ i, freqSum F i χ ≠ 0
  · obtain ⟨i,hi⟩ := ex
    rw [sum_eq_single i]
    · exact pow_le_pow_left₀ (norm_nonneg _) (freq_le F i χ) _
    · intro j _ hji
      have e := (exact_iff_fourier _ _ (by rw [F.size,F.size,F.group_size])).mp
        (F.pair_exact i j hji.symm) χ ne
      have z : ∑ x ∈ F.factors j, χ x = 0 := (mul_eq_zero.mp e).resolve_left hi
      have y : freqSum F j χ = 0 := by
        simpa [freqSum,AddChar.map_neg_eq_conj] using congrArg (starRingEnd ℂ) z
      simp [y]
    simp
  push Not at ex
  simp [ex]

omit [DecidableEq G] in
lemma tr_single (i : Fin m) (f : G → ℝ) :
    ∑ g, tr F i f g ^2 ≤ (n:ℝ)^2 * ∑ g, f g ^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Fintype.card G by positivity)
  rw [← pl,mul_left_comm,← pl,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [hat_tr,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (freq_le F i χ) 2) (sq_nonneg _)

omit [DecidableEq G] in
theorem tr_total (f : G → ℝ) (zero : ∑ g, f g = 0) :
    ∑ i, ∑ g, tr F i f g ^2 ≤ (n:ℝ)^2 * ∑ g, f g ^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Fintype.card G by positivity)
  rw [mul_sum,mul_left_comm (Fintype.card G:ℝ),← pl,mul_sum]
  simp_rw [← pl (G:=G) (tr F _ f)]
  rw [sum_comm]
  apply sum_le_sum
  intro χ _
  simp_rw [hat_tr,norm_mul,mul_pow,← sum_mul]
  by_cases e : χ=0
  · subst χ; simp [hat,← Complex.ofReal_sum,zero]
  exact mul_le_mul_of_nonneg_right (freq_total F χ e) (sq_nonneg _)

noncomputable def localPart (f : G → ℝ) (i : Fin m) (g : G) :=
  if g ∈ used F i then f g else 0
noncomputable def excess (f : G → ℝ) (i : Fin m) (g : G) :=
  tr F i f g - tr F i (localPart F f i) g

theorem excess_total (f : G → ℝ) (zero : ∑ g, f g = 0) :
    ∑ i, ∑ g, excess F f i g ^2 ≤ 4*(n:ℝ)^2 * ∑ g, f g ^2 := by
  have dis : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (used F) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨nz,p⟩ := (mem_filter.mp hx).2
    exact nz (exact_implies_supportDisjoint (F.pair_exact _ _ hij) _
      (count_pos.mp p) (count_pos.mp (mem_filter.mp hy).2.2))
  have u : ∑ i, ∑ g, localPart F f i g ^2 ≤ ∑ g, f g ^2 := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=univ.biUnion (used F)) (fun g => sq_nonneg (f g)))
    rw [sum_biUnion dis]
    simp [localPart,ite_pow,sum_ite_mem]
  have h := sum_le_sum (s:=univ) fun i _ => tr_single F i (localPart F f i)
  rw [← mul_sum] at h
  have v := h.trans (mul_le_mul_of_nonneg_left u (sq_nonneg _))
  have w (i g) : excess F f i g ^ 2 ≤ 2*(tr F i f g)^2 + 2*(tr F i (localPart F f i) g)^2 := by
    unfold excess
    nlinarith [sq_nonneg (tr F i f g + tr F i (localPart F f i) g)]
  have r := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun g _ => w i g
  simp only [sum_add_distrib,← mul_sum] at r
  linarith [tr_total F f zero]
end EPDF.Critical
