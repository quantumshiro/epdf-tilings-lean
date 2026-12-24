import EPDF.CorrBound
import EPDF.LeastSquares

namespace EPDF.Critical
open Filter Topology
lemma large_estimate {n m c x y : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (big : n^2 ≤ c*m^3)
    (b : m^2*x ≤ 2*(n+1) ∨ m^3*x^4 ≤ 16*n^2*y) :
    x^4 ≤ 64*c^2/n + 16*c*y := by
  have np : 0<n := by linarith
  have mp : 0<m := by linarith
  rcases b with a | a
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans (pow_le_pow_of_le_one hx hu (by decide : 3 ≤ 4))
    rw [le_div_iff₀ np]
    have t := pow_le_pow_left₀ (sq_nonneg n) big 2
    have e := pow_le_pow_left₀ (by positivity : 0 ≤ m^2*x) (show m^2*x ≤ 4*n by linarith) 3
    apply le_of_mul_le_mul_left _ (show 0<n^3 by positivity)
    linear_combination x^3*t + c^2*e
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_of_mul_le_mul_left _ (show 0<m^3 by positivity)
  linear_combination a + 16*y*big

theorem large_stability {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) {c : ℝ} (hc : 0 ≤ c)
    (big : ∀ᶠ j in atTop, (N j:ℝ)^2 ≤ c*(M j:ℝ)^3) :
    Tendsto (fun j => leak (A j)) atTop (𝓝 0) ∧
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have grow' : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have t := ((grow'.const_div_atTop (64*c^2)).add (lim.const_mul (16*c))).add
    ((critical_dichotomy A grow lim).1.const_mul 3)
  simp only [mul_zero,add_zero] at t
  have h : Tendsto (fun j => leak (A j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · exact Eventually.of_forall fun j => (ranges _ (means (A j))).1
    filter_upwards [big] with j bj
    have u := ranges _ (means (A j))
    have v := large_family (A j) _ _ (means (A j)) (by unfold level;positivity)
    have w := large_estimate (by exact_mod_cast (A j).nontrivial_n)
      (by exact_mod_cast (A j).nontrivial_m) hc u.1 u.2.1
      (by unfold error cost; positivity) bj v
    have e := mul_nonneg u.1 (sq_nonneg (1-leak (A j)))
    have r := mul_nonneg u.1 e
    unfold critical
    linarith only [w,e,r]
  refine ⟨h,?_⟩
  have u := h.const_mul 18
  rw [mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro j
    unfold distance; linarith [(ranges _ (means (A j))).2.2.2]
  intro j
  unfold distance; linarith [stable (A j)]
end EPDF.Critical
