import EPDF.Parity
namespace EPDF.Critical
open Finset Filter Topology
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

theorem odd_gap (odd : Odd m) (big : 8*m^2 ≤ n)
    (small : critical F < 1/(8*m:ℝ)) : 1 ≤ 2*(m:ℝ)*(1-leak F) := by
  let a := level F (support F)+2
  let b := level F (AMD.outside F)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  have hm : (2:ℝ) ≤ m := by exact_mod_cast F.nontrivial_m
  have mp : (0:ℝ)<m := by linarith
  have np : (0:ℝ)<n := by linarith
  have bg : 8*(m:ℝ)^2 ≤ n := by exact_mod_cast big
  have den : (0:ℝ)<n+1-(m:ℝ) := by nlinarith
  have c := centered F a b (means F).center
  have u : b ≤ (m:ℝ)+1/2 := by
    apply le_of_mul_le_mul_left _ den
    have ap : 0 ≤ a := by unfold a level; positivity
    nlinarith [mul_nonneg mp.le ap]
  have l : (m:ℝ)*leak F ≤ b := by
    have bp : 0 ≤ b := by unfold b level; positivity
    have e : (m:ℝ)*leak F*n^2 = (n-1:ℝ)*(n+1-(m:ℝ))*b := by
      rw [leakage_formula F (means F).support_zero]
      change (m:ℝ)*(((n:ℝ)-1)*(n-a)/n^2)*n^2=_
      field_simp
      linear_combination ((n:ℝ)-1)*c
    apply le_of_mul_le_mul_right _ (show 0<(n:ℝ)^2 by positivity)
    rw [e,mul_comm b]
    exact mul_le_mul_of_nonneg_right (by nlinarith) bp
  by_contra! bad
  have d : (m:ℝ)-1/2 ≤ b := by linarith
  have point (g) (hg : g ∈ regular F) : (1:ℝ)/4 ≤ R F a b g ^ 2 := by
    have h := (mem_sdiff.mp hg).1
    simp [AMD.outside] at h
    rw [R,if_neg h.1,if_neg h.2]
    obtain ⟨k,hk⟩ := regular_even F g hg
    obtain ⟨r,hr⟩ := odd
    rcases show total F g + 1 ≤ m ∨ m+1 ≤ total F g by omega with t|t
    · have p : (total F g:ℝ)+1 ≤ m := by exact_mod_cast t
      nlinarith [show (total F g:ℝ)-b ≤ -1/2 by linarith]
    · have p : (m:ℝ)+1 ≤ total F g := by exact_mod_cast t
      nlinarith [show 1/2 ≤ (total F g:ℝ)-b by linarith]
  have s := (sum_le_sum point).trans (sum_le_univ_sum_of_nonneg (fun g => sq_nonneg (R F a b g)))
  rw [sum_const,nsmul_eq_mul] at s
  have size : (n:ℝ)^2 ≤ 2*(regular F).card := by exact_mod_cast regular_size F big
  change cost F a b / ((m:ℝ)*n^2) < _ at small
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at small
  unfold cost at small
  nlinarith [mul_le_mul_of_nonneg_right (show (n:ℝ)^2 ≤ 8*(∑ g, R F a b g ^ 2) by linarith) mp.le]

theorem odd_stability {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) m) (odd : Odd m) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)) atTop (𝓝 0) ∧
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have t := (critical_dichotomy A grow lim).1.const_mul (2*(m:ℝ))
  rw [mul_zero] at t
  have h : Tendsto (fun j => leak (A j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · exact Eventually.of_forall fun j => (ranges _ (means (A j))).1
    filter_upwards [grow.eventually (eventually_ge_atTop (8*m^2)),
      lim.eventually (gt_mem_nhds (show 0<1/(8*m:ℝ) by positivity))] with j big small
    have e := mul_le_mul_of_nonneg_left (odd_gap (A j) odd big small) (ranges _ (means (A j))).1
    linarith
  refine ⟨h,?_⟩
  have u := h.const_mul 18
  rw [mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro j
    unfold distance; linarith [(ranges _ (means (A j))).2.2.2]
  intro j
  unfold distance; linarith [stable (A j)]
end EPDF.Critical
