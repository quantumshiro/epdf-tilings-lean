import EPDF.Odd
import EPDF.Margin

namespace EPDF.Critical
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ}

/-- A finite criterion upgrading small leakage to exact closure. -/
theorem small_error_closed (F : ExactFamily (G := G) n m)
    (big : 8*m ≤ n) (small : leak F < 1/16)
    (err : critical F < 1/(36*m:ℝ)) :
    ∀ i, diffClosed (F.factors i : Set G) := by
  let a := level F (support F)+2
  let b := level F (AMD.outside F)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  have hm : (2:ℝ) ≤ m := by exact_mod_cast F.nontrivial_m
  have bg : 8*(m:ℝ) ≤ n := by exact_mod_cast big
  have np : (0:ℝ)<n := by linarith
  have mp : (0:ℝ)<m := by linarith
  have al : 7*(n:ℝ) ≤ 8*a := by
    rw [leakage_formula F (means F).support_zero] at small
    change ((n:ℝ)-1)*(n-a)/n^2 < 1/16 at small
    rw [div_lt_iff₀ (by positivity)] at small
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)
      (show 0 ≤ (n:ℝ)*7-8*a by linarith)]
  have bu : 4*b ≤ n := by
    have c := centered F a b (means F).center
    have ap : 0 ≤ a := (means F).nonneg
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1-m by linarith)
    nlinarith [mul_nonneg mp.le ap, mul_le_mul_of_nonneg_right bg np.le]
  have gap : (n:ℝ)/2 ≤ 2*a-n-b := by linarith
  have costlt : 36*cost F a b < (n:ℝ)^2 := by
    change cost F a b / ((m:ℝ)*n^2) < 1/(36*m:ℝ) at err
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at err
    apply lt_of_mul_lt_mul_left _ mp.le
    linarith
  intro i
  by_contra no
  let B := univ.filter fun j => ¬ diffClosed (F.factors j : Set G)
  have one : (1:ℝ) ≤ B.card := by
    exact_mod_cast (card_pos.mpr (show B.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩))
  have u := gap_bound F (a:=a) (b:=b) (by linarith)
  have l := le_mul_of_one_le_left (sq_nonneg (2*a-n-b)) one
  have v := pow_le_pow_left₀ (show (0:ℝ) ≤ n/2 by positivity) gap 2
  linarith [v.trans (l.trans u)]

theorem odd_eventually_closed {V : ℕ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)] {N : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) m) (odd : Odd m)
    (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ i, diffClosed ((A j).factors i : Set (V j)) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have van := (odd_stability A odd grow lim).1
  filter_upwards [grow.eventually (eventually_ge_atTop (8*m)),
    van.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    lim.eventually (gt_mem_nhds (show 0<1/(36*m:ℝ) by positivity))] with j big low err
  exact small_error_closed (A j) big low err

#print axioms small_error_closed
#print axioms odd_eventually_closed
end EPDF.Critical
