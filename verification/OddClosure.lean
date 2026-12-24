import EPDF.Odd
import EPDF.Margin

namespace EPDF.Critical
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ}

/-- A failed subtraction costs the squared gap divided by three.
The two inputs and the output use distinct coordinates. -/
theorem three_point_gap (F : ExactFamily (G := G) n m) (a b : ℝ)
    (i : Fin m) (bad : ¬diffClosed (F.factors i : Set G)) :
    max (2*a-n-b) 0 ^ 2 ≤ 3 * ∑ z ∈ used F i, R F a b z ^ 2 := by
  unfold diffClosed at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,ho⟩ := bad
  change x ∈ F.factors i at hx
  change y ∈ F.factors i at hy
  change x-y ∉ F.factors i at ho
  have nx : x ≠ 0 := by
    intro h
    apply ho
    rw [h,zero_sub]
    exact F.symm i y hy
  have ny : y ≠ 0 := by
    intro h
    apply ho
    rwa [h,sub_zero]
  have ng : x-y ≠ 0 := fun h => ho (h.symm ▸ F.zero_mem i)
  have xy : x ≠ y := sub_ne_zero.mp ng
  have xg : x ≠ x-y := fun h => ho (h ▸ hx)
  have yg : y ≠ x-y := fun h => ho (h ▸ hy)
  have pt (z : G) (hz : z ∈ F.factors i) (nz : z ≠ 0) :
      z ∈ used F i ∧ R F a b z = (D F i z : ℝ)-a := by
    have p : 0 < D F i z := count_pos.mpr ⟨0,F.zero_mem i,z,hz,sub_zero _⟩
    obtain ⟨d,s⟩ := isolated F nz p
    exact ⟨mem_filter.mpr ⟨mem_univ _,nz,p⟩,by rw [R,if_neg nz,if_pos (s.mpr hz),d]⟩
  obtain ⟨ux,rx⟩ := pt x hx nx
  obtain ⟨uy,ry⟩ := pt y hy ny
  have pg : 0 < D F i (x-y) := count_pos.mpr ⟨y,hy,x,hx,rfl⟩
  have ug : x-y ∈ used F i := mem_filter.mpr ⟨mem_univ _,ng,pg⟩
  obtain ⟨d,s⟩ := isolated F ng pg
  have rg : R F a b (x-y) = (D F i (x-y) : ℝ)-b := by
    rw [R,if_neg ng,d,if_neg (mt s.mp ho)]
  have tr : (D F i x:ℝ)+D F i y ≤ n+(D F i (x-y):ℝ) := by
    have h := triangle (F.factors i) x y
    rw [F.size] at h
    exact_mod_cast h
  let f := R F a b
  have gap : max (2*a-n-b) 0 ≤ |f (x-y) - f x - f y| := by
    apply max_le _ (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    unfold f
    linarith
  have sub : ({x,y,x-y} : Finset G) ⊆ used F i := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have part := sum_le_sum_of_subset_of_nonneg sub
    (f := fun z => f z ^ 2) (fun z _ _ => sq_nonneg _)
  rw [sum_insert (by simp [xy,xg]),sum_insert (by simp [yg]),sum_singleton] at part
  have sqgap := pow_le_pow_left₀ (le_max_right _ _) gap 2
  rw [sq_abs] at sqgap
  change _ ≤ 3 * ∑ z ∈ used F i, f z ^ 2
  nlinarith only [sqgap,part,sq_nonneg (f x - f y),sq_nonneg (f (x-y)+f x),
    sq_nonneg (f (x-y)+f y)]

theorem gap_bound_three (F : ExactFamily (G := G) n m) (a b : ℝ) :
    ((univ.filter fun i => ¬diffClosed (F.factors i : Set G)).card:ℝ) *
      max (2*a-n-b) 0 ^ 2 ≤ 3 * cost F a b := by
  let B := univ.filter fun i => ¬diffClosed (F.factors i : Set G)
  have d : (B : Set (Fin m)).PairwiseDisjoint (used F) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨nz,p⟩ := (mem_filter.mp hx).2
    exact nz (exact_implies_supportDisjoint (F.pair_exact _ _ hij) _
      (count_pos.mp p) (count_pos.mp (mem_filter.mp hy).2.2))
  have s := sum_le_sum (s := B) fun i hi =>
    three_point_gap F a b i (mem_filter.mp hi).2
  rw [sum_const,nsmul_eq_mul,← mul_sum] at s
  have e := sum_le_univ_sum_of_nonneg (s := B.biUnion (used F))
    (fun z => sq_nonneg (R F a b z))
  rw [sum_biUnion d] at e
  exact s.trans (mul_le_mul_of_nonneg_left e (by norm_num))

/-- A finite criterion upgrading small leakage to exact closure. -/
theorem small_error_closed (F : ExactFamily (G := G) n m)
    (big : 8*m ≤ n) (small : leak F < 1/16)
    (err : critical F < 1/(12*m:ℝ)) :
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
  have costlt : 12*cost F a b < (n:ℝ)^2 := by
    change cost F a b / ((m:ℝ)*n^2) < 1/(12*m:ℝ) at err
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at err
    apply lt_of_mul_lt_mul_left _ mp.le
    linarith
  intro i
  by_contra no
  let B := univ.filter fun j => ¬ diffClosed (F.factors j : Set G)
  have one : (1:ℝ) ≤ B.card := by
    exact_mod_cast (card_pos.mpr (show B.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,no⟩⟩))
  have u := gap_bound_three F a b
  rw [max_eq_left (by linarith : 0 ≤ 2*a-n-b)] at u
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
    lim.eventually (gt_mem_nhds (show 0<1/(12*m:ℝ) by positivity))] with j big low err
  exact small_error_closed (A j) big low err

#print axioms three_point_gap
#print axioms gap_bound_three
#print axioms small_error_closed
#print axioms odd_eventually_closed
end EPDF.Critical
