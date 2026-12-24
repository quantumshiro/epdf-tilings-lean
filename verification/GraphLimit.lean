import Cayley
import Matched
import OddClosure
import EPDF.LargeLimit

/-! Apply the clique argument to the residuals, independently of band_closed.
The finite estimates for the sparse case and the endpoint inequalities are shared. -/
namespace EPDF.CliqueProof
open Finset Filter Topology Critical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) {a b ε : ℝ}

private lemma scale_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.sqrt (x+y*x^2) = Real.sqrt (1/x+y)*x := by
  rw [show x+y*x^2=(1/x+y)*x^2 by field_simp,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hx.le]

lemma factor_counts (fit : Fit F a b) (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    (i : Fin m) (good : ∀ g ∈ used F i, |R F a b g| ≤ ε*n) :
    let e := ε + Real.sqrt (1/(n:ℝ)+3*ε)
    Counts (cayley _ (F.zero_mem i) (F.symm i))
      ((a/n-e)*n) ((a/n+e)*n) (e*n) := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have eq := div_mul_cancel₀ a np.ne'
  have p : 0 ≤ Real.sqrt (1/(n:ℝ)+3*ε)*n := by positivity
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · intro x y ne hy
    rw [common_count]
    obtain ⟨l,u⟩ := abs_le.mp (inside_close F i good (memN.mp hy) (sub_ne_zero.mpr ne))
    unfold D at l u
    constructor <;> linarith
  · intro x y hy
    rw [common_count]
    have t := outside_small F fit.nonneg fit.center he hc i good (mt memN.mpr hy)
    rw [scale_sqrt np (by positivity : 0 ≤ 3*ε)] at t
    unfold D at t
    linarith [mul_nonneg he np.le]

/-- A single selected factor with positive normalised inside count must close. -/
theorem graph_step (fit : Fit F a b) (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    {k : ℕ} (hk : 1 ≤ k) (hn : (k:ℝ)^2 < n) (many : 2 < k*(a/n))
    (tiny : 20*(1/(n:ℝ)+(1+(k:ℝ)+k*k)*(ε+Real.sqrt (1/(n:ℝ)+3*ε))) < a/n) :
    |(n:ℝ)-a| ≤ ε*n := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨i,good⟩ := select F a b he hc
  have bd := factor_counts F fit he hc i good
  have deg (x : G) : (((cayley _ (F.zero_mem i) (F.symm i)).N x).card:ℝ) = n := by
    rw [degree,F.size]
  have un := scaled np (by positivity : 0 ≤ ε + Real.sqrt (1/(n:ℝ)+3*ε)) deg bd many tiny
  have eq := div_mul_cancel₀ a np.ne'
  have k2 : 2*(n:ℝ) < k*a := by
    have h := mul_lt_mul_of_pos_right many np
    rwa [mul_assoc,eq] at h
  have t := mul_lt_mul_of_pos_right tiny np
  have non : 0 ≤ (1+(k:ℝ)+k*k)*(ε+Real.sqrt (1/(n:ℝ)+3*ε))*n := by positivity
  have al : 20 < a := by linarith [one_div_mul_cancel np.ne']
  have large : (n:ℝ) < (3*(a/n)*n/4)*(3*(a/n)*n/4) := by
    rw [mul_assoc,eq]
    nlinarith [sq_nonneg ((k:ℝ)-a/2)]
  have hm := F.nontrivial_m
  obtain ⟨j,hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,fun h => by have hh := congrArg Fin.val h; simp [e] at hh⟩
    · exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  have closed := forced_closure un (by linarith) (by rw [F.size];exact large) _
    (F.pair_exact i j hij)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (blocks F i).card by
    rw [block_size]; have := F.nontrivial_n; omega)
  obtain ⟨nz,mem⟩ := mem_erase.mp hx
  have h := inside_close F i good mem nz
  have cnt : D F i x = n := by
    rw [D,count_sum]
    have h1 (z : G) (hz : z ∈ F.factors i) : x+z ∈ F.factors i := by
      simpa using closed _ mem _ (F.symm _ _ hz)
    rw [sum_const_nat (m := 1) (fun z hz => if_pos (h1 z hz)),F.size,mul_one]
  rwa [cnt] at h


/- The elementary limit estimates below follow EPDF.Limits, LeastSquares,
LargeLimit, Odd and the two paper modules. The smallness condition now pays
for all pairs of independent centers. No previous dichotomy is invoked. -/
lemma graph_estimate (fit : Fit F a b) (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    {k : ℕ} (hk : 1 ≤ k) (hn : (k:ℝ)^2 < n)
    {ρ : ℝ} (hr : 2/(k:ℝ) < ρ)
    (tiny : 20*(1/(n:ℝ)+(1+(k:ℝ)+k*k)*(ε+Real.sqrt (1/(n:ℝ)+3*ε))) < ρ) :
    leak F*(1-leak F) ≤ 2*ρ ∧ (min (distance F) (2-distance F))^2 ≤ 36*ρ := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have rp : 0 < ρ := lt_trans (by positivity) hr
  have sq := Real.sqrt_nonneg (1/(n:ℝ)+3*ε)
  have ku := le_mul_of_one_le_left (show 0 ≤ ε + Real.sqrt (1/(n:ℝ)+3*ε) by positivity)
    (show 1 ≤ 1+(k:ℝ)+k*k by nlinarith)
  have qe : 0 ≤ 1/(n:ℝ) := by positivity
  obtain ⟨lp,lu,op,ou⟩ := ranges F fit
  have dm : 0 ≤ min (distance F) (2-distance F) := by unfold distance; rw [le_min_iff]; constructor <;> linarith
  have eq : leak F = (1-1/(n:ℝ))*(1-a/n) := by
    rw [leakage_formula F fit.support_zero]; field_simp
  by_cases low : a/n ≤ ρ
  · have an : 0 ≤ a/n := div_nonneg fit.nonneg np.le
    have l : 1-leak F ≤ 2*ρ := by rw [eq]; nlinarith [mul_nonneg qe an]
    have h := sparse F fit.nonneg fit.center he hc
    rw [scale_sqrt np (by positivity : 0 ≤ 2*ε),
      show (1+a+Real.sqrt (1/(n:ℝ)+2*ε)*n+ε*n)/n =
        1/(n:ℝ)+a/n+Real.sqrt (1/(n:ℝ)+2*ε)+ε by field_simp] at h
    have v := Real.sqrt_le_sqrt (show 1/(n:ℝ)+2*ε ≤ 1/n+3*ε by linarith)
    have s := min_le_right (distance F) (2-distance F)
    unfold distance at *
    constructor
    · nlinarith
    · nlinarith [sq_le_sq₀ dm (show 0 ≤ 2*overlap F by positivity) |>.mpr (by linarith)]
  · have many : 2 < k*(a/n) := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : (0:ℝ)<k)).mp (hr.trans (lt_of_not_ge low))
    have c := (abs_le.mp (graph_step F fit he hc hk hn many (tiny.trans (lt_of_not_ge low)))).2
    have l : leak F ≤ ε := by
      have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by have := F.nontrivial_n; omega)
      rw [leakage_formula F fit.support_zero,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr nn)]
    have s := min_le_left (distance F) (2-distance F)
    have st := stable F
    unfold distance at *
    constructor <;> nlinarith

section Sequence
variable {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
  (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) {u v : ℕ → ℝ}

theorem graph_bounds (fit : ∀ j, Fit (A j) (u j) (v j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => error (A j) (u j) (v j)) atTop (𝓝 0))
    {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ j in atTop, leak (A j)*(1-leak (A j)) ≤ 2*ρ ∧
      (min (distance (A j)) (2-distance (A j)))^2 ≤ 36*ρ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ρ)
  have kp : (0:ℝ)<k := lt_trans (by positivity) hk
  have hr : 2/(k:ℝ) < ρ := by rw [div_lt_iff₀ kp]; rw [div_lt_iff₀ pos] at hk; linarith
  have inc : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have hn := inc.eventually (eventually_gt_atTop ((k:ℝ)^2))
  have ε := lim.sqrt
  rw [Real.sqrt_zero] at ε
  have x := inc.const_div_atTop 1
  have s := (x.add ((ε.add (x.add (ε.const_mul 3)).sqrt).const_mul
    (1+(k:ℝ)+k*k))).const_mul 20
  simp only [mul_zero,add_zero,Real.sqrt_zero] at s
  filter_upwards [hn,s.eventually (gt_mem_nhds pos)] with j h1 h2
  exact graph_estimate (A j) (fit j) (Real.sqrt_nonneg _) (error_scale _ _ _)
    (by exact_mod_cast kp : 1 ≤ k) h1 hr h2

/-- The clique proof, with variable groups, orders and numbers of factors. -/
theorem graph_dichotomy (fit : ∀ j, Fit (A j) (u j) (v j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => error (A j) (u j) (v j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)*(1-leak (A j))) atTop (𝓝 0) ∧
    Tendsto (fun j => min (distance (A j)) (2-distance (A j))) atTop (𝓝 0) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [graph_bounds A fit grow lim (by positivity : 0 < δ/3)] with j h
    obtain ⟨hp,hu,_⟩ := ranges (A j) (fit j)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))]
    linarith [h.1]
  · apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [graph_bounds A fit grow lim (by positivity : 0 < δ^2/37)] with j h
    rw [Real.dist_eq,sub_zero]
    by_contra! bad
    have z := pow_le_pow_left₀ hd.le bad 2
    rw [sq_abs] at z
    nlinarith [h.2]
end Sequence

theorem graph_critical {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)*(1-leak (A j))) atTop (𝓝 0) ∧
    Tendsto (fun j => min (distance (A j)) (2-distance (A j))) atTop (𝓝 0) :=
  graph_dichotomy A (fun j => means (A j)) grow lim

theorem graph_matched {V : ℕ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => distance (A j) - 2 * leak (A j)) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := graph_critical A grow lim
  have upper := (a.const_mul 18).add (b.const_mul 3)
  simp only [mul_zero,add_zero] at upper
  have lower := upper.neg
  rw [neg_zero] at lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
    (fun j => (abs_le.mp (matching_bound (A j))).1)
    (fun j => (abs_le.mp (matching_bound (A j))).2)

theorem graph_large {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) {c : ℝ} (hc : 0 ≤ c)
    (big : ∀ᶠ j in atTop, (N j:ℝ)^2 ≤ c*(M j:ℝ)^3) :
    Tendsto (fun j => leak (A j)) atTop (𝓝 0) ∧
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have grow' : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have t := ((grow'.const_div_atTop (64*c^2)).add (lim.const_mul (16*c))).add
    ((graph_critical A grow lim).1.const_mul 3)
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

theorem graph_odd {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) m) (odd : Odd m) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)) atTop (𝓝 0) ∧
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have t := (graph_critical A grow lim).1.const_mul (2*(m:ℝ))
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

theorem graph_odd_closed {V : ℕ → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, DecidableEq (V j)] [∀ j, Fintype (V j)] {N : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) m) (odd : Odd m)
    (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ i, diffClosed ((A j).factors i : Set (V j)) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := (A 0).nontrivial_m; omega)
  have van := (graph_odd A odd grow lim).1
  filter_upwards [grow.eventually (eventually_ge_atTop (8*m)),
    van.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    lim.eventually (gt_mem_nhds (show 0<1/(12*m:ℝ) by positivity))] with j big low err
  exact small_error_closed (A j) big low err
#print axioms finite_cliques
#print axioms unique_large_cliques
#print axioms subgroup_clique
#print axioms two_subgroups
#print axioms pair_bound
#print axioms forced_closure
#print axioms graph_step
#print axioms graph_critical
#print axioms graph_matched
#print axioms graph_large
#print axioms graph_odd_closed
end EPDF.CliqueProof
