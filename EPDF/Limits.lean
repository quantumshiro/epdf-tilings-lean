import EPDF.Averages
import Mathlib.Topology.Algebra.Order.Field
namespace EPDF.Critical
open Finset Filter Topology
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) {a b ε : ℝ}

structure Fit (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  center : ∑ g, R F a b g = 0
  support_zero : ∑ g ∈ support F, R F a b g = 0

noncomputable def error (a b : ℝ) := cost F a b / ((m:ℝ)*n^2)

theorem ranges (fit : Fit F a b) :
    0 ≤ leak F ∧ leak F ≤ 1 ∧ 0 ≤ overlap F ∧ overlap F ≤ 1 := by
  have hn : (2:ℝ)≤n := by exact_mod_cast F.nontrivial_n
  have hm : (2:ℝ)≤m := by exact_mod_cast F.nontrivial_m
  refine ⟨by unfold leak; positivity,?_,by unfold overlap; positivity,?_⟩
  · rw [leakage_formula F fit.support_zero]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [fit.nonneg]
  · unfold overlap
    rw [div_le_iff₀ (by positivity),one_mul]
    have s := sum_le_sum (s := univ) (fun i _ =>
      show (best (F.factors i):ℝ) ≤ n by exact_mod_cast (best_le _).trans (F.size i).le)
    simpa using s

private theorem sqrt_scale {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.sqrt (x+y*x^2) = Real.sqrt (1/x+y)*x := by
  rw [show x+y*x^2=(1/x+y)*x^2 by field_simp,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hx.le]

theorem estimate (fit : Fit F a b) (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    {k : ℕ} (hk : 1 ≤ k) (hn : (k:ℝ)^2 < n)
    {ρ : ℝ} (hr : 2/(k:ℝ) < ρ)
    (tiny : 20*(ε+k*Real.sqrt (1/(n:ℝ)+3*ε)+3*(1/(n:ℝ))) < ρ) :
    leak F*(1-leak F) ≤ 2*ρ ∧ (min (distance F) (2-distance F))^2 ≤ 36*ρ := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have rp : 0 < ρ := lt_trans (by positivity) hr
  have sq := Real.sqrt_nonneg (1/(n:ℝ)+3*ε)
  have ku := le_mul_of_one_le_left sq kp
  have qe : 0 ≤ 1/(n:ℝ) := by positivity
  obtain ⟨lp,lu,op,ou⟩ := ranges F fit
  have dm : 0 ≤ min (distance F) (2-distance F) := by unfold distance; rw [le_min_iff]; constructor <;> linarith
  have eq : leak F = (1-1/(n:ℝ))*(1-a/n) := by
    rw [leakage_formula F fit.support_zero]; field_simp
  by_cases low : a/n ≤ ρ
  · have an : 0 ≤ a/n := div_nonneg fit.nonneg np.le
    have l : 1-leak F ≤ 2*ρ := by rw [eq]; nlinarith [mul_nonneg qe an]
    have h := sparse F fit.nonneg fit.center he hc
    rw [sqrt_scale np (by positivity : 0 ≤ 2*ε),
      show (1+a+Real.sqrt (1/(n:ℝ)+2*ε)*n+ε*n)/n =
        1/(n:ℝ)+a/n+Real.sqrt (1/(n:ℝ)+2*ε)+ε by field_simp] at h
    have v := Real.sqrt_le_sqrt (show 1/(n:ℝ)+2*ε ≤ 1/n+3*ε by linarith)
    have s := min_le_right (distance F) (2-distance F)
    unfold distance at *
    constructor
    · nlinarith
    · nlinarith [sq_le_sq₀ dm (show 0 ≤ 2*overlap F by positivity) |>.mpr (by linarith)]
  · have g : 2*(n:ℝ) ≤ k*a := by
      have h := lt_trans hr (lt_of_not_ge low)
      rw [div_lt_div_iff₀ (by positivity) np] at h
      linarith
    have v : 20*(ε*n+k*Real.sqrt (n+3*ε*n^2)+3) < a := by
      rw [sqrt_scale np (by positivity : 0 ≤ 3*ε)]
      have h := lt_trans tiny (lt_of_not_ge low)
      rw [lt_div_iff₀ np] at h
      rw [show (20:ℝ)*(ε+k*Real.sqrt (1/(n:ℝ)+3*ε)+3*(1/n))*n =
        20*(ε*n+k*(Real.sqrt (1/(n:ℝ)+3*ε)*n)+3) by field_simp] at h
      exact h
    have c := (abs_le.mp (finite_dichotomy F fit.nonneg fit.center he hc hk hn v g)).2
    have l : leak F ≤ ε := by
      have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by have := F.nontrivial_n; omega)
      rw [leakage_formula F fit.support_zero,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr nn)]
    have s := min_le_left (distance F) (2-distance F)
    have st := stable F
    unfold distance at *
    constructor <;> nlinarith


theorem error_scale (a b : ℝ) :
    cost F a b ≤ m*(Real.sqrt (error F a b)*n)^2 := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  rw [mul_pow,Real.sq_sqrt (by unfold error cost; positivity),error]
  field_simp; exact le_rfl

section Sequence
variable {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
  (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) {u v : ℕ → ℝ}

theorem eventual_bounds (fit : ∀ j, Fit (A j) (u j) (v j)) (grow : Tendsto N atTop atTop)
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
  have s := ((ε.add (((x.add (ε.const_mul 3)).sqrt).const_mul (k:ℝ))).add (x.const_mul 3)).const_mul 20
  simp only [mul_zero,add_zero,Real.sqrt_zero] at s
  filter_upwards [hn,s.eventually (gt_mem_nhds pos)] with j h1 h2
  exact estimate (A j) (fit j) (Real.sqrt_nonneg _) (error_scale _ _ _)
    (by exact_mod_cast kp : 1 ≤ k) h1 hr h2

/-- Theorem 12.9, with variable finite groups, orders and numbers of factors. -/
theorem dichotomy (fit : ∀ j, Fit (A j) (u j) (v j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => error (A j) (u j) (v j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)*(1-leak (A j))) atTop (𝓝 0) ∧
    Tendsto (fun j => min (distance (A j)) (2-distance (A j))) atTop (𝓝 0) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [eventual_bounds A fit grow lim (by positivity : 0 < δ/3)] with j h
    obtain ⟨hp,hu,_⟩ := ranges (A j) (fit j)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))]
    linarith [h.1]
  · apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [eventual_bounds A fit grow lim (by positivity : 0 < δ^2/37)] with j h
    rw [Real.dist_eq,sub_zero]
    by_contra! bad
    have z := pow_le_pow_left₀ hd.le bad 2
    rw [sq_abs] at z
    nlinarith [h.2]
end Sequence
end EPDF.Critical
