import EPDF.Limits
import EPDF.AMD

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

noncomputable def level (A : Finset G) := (∑ g ∈ A, (internalCount F g : ℝ)) / A.card

lemma level_center (A : Finset G) :
    ∑ g ∈ A, ((internalCount F g:ℝ) - level F A) = 0 := by
  by_cases h : A = ∅
  · simp [h]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,level,mul_div_cancel₀ _ (by
    exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)),sub_self]

theorem means : Fit F (level F (support F)+2) (level F (AMD.outside F)) := by
  let a := level F (support F) + 2
  let b := level F (AMD.outside F)
  have s : ∑ g ∈ support F, R F a b g = 0 := by
    refine (sum_congr rfl ?_).trans (level_center F (support F))
    intro g hg
    rw [residual_eq F _ _ (fun he => no_zero F (he ▸ hg)),if_pos hg]
    simp [a]
  have u : ∑ g ∈ AMD.outside F, R F a b g = 0 := by
    refine (sum_congr rfl ?_).trans (level_center F (AMD.outside F))
    intro g hg
    simp [AMD.outside] at hg
    rw [residual_eq F _ _ hg.1,if_neg hg.2]
  refine ⟨by unfold level; positivity,?_,s⟩
  unfold AMD.outside at u
  rw [← sum_add_sum_compl (insert 0 (support F)),sum_insert (no_zero F),s,u]
  simp [R]

theorem minimal {a b : ℝ} (fit : Fit F a b) (a' b' : ℝ) :
    cost F a b ≤ cost F a' b' := by
  have e (g : G) : R F a b g * (R F a' b' g - R F a b g) =
      R F a b g * (b-b') + (if g ∈ support F then R F a b g else 0)*(a-a'-(b-b')) := by
    by_cases hz : g=0
    · simp [R,hz]
    by_cases hs : g ∈ support F <;> simp [R,hz,hs]; ring
  have z : ∑ g, R F a b g * (R F a' b' g - R F a b g) = 0 := by
    simp_rw [e]
    rw [sum_add_distrib,← sum_mul,← sum_mul,sum_ite_mem,univ_inter,fit.center,fit.support_zero]
    ring
  have h : ∑ g, 2*(R F a b g * (R F a' b' g - R F a b g)) ≤
      ∑ g, (R F a' b' g ^ 2 - R F a b g ^ 2) := by
    exact sum_le_sum fun g _ => by nlinarith [sq_nonneg (R F a' b' g - R F a b g)]
  rw [← mul_sum,z,mul_zero,sum_sub_distrib] at h
  exact sub_nonneg.mp h

noncomputable def critical := error F (level F (support F)+2) (level F (AMD.outside F))

open Filter Topology in
theorem critical_dichotomy {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (V j)] {N M : ℕ → ℕ}
    (A : ∀ j, ExactFamily (G := V j) (N j) (M j)) (grow : Tendsto N atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => leak (A j)*(1-leak (A j))) atTop (𝓝 0) ∧
    Tendsto (fun j => min (distance (A j)) (2-distance (A j))) atTop (𝓝 0) :=
  dichotomy A (fun j => means (A j)) grow lim
end EPDF.Critical
