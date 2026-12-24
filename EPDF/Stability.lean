import EPDF.Repair
import EPDF.Distance
import Mathlib.Analysis.Real.Sqrt

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

private theorem normalize_bound (t n l : ℝ) (hn : 0 < n) (ht : 6*t < n)
    (h : 3*t*n ≤ l+6*t^2) :
    2*t/n ≤ (1-Real.sqrt (1-8*(l/n^2)/3))/2 := by
  have he : 1-8*(l/n^2)/3 ≤ (1-4*t/n)^2 := by
    field_simp
    nlinarith
  have hs : Real.sqrt (1-8*(l/n^2)/3) ≤ 1-4*t/n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by field_simp; linarith,he⟩
  rw [mul_div_assoc 4 t n] at hs
  rw [mul_div_assoc 2 t n]
  linarith

/-- A unique nearest subgroup, with its exact order and sharp bounds.
For any K of order n, |T △ K| = 2 |T ∖ K|. -/
theorem repair (i : Fin m) (small : 9*loss (F.factors i) < n^2) :
    let T := F.factors i
    let H := high T
    let t := (T \ H).card
    0 ∈ H ∧ diffClosed (H : Set G) ∧ H.card = n ∧
    (∀ K : Finset G, diffClosed (K : Set G) → K.card = n → (T \ K).card ≤ t → H = K) ∧
    3*t*n ≤ loss T + 6*t^2 ∧ loss T + 2*t^2 ≤ 3*t*n ∧
    2*(t:ℝ)/n ≤ (1-Real.sqrt (1-8*((loss T:ℝ)/n^2)/3))/2 := by
  have sz := repair_size F i small
  have sm : 9*loss (F.factors i) < (F.factors i).card^2 := by simpa [F.size]
  have hc := high_closed _ sm
  have h := sharp _ _ hc (sz.trans (F.size i).symm) _ rfl
  have ht := few_outside _ sm
  rw [F.size] at h ht
  refine ⟨high_zero _,hc,sz,fun K hk sk => nearest _ K hk (sk.trans sz.symm) sm,
    h.1,h.2,normalize_bound _ _ _ ?_ ?_ ?_⟩
  · exact_mod_cast (show 0 < n by have := F.nontrivial_n; omega)
  · exact_mod_cast ht
  · exact_mod_cast h.1
end EPDF
