import EPDF.PrimePlane
import EPDF.LeastSquares

namespace EPDF.Critical
open Finset Filter Topology
open scoped Classical

/-- Section 7.3. Even when the number of factors varies, only one
factor in a prime plane can contribute to the distance. -/
theorem plane_distance {p m : ℕ} [hp : Fact p.Prime]
    (F : ExactFamily (G := ZMod p × ZMod p) p m) :
    distance F ≤ 2 / (m : ℝ) ∧ 2 / (m : ℝ) ≤ 1 := by
  have hm : 2 ≤ m := F.nontrivial_m
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℝ) < m := by linarith
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨?_, (div_le_iff₀ mp).mpr (by simpa using hm')⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin m, ∀ j, j ≠ i → Plane.Straight (F.factors j) := by
    let i : Fin m := ⟨0, by omega⟩
    rcases hp.out.eq_two_or_odd with h | h
    · subst p
      exact ⟨i, fun j _ => (Plane.binary_plane F).2.2 j⟩
    rcases Plane.classification F (Nat.odd_iff.mpr h) with h | ⟨_,_,i,_,hi,_⟩
    · exact ⟨i, fun j _ => h.2.2 j⟩
    exact ⟨i,hi⟩
  have full (j : Fin m) (hj : j ∈ univ.erase i) : (best (F.factors j) : ℝ) = p := by
    have h : F.factors j ∈ candidates (F.factors j) :=
      mem_filter.mpr ⟨mem_univ _,rfl,(Plane.straight_iff F j).mp (hi j (mem_erase.mp hj).1)⟩
    have lo := le_sup (f := fun H => (F.factors j ∩ H).card) h
    rw [inter_self] at lo
    exact_mod_cast (le_antisymm (best_le _) lo).trans (F.size j)
  have s := sum_congr (s₁ := univ.erase i) rfl full
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at s
  unfold distance overlap
  rw [← add_sum_erase _ _ (mem_univ i),s]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) (best (F.factors i))]

/-- The second alternative in Theorem 3(i) is excluded on prime planes. -/
theorem plane_stability {P M : ℕ → ℕ} [∀ j, Fact (P j).Prime]
    (A : ∀ j, ExactFamily (G := ZMod (P j) × ZMod (P j)) (P j) (M j))
    (grow : Tendsto P atTop atTop)
    (lim : Tendsto (fun j => critical (A j)) atTop (𝓝 0)) :
    Tendsto (fun j => distance (A j)) atTop (𝓝 0) := by
  have h := (critical_dichotomy (V := fun j => ZMod (P j) × ZMod (P j)) A grow lim).2
  have he (j : ℕ) : min (distance (A j)) (2 - distance (A j)) = distance (A j) := by
    obtain ⟨hu,hv⟩ := plane_distance (A j)
    exact min_eq_left (by linarith)
  simpa only [he] using h

#print axioms plane_distance
#print axioms plane_stability
end EPDF.Critical
