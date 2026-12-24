import EPDF.Polarization

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) (a b : ℝ)

noncomputable def R (g : G) : ℝ :=
  if g = 0 then 0 else (total F g : ℝ) - (if g ∈ support F then a else b)
noncomputable def cost := ∑ g, (R F a b g)^2

theorem residual_eq {g : G} (hg : g ≠ 0) :
    R F a b g = (internalCount F g : ℝ) - (if g ∈ support F then a-2 else b) := by
  by_cases h : g ∈ support F <;> simp [R,hg,total_nonzero F hg,hit,h]; ring

theorem centered (h : ∑ g, R F a b g = 0) :
    (m:ℝ)*(n-a) = (n+1-(m:ℝ))*b := by
  have e (g : G) : R F a b g = (total F g : ℝ) -
      (b + (a-b)*(hit (support F) g : ℝ) + if g = 0 then (m:ℝ)*n-b else 0) := by
    by_cases hg : g = 0
    · subst g; simp [R,total,D,count_sum,F.size,hit,no_zero]
    · by_cases hs : g ∈ support F <;> simp [R,hit,hg,hs]
  have ht (i : Fin m) : ∑ g, (D F i g : ℝ) = (n:ℝ)*n := by
    simpa [D,F.size] using weighted (F.factors i) (F.factors i) (fun _ => (1:ℝ))
  have hs : ∑ g, (hit (support F) g : ℝ) = (m:ℝ)*(n-1) := by
    have hn : 1 ≤ n := by have := F.nontrivial_n; omega
    simpa [support_size,Nat.cast_sub hn] using sum_hit (support F) (fun _ => (1:ℝ))
  simp only [e,total,Nat.cast_sum,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  rw [sum_comm] at h
  simp [ht,hs,F.group_size] at h
  apply mul_left_cancel₀ (show (n:ℝ)-1 ≠ 0 by
    have : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
    linarith)
  linear_combination h

theorem translated (i : Fin m) {g : G} (hg : g ∉ F.factors i) :
    (m-1:ℝ)*n ≤ ((n:ℝ) - D F i g)*b + (a-b)*(m-1:ℝ) +
      ∑ z ∈ F.factors i, |R F a b (g+z)| := by
  let J := univ.erase i
  have p (z : G) (hz : z ∈ F.factors i) :
      (∑ j ∈ J, (D F j (g+z):ℝ)) ≤
      (1-(hit (F.factors i) (g+z):ℝ))*b +
      (a-b)*(∑ j ∈ J, (hit (F.factors j) (g+z):ℝ)) + |R F a b (g+z)| := by
    have nz : g+z ≠ 0 := fun h => hg ((eq_neg_of_add_eq_zero_left h).symm ▸ F.symm i z hz)
    unfold J
    rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),← Nat.cast_sum,
      ← Nat.cast_sum,hits F nz]
    change (total F (g+z):ℝ) - _ ≤ _
    by_cases hi : g+z ∈ F.factors i
    · obtain ⟨d,s⟩ := isolated F nz (i := i)
        (count_pos.mpr ⟨0,F.zero_mem i,_,hi,sub_zero _⟩)
      simp [d,hit,hi,s.mpr hi]
    have r := le_abs_self (R F a b (g+z))
    have dn : 0 ≤ (D F i (g+z):ℝ) := by positivity
    by_cases hs : g+z ∈ support F <;> simp [R,nz,hit,hi,hs] at r ⊢ <;> linarith
  have e := sum_le_sum p
  have hn : 1 ≤ m := by have := F.nontrivial_m; omega
  have h1 : (∑ z ∈ F.factors i, ∑ j ∈ J, (D F j (g+z):ℝ)) = (m-1:ℝ)*n := by
    rw [sum_comm]
    have aa (j : Fin m) (hj : j ∈ J) : ∑ z ∈ F.factors i, (D F j (g+z):ℝ) = n := by
      rw [← Nat.cast_sum,translate_sum F (mem_erase.mp hj).1.symm]
    rw [sum_congr rfl aa]
    simp [J,Nat.cast_sub hn]
  have h2 : (∑ z ∈ F.factors i, ∑ j ∈ J, (hit (F.factors j) (g+z):ℝ)) = (m-1:ℝ) := by
    rw [sum_comm]
    have aa (j : Fin m) (hj : j ∈ J) : ∑ z ∈ F.factors i, (hit (F.factors j) (g+z):ℝ) = 1 := by
      rw [← Nat.cast_sum]
      have t := exact_count (F.pair_exact i j (mem_erase.mp hj).1.symm) g
      rw [count_sum] at t
      exact_mod_cast t
    rw [sum_congr rfl aa]
    simp [J,Nat.cast_sub hn]
  have h3 : ∑ z ∈ F.factors i, (hit (F.factors i) (g+z):ℝ) = D F i g := by
    rw [← Nat.cast_sum,D,count_sum]; rfl
  rw [h1,sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,h2,sum_sub_distrib,h3] at e
  simpa [F.size] using e

theorem shift_bound (i : Fin m) (g : G) :
    (∑ z ∈ F.factors i, |R F a b (g+z)|)^2 ≤ n * cost F a b := by
  have e := sum_mul_sq_le_sq_mul_sq (F.factors i) (fun _ => (1:ℝ)) (fun z => |R F a b (g+z)|)
  simp [F.size,sq_abs] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have s := sum_le_univ_sum_of_nonneg (s := (F.factors i).image (g+·))
    (fun x => sq_nonneg (R F a b x))
  rw [sum_image (fun _ _ _ _ h => add_left_cancel h)] at s
  exact s

def used (i : Fin m) := univ.filter (fun g => g ≠ 0 ∧ 0 < D F i g)

theorem select {ε : ℝ} (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2) :
    ∃ i, ∀ g ∈ used F i, |R F a b g| ≤ ε*n := by
  have d : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (used F) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨nz,p⟩ := (mem_filter.mp hx).2
    exact nz (exact_implies_supportDisjoint (F.pair_exact _ _ hij) _
      (count_pos.mp p) (count_pos.mp (mem_filter.mp hy).2.2))
  have e := sum_le_univ_sum_of_nonneg (s := univ.biUnion (used F))
    (fun x => sq_nonneg (R F a b x))
  rw [sum_biUnion d] at e
  have hm := F.nontrivial_m
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (s := univ) (g := fun _ : Fin m => (ε*n)^2)
    ⟨⟨0,by omega⟩,mem_univ _⟩ (e.trans (by simpa [cost] using hc))
  refine ⟨i,fun g hg => ?_⟩
  have f := (single_le_sum (f := fun x => (R F a b x)^2) (fun x _ => sq_nonneg _) hg).trans hi
  exact le_of_sq_le_sq (by rw [sq_abs]; exact f) (by positivity)
end EPDF.Critical
