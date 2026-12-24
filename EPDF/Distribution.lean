import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import EPDF.Counting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Int.Cast.Lemmas

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

def D (i : Fin m) := diffCount (F.factors i) (F.factors i)
def total (g : G) := ∑ i, D F i g

theorem total_nonzero {g : G} (hg : g ≠ 0) :
    total F g = internalCount F g + hit (support F) g + hit (support F) g := by
  simp only [total,D,remove_origins F _ _ hg,sum_add_distrib,hits F hg,internalCount, if_neg hg]

theorem isolated {g : G} (hg : g ≠ 0) {i : Fin m} (hi : 0 < D F i g) :
    total F g = D F i g ∧ (g ∈ support F ↔ g ∈ F.factors i) := by
  have aux (j : Fin m) (hj : 0 < D F j g) : i = j := by
    by_contra h
    exact hg (exact_implies_supportDisjoint (F.pair_exact i j h) g
      (count_pos.mp hi) (count_pos.mp hj))
  constructor
  · exact sum_eq_single i (fun j _ hji => Nat.eq_zero_of_not_pos fun h => hji (aux j h).symm)
      (fun h => (h (mem_univ i)).elim)
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    have hj' := (mem_erase.mp hj).2
    rw [aux j (count_pos.mpr ⟨0,F.zero_mem j,g,hj',sub_zero _⟩)]
    exact hj'
  · exact fun h => mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hg,h⟩⟩

theorem closed_dpdf (hc : ∀ i, diffClosed (F.factors i : Set G)) : IsDPDF F := by
  refine ⟨n-2,0,fun g hg => ?_⟩
  have hd (i : Fin m) : D F i g = n * hit (F.factors i) g := by
    rw [D,count_sum]
    have eq (x : G) (hx : x ∈ F.factors i) : g+x ∈ F.factors i ↔ g ∈ F.factors i :=
      ⟨fun h => by simpa using hc i _ h _ hx,
       fun h => by simpa using hc i _ h _ (F.symm i _ hx)⟩
    calc
      _ = ∑ _x ∈ F.factors i, hit (F.factors i) g := sum_congr rfl (fun x hx => by simp [hit,eq x hx])
      _ = _ := by simp [F.size]
  have h := total_nonzero F hg
  simp only [total,hd,← mul_sum,hits F hg] at h
  split_ifs with hs <;> simp [hit,hs] at h <;> omega

theorem weighted (A B : Finset G) {R : Type*} [CommRing R] (f : G → R) :
    ∑ g, (diffCount A B g : R) * f g = ∑ x ∈ A, ∑ y ∈ B, f (y-x) := by
  rw [← sum_product' A B (fun x y => f (y-x)), ← sum_fiberwise _ (fun p : G × G => p.2-p.1)]
  exact sum_congr rfl fun g _ => by
    simp only [diffCount, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => congrArg f (mem_filter.mp hp).2.symm

omit [AddCommGroup G] in
theorem sum_hit (A : Finset G) {R : Type*} [CommRing R] (f : G → R) :
    ∑ g, (hit A g : R) * f g = ∑ g ∈ A, f g := by
  simp [hit,ite_mul]

/-- Work with the unpunctured multiplicity to keep the origin explicit. -/
theorem distribution {α b : ℕ}
    (hd : ∀ g : G, g ≠ 0 → internalCount F g = if g ∈ support F then α else b) (g : G) :
    (total F g : ℤ) = b + ((α:ℤ)+2-b) * ∑ i, (hit (F.factors i) g : ℤ)
      + (if g = 0 then (m:ℤ)*n-b-(α+2-(b:ℤ))*m else 0) := by
  by_cases hg : g = 0
  · subst g
    simp [total,D,count_sum,F.size,hit,F.zero_mem]
  · rw [total_nonzero F hg, hd g hg, ← Nat.cast_sum, hits F hg]
    by_cases h : g ∈ support F <;> simp [hit,h,hg]; ring

theorem balance {α b : ℕ}
    (hd : ∀ g : G, g ≠ 0 → internalCount F g = if g ∈ support F then α else b) :
    (m:ℤ)*n-b-(α+2-(b:ℤ))*m = (b:ℤ)*n := by
  have h := congrArg (fun f : G → ℤ => ∑ g, f g) (funext (distribution F hd))
  have h1 (i : Fin m) : ∑ g, (D F i g : ℤ) = (n:ℤ)*n := by
    simpa [D,F.size] using weighted (F.factors i) (F.factors i) (fun _ => (1:ℤ))
  have h2 (i : Fin m) : ∑ g, (hit (F.factors i) g : ℤ) = n := by
    simpa [F.size] using sum_hit (F.factors i) (fun _ => (1:ℤ))
  simp only [total,Nat.cast_sum,sum_add_distrib,← mul_sum] at h
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun g i => (hit (F.factors i) g : ℤ))] at h
  simp [h1,h2,F.group_size] at h
  apply mul_left_cancel₀ (show (n:ℤ)-1 ≠ 0 by have := F.nontrivial_n; omega)
  linear_combination h

/-- Sum D_i over a translate of T_j. Exactness evaluates each inner sum. -/
theorem translate_sum {i j : Fin m} (hij : j ≠ i) (g : G) :
    ∑ x ∈ F.factors j, D F i (g+x) = n := by
  simp only [D,count_sum]
  rw [sum_comm]
  have h (y : G) := exact_count (F.pair_exact j i hij) (g+y)
  simp only [count_sum] at h
  calc
    _ = ∑ _y ∈ F.factors i, 1 := sum_congr rfl fun y _ => by
      simpa only [add_right_comm g y] using h y
    _ = n := by simp [F.size]

theorem obstruction {α b : ℕ}
    (hd : ∀ g : G, g ≠ 0 → internalCount F g = if g ∈ support F then α else b)
    {i : Fin m} (hnc : ¬ diffClosed (F.factors i : Set G)) :
    ∃ g : G, g ≠ 0 ∧ g ∉ support F ∧ 0 < b ∧
      ∃ r : ℤ, 1 < r ∧ (m:ℤ)*r=n+1 ∧ (α:ℤ)+2-b=n-b*r := by
  unfold diffClosed at hnc
  push Not at hnc
  obtain ⟨y,hy,x,hx,hg⟩ := hnc
  let g := y-x
  have ng : g ∉ F.factors i := hg
  have gz : g ≠ 0 := fun h => ng (h.symm ▸ F.zero_mem i)
  have dg : 0 < D F i g := count_pos.mpr ⟨x,hx,y,hy,rfl⟩
  obtain ⟨tg,sg⟩ := isolated F gz dg
  have gu := mt sg.mp ng
  rw [total_nonzero F gz,hd g gz] at tg
  simp [hit,gu] at tg
  have bp : 0 < b := tg.symm ▸ dg
  refine ⟨g,gz,gu,bp,?_⟩
  have hm := F.nontrivial_m
  obtain ⟨j,hji⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp_all⟩
    · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he.symm)⟩
  have nz (z : G) (hz : z ∈ F.factors j) : g+z ≠ 0 := by
    intro h
    have hj : g ∈ F.factors j := (eq_neg_of_add_eq_zero_left h).symm ▸ F.symm j z hz
    exact gu (mem_biUnion.mpr ⟨j,mem_univ _,mem_erase.mpr ⟨gz,hj⟩⟩)
  let c (z : G) := if g+z ∉ F.factors i ∧ 0 < D F i (g+z) then 1 else 0
  have localEq (z : G) (hz : z ∈ F.factors j) :
      D F i (g+z) = (α+2)*hit (F.factors i) (g+z) + b*c z := by
    by_cases p : 0 < D F i (g+z)
    · obtain ⟨t,s⟩ := isolated F (nz z hz) p
      rw [← t,total_nonzero F (nz z hz),hd _ (nz z hz)]
      by_cases h : g+z ∈ F.factors i <;> simp [hit,s,h,c,p]
    · have h : g+z ∉ F.factors i := fun hz' =>
        p (count_pos.mpr ⟨0,F.zero_mem i,_,hz',sub_zero _⟩)
      simp [hit,h,c,Nat.eq_zero_of_not_pos p]
  let k := ∑ z ∈ F.factors j, c z
  have kp : 0 < k := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,F.zero_mem j,by simp [c,ng,dg]⟩
  have he := sum_congr (s₁ := F.factors j) rfl localEq
  rw [translate_sum F hji, sum_add_distrib, ← mul_sum, ← mul_sum] at he
  have lone : ∑ z ∈ F.factors j, hit (F.factors i) (g+z) = 1 := by
    simpa [hit,count_sum] using exact_count (F.pair_exact j i hji) g
  rw [lone,mul_one] at he
  have e : (n:ℤ) = α+2+(b:ℤ)*k := by exact_mod_cast he
  refine ⟨k+1,by omega,?_,by linear_combination -e⟩
  apply mul_left_cancel₀ (show (b:ℤ) ≠ 0 by omega)
  linear_combination balance F hd - (m:ℤ)*e

end EPDF
