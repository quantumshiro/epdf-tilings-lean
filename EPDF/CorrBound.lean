import EPDF.Translate
namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) (a b : ℝ)

theorem shifted (hb : 0 ≤ b) (i : Fin m) {g : G} (hg : g ∉ F.factors i) :
    (m-1:ℝ)*n ≤ ((n:ℝ) - D F i g)*b + (a-b)*(m-1:ℝ) +
      excess F (R F a b) i g := by
  let J := univ.erase i
  have p (z : G) (hz : z ∈ F.factors i) :
      (∑ j ∈ J, (D F j (g+z):ℝ)) ≤
      (1-(hit (F.factors i) (g+z):ℝ))*b +
      (a-b)*(∑ j ∈ J, (hit (F.factors j) (g+z):ℝ)) + (R F a b (g+z) - localPart F (R F a b) i (g+z)) := by
    have nz : g+z ≠ 0 := fun h => hg ((eq_neg_of_add_eq_zero_left h).symm ▸ F.symm i z hz)
    unfold J
    rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),← Nat.cast_sum,
      ← Nat.cast_sum,hits F nz]
    change (total F (g+z):ℝ) - _ ≤ _
    by_cases hi : g+z ∈ F.factors i
    · obtain ⟨d,s⟩ := isolated F nz (i := i)
        (count_pos.mpr ⟨0,F.zero_mem i,_,hi,sub_zero _⟩)
      have pos : 0 < D F i (g+z) := count_pos.mpr ⟨0,F.zero_mem i,_,hi,sub_zero _⟩
      simp [localPart,used,nz,pos,d,hit,hi,s.mpr hi]
    by_cases pos : 0 < D F i (g+z)
    · obtain ⟨d,s⟩ := isolated F nz pos
      simp [localPart,used,nz,pos,d,hit,hi,s,hb]
    have eq := Nat.eq_zero_of_not_pos pos
    by_cases hs : g+z ∈ support F <;> simp [localPart,used,nz,eq,R,hit,hi,hs]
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
  simpa [F.size,excess,tr,sum_sub_distrib] using e

theorem corr_lower (fit : Fit F a b) (hb : 0 ≤ b) :
    let c := ((n:ℝ)+1-m)/m
    (AMD.outside F).card * (b*max (b-c) 0)^2 ≤ 4*(n:ℝ)^2 * cost F a b := by
  intro c
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m;omega)
  have cp : 0 ≤ c := div_nonneg (sub_nonneg.mpr (by exact_mod_cast bound F)) mp.le
  have cb : c*b=n-a := by
    unfold c
    field_simp
    linear_combination -centered F a b fit.center
  let U := AMD.outside F
  let f := R F a b
  let w (g : G) := b*max ((total F g:ℝ)-c) 0
  have p (g) (hg : g ∈ U) : w g ^ 2 ≤ ∑ i, excess F f i g ^2 := by
    by_cases hh : (total F g:ℝ) ≤ c
    · simp only [w,max_eq_right (sub_nonpos.mpr hh),mul_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨i,hi⟩ : ∃ i, 0<D F i g := by
      by_contra! no
      have z : total F g=0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (no i)
      simp [z,cp] at hh
    simp [U,AMD.outside] at hg
    have out : g ∉ F.factors i := fun h =>
      hg.2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hg.1,h⟩⟩)
    refine le_trans ?_ (single_le_sum (f:=fun j => excess F f j g ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    apply pow_le_pow_left₀ (show 0 ≤ w g by unfold w;positivity)
    rw [show w g = b*((D F i g:ℝ)-c) by
      unfold w; rw [max_eq_left (by linarith),(isolated F hg.1 hi).1]]
    unfold f
    linarith [shifted F a b hb i out,centered F a b fit.center]
  have q := (sum_le_sum p).trans (sum_le_univ_sum_of_nonneg
    (fun g => sum_nonneg (s:=univ) fun i _ => sq_nonneg (excess F f i g)))
  rw [sum_comm (s:=univ) (t:=univ)] at q
  have v := q.trans (excess_total F f fit.center)
  have h : (U.card:ℝ)*(b*max (b-c) 0) ≤ ∑ g ∈ U, w g := by
    have z : ∑ g ∈ U, f g = 0 := by
      have k := fit.center
      rw [← sum_add_sum_compl (insert 0 (support F)),sum_insert (no_zero F),fit.support_zero] at k
      simpa [U,f,AMD.outside,R] using k
    rcases le_total b c with e|e
    · rw [max_eq_right (sub_nonpos.mpr e),mul_zero,mul_zero]
      exact sum_nonneg fun _ _ => by unfold w;positivity
    rw [max_eq_left (sub_nonneg.mpr e)]
    have r (g) (hg : g ∈ U) : b*(b-c) + b*f g ≤ w g := by
      simp [U,AMD.outside] at hg
      simp only [f,R,if_neg hg.1,if_neg hg.2,w]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ((total F g:ℝ)-c) 0) hb]
    simpa [sum_add_distrib,← mul_sum,z] using sum_le_sum r
  have u := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  by_cases e : U.card=0
  · change (U.card:ℝ)*_ ≤ _
    rw [e,Nat.cast_zero,zero_mul];unfold cost;positivity
  apply le_of_mul_le_mul_left _ (show 0 < (U.card:ℝ) by exact_mod_cast Nat.pos_of_ne_zero e)
  rw [← mul_assoc,← sq,← mul_pow]
  exact ((pow_le_pow_left₀ (by positivity) h 2).trans u).trans
    (mul_le_mul_of_nonneg_left v (by positivity))

theorem large_family (fit : Fit F a b) (hb : 0 ≤ b) :
    (m:ℝ)^2*leak F ≤ 2*(n+1:ℝ) ∨ (m:ℝ)^3*leak F ^4 ≤ 16*(n:ℝ)^2*error F a b := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m;omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n;omega)
  have lp := (ranges F fit).1
  have lb := leak_le F fit hb
  let c := ((n:ℝ)+1-m)/m
  by_cases e : b ≤ 2*c
  · left
    unfold c at e
    field_simp at e
    nlinarith
  right
  have id : ((AMD.outside F).card:ℝ)*b = (m:ℝ)*n^2*leak F := by
    rw [AMD.outside_card,Nat.cast_mul,Nat.cast_sub (by have := F.nontrivial_n;omega),
      Nat.cast_sub (bound F),Nat.cast_one,Nat.cast_add,Nat.cast_one,leakage_formula F fit.support_zero]
    field_simp
    linear_combination -((n:ℝ)-1)*centered F a b fit.center
  have w : b/2 ≤ max (b-c) 0 := le_max_of_le_left (by linarith)
  have q := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w hb) 2)
      (Nat.cast_nonneg (α:=ℝ) (AMD.outside F).card)).trans (corr_lower F a b fit hb)
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg mp.le lp) lb 3)
    (show (0:ℝ) ≤ m*(n:ℝ)^2*leak F by positivity)
  rw [error]
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(n:ℝ)^2 by positivity)
  linear_combination 4*q - b^3*id + l
end EPDF.Critical
