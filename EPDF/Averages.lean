import EPDF.Distance
import EPDF.Dichotomy

namespace EPDF.Critical
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) {a b ε : ℝ}

noncomputable def candidates (T : Finset G) :=
  univ.filter fun H : Finset G => H.card=T.card ∧ diffClosed (H : Set G)
noncomputable def best (T : Finset G) := (candidates T).sup fun H => (T ∩ H).card
noncomputable def overlap := (∑ i, (best (F.factors i):ℝ)) / ((m:ℝ)*n)
noncomputable def leak := (∑ i, (loss (F.factors i):ℝ)) / ((m:ℝ)*n^2)
noncomputable def distance := 2*(1-overlap F)

lemma best_le (T : Finset G) : best T ≤ T.card :=
  Finset.sup_le fun _ _ => card_le_card inter_subset_left

lemma loss_bounds (i : Fin m) :
    (n - (best (F.factors i):ℝ)) * n ≤ 9 * loss (F.factors i) := by
  let T := F.factors i
  have size : T.card=n := F.size _
  have l : n*n ≤ 9*loss T + best T*n := by
    by_cases h : 9*loss T < n^2
    · have sm : 9*loss T < T.card^2 := by rwa [size]
      have hh : high T ∈ candidates T := mem_filter.mpr ⟨mem_univ _,
        (repair_size F i h).trans size.symm, high_closed _ sm⟩
      have e : (T ∩ high T).card ≤ best T := le_sup (f := fun H => (T ∩ H).card) hh
      have p : (T \ high T).card * n ≤ 2*loss T := by
        unfold loss
        apply le_trans _ (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset
          (sdiff_subset (s := T) (t := high T))))
        rw [mul_sum,← smul_eq_mul,← sum_const]
        refine sum_le_sum fun x hx => ?_
        simp [high] at hx
        omega
      have j := card_sdiff_add_card_inter T (high T)
      rw [size] at j
      nlinarith [Nat.mul_le_mul_right n e,congrArg (fun z => z*n) j]
    · rw [sq] at h; omega
  have z : (n:ℝ)*n ≤ 9*loss T + (best T:ℝ)*n := by exact_mod_cast l
  change ((n:ℝ)-best T)*n ≤ 9*loss T
  linarith

theorem stable : 1-overlap F ≤ 9*leak F := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  have s := sum_le_sum (s := univ) fun i _ => loss_bounds F i
  rw [← sum_mul,sum_sub_distrib,← mul_sum] at s
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  unfold leak overlap
  field_simp
  nlinarith

theorem leakage_formula (hs : ∑ g ∈ support F, R F a b g = 0) :
    leak F = ((n:ℝ)-1)*(n-a)/n^2 := by
  have h (i : Fin m) :
      ∑ g ∈ blocks F i, R F a b g = ((n:ℝ)-1)*(n-a) - loss (F.factors i) := by
    have p (g : G) (hg : g ∈ blocks F i) :
        R F a b g = ((n:ℝ)-a)-(((F.factors i).card - D F i g:ℕ):ℝ) := by
      obtain ⟨nz,t⟩ := mem_erase.mp hg
      obtain ⟨e,s⟩ := isolated F nz (i := i) (count_pos.mpr ⟨0,F.zero_mem i,g,t,sub_zero _⟩)
      rw [R,if_neg nz,if_pos (s.mpr t),e,Nat.cast_sub (show D F i g ≤ (F.factors i).card from count_le _ _ g),F.size]
      ring
    have hn : 1 ≤ n := by have := F.nontrivial_n; omega
    rw [sum_congr rfl p,sum_sub_distrib,sum_const,block_size,nsmul_eq_mul,Nat.cast_sub hn,
      Nat.cast_one,loss,← sum_erase_add _ _ (F.zero_mem i)]
    simp [blocks,D,count_sum]
  rw [support,sum_biUnion (block_disjoint F)] at hs
  simp_rw [h] at hs
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  unfold leak
  rw [← sub_eq_zero.mp hs,mul_div_mul_left _ _ hm.ne']

noncomputable def deviation (a b : ℝ) (i : Fin m) := Real.sqrt (∑ g ∈ used F i, R F a b g ^ 2)

theorem deviation_sum (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2) :
    ∑ i, deviation F a b i ≤ m*(ε*n) := by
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
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (deviation F a b)
  have eq (i : Fin m) : deviation F a b i ^ 2 = ∑ g ∈ used F i, R F a b g ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [eq] at c
  apply le_of_sq_le_sq _ (by positivity)
  exact (c.trans (mul_le_mul_of_nonneg_left (e.trans hc) (by positivity))).trans_eq (by ring)

theorem max_bound (ha : 0 ≤ a) (center : ∑ g, R F a b g = 0)
    (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2) (i : Fin m) {g : G} (hg : g ≠ 0) :
    (D F i g:ℝ) ≤ a+Real.sqrt (n+2*ε*n^2)+deviation F a b i := by
  have dp : 0 ≤ deviation F a b i := Real.sqrt_nonneg _
  by_cases p : 0 < D F i g
  · have r : |R F a b g| ≤ deviation F a b i := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact single_le_sum (f := fun g => R F a b g ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ _,hg,p⟩)
    obtain ⟨eq,s⟩ := isolated F hg p
    have sr := Real.sqrt_nonneg ((n:ℝ)+2*ε*n^2)
    have e := (abs_le.mp r).2
    by_cases h : g ∈ F.factors i
    · simp [R,hg,eq,s,h] at e
      linarith
    simp [R,hg,eq,s,h] at e
    by_contra! bad
    have lb : Real.sqrt (n+2*ε*n^2) < b := by linarith
    have mul := mul_pos (sub_pos.mpr lb) (sub_pos.mpr (show Real.sqrt (n+2*ε*n^2) < D F i g by linarith))
    have h1 := mul_nonneg sr (sub_pos.mpr lb).le
    have h2 := mul_nonneg sr (sub_pos.mpr (show Real.sqrt (n+2*ε*n^2) < D F i g by linarith)).le
    nlinarith [exterior F ha center he hc i h,Real.sq_sqrt (show 0 ≤ (n:ℝ)+2*ε*n^2 by positivity)]
  · rw [Nat.eq_zero_of_not_pos p,Nat.cast_zero]; positivity

theorem sparse (ha : 0 ≤ a) (center : ∑ g, R F a b g = 0)
    (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2) :
    (overlap F)^2 ≤ (1+a+Real.sqrt (n+2*ε*n^2)+ε*n)/n := by
  let C := 1+a+Real.sqrt (n+2*ε*n^2)
  have h (i : Fin m) : (best (F.factors i):ℝ)^2 ≤ n*(C+deviation F a b i) := by
    have dp : 0 ≤ deviation F a b i := Real.sqrt_nonneg _
    by_cases h : (candidates (F.factors i)).Nonempty
    · obtain ⟨H,hH,e⟩ := exists_mem_eq_sup _ h (fun H => (F.factors i ∩ H).card)
      obtain ⟨size,cl⟩ := (mem_filter.mp hH).2
      rw [F.size] at size
      unfold best
      rw [e]
      have t := (mass (F.factors i) H cl).1
      have r : ((F.factors i ∩ H).card:ℝ)^2 ≤ ∑ g ∈ H, (D F i g:ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast t
      let v := a+Real.sqrt (n+2*ε*n^2)+deviation F a b i
      have s : ∑ g ∈ H, (D F i g:ℝ) ≤ ∑ g ∈ H, (v + if g=0 then (n:ℝ) else 0) := by
        apply sum_le_sum
        intro g _
        by_cases hg : g=0
        · have d : (D F i g:ℝ) ≤ n := by exact_mod_cast (count_le _ _ g).trans (F.size i).le
          rw [if_pos hg]; exact d.trans (le_add_of_nonneg_left (by unfold v; positivity))
        · rw [if_neg hg,add_zero]; exact max_bound F ha center he hc i hg
      rw [sum_add_distrib,sum_const,size,nsmul_eq_mul,sum_ite_eq'] at s
      refine r.trans (s.trans ?_)
      unfold v C
      split <;> nlinarith
    · have z := not_nonempty_iff_eq_empty.mp h
      simp only [best,z,sup_empty,Nat.bot_eq_zero,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]; unfold C; positivity
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => (best (F.factors i):ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at c
  have s := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have d := deviation_sum F he hc
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  unfold overlap
  field_simp
  have z := c.trans (mul_le_mul_of_nonneg_left
    (s.trans (mul_le_mul_of_nonneg_left (add_le_add_right d _) hn.le)) hm.le)
  unfold C at z
  rw [show (n:ℝ)*(1+n*2*ε)=n+2*ε*n^2 by ring]
  linarith only [z]
end EPDF.Critical
