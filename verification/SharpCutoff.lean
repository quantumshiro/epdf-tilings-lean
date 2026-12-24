import TilingGap
import EPDF.Averages
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace EPDF.TilingGap
open Finset Critical
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

theorem local_bound (i : Fin m) :
    2*(n - (best (F.factors i):ℝ)) * n ≤ 9 * loss (F.factors i) := by
  let T := F.factors i
  have sz : T.card=n := F.size _
  have l : 2*(n*n) ≤ 9*loss T + 2*(best T*n) := by
    by_cases h : 9*loss T < 2*n^2
    · have hh : high T ∈ candidates T := mem_filter.mpr ⟨mem_univ _,
        (size F i h).1.trans sz.symm, closed F i h⟩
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
      rw [sz] at j
      nlinarith [Nat.mul_le_mul_right n e,congrArg (fun z => z*n) j]
    · rw [sq] at h; omega
  have z : 2*((n:ℝ)*n) ≤ 9*loss T + 2*((best T:ℝ)*n) := by exact_mod_cast l
  change 2*((n:ℝ)-best T)*n ≤ 9*loss T
  linarith

theorem average_bound : distance F ≤ 9*leak F := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  have s := sum_le_sum (s := univ) fun i _ => local_bound F i
  rw [← sum_mul,← mul_sum,sum_sub_distrib,← mul_sum] at s
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  unfold distance leak overlap
  field_simp
  nlinarith

private def T81 : Finset (ZMod 81) := {0,1,80,26,27,28,53,54,55}
private def B81 : Finset (ZMod 81) := {0,3,6,9,12,78,75,72,69}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem nonsubgroup_endpoint :
    ∃ T B : Finset (ZMod 81), T.card = 9 ∧ B.card = 9 ∧ 0 ∈ T ∧ 0 ∈ B ∧
      symmetric (T : Set (ZMod 81)) ∧ symmetric (B : Set (ZMod 81)) ∧
      exactDifference (T : Set (ZMod 81)) B ∧ 9*loss T = 2*T.card^2 ∧
      ¬ diffClosed (high T : Set (ZMod 81)) ∧
      ∀ H : AddSubgroup (ZMod 81), ¬ exactDifference (T : Set (ZMod 81)) H := by
  have sz : T81.card = 9 := by decide
  have z : 0 ∈ T81 := by decide
  refine ⟨T81,B81,sz,by decide,z,by decide,?_,?_,?_,?_,?_,?_⟩
  · exact (by decide : ∀ i ∈ T81, -i ∈ T81)
  · exact (by decide : ∀ i ∈ B81, -i ∈ B81)
  · apply (exact_iff_disjoint _ _ (by rw [ZMod.card]; decide)).mpr
    rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,he⟩
    have ht : ∀ i ∈ T81, ∀ j ∈ T81, (j-i).val % 3 = 0 → (j-i).val % 27 = 0 := by decide
    have hb81 : ∀ i ∈ B81, ∀ j ∈ B81, (j-i).val % 3 = 0 ∧ ((j-i).val % 27 = 0 → j-i=0) := by decide
    have h := hb81 _ ha _ hb
    rw [he] at h
    exact h.2 (ht _ hx _ hy h.1)
  · rw [loss_eq]; decide
  · intro cl
    have a : 1 ∈ high T81 := mem_filter.mpr ⟨mem_univ _,by decide⟩
    have b : 80 ∈ high T81 := mem_filter.mpr ⟨mem_univ _,by decide⟩
    have h := (mem_filter.mp (cl 1 a 80 b)).2
    exact (by decide : ¬ T81.card ≤ 2*diffCount T81 T81 (1-80)) h
  · intro H ex
    classical
    let := Fintype.ofFinite H
    have s := size_exact T81 (Set.toFinset (H : Set (ZMod 81))) (by simpa using ex)
    rw [sz,ZMod.card,Set.toFinset_card] at s
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G := H) 3 (by have eq : Fintype.card H = 9 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) s; rw [eq]; decide)
    have x3 : (3:ℕ) • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
    have hxT := (by decide : ∀ a : ZMod 81, (3:ℕ) • a = 0 → a ∈ T81) x.val
      (congrArg Subtype.val x3)
    have v := exact_implies_supportDisjoint ex x.val
      ⟨0,z,_,hxT,sub_zero _⟩ ⟨0,H.zero_mem,_,x.property,sub_zero _⟩
    have zz : x = 0 := Subtype.ext v
    simp [zz] at hx

private lemma best_of_torsion (T K : Finset G) (sz : K.card = T.card)
    (cl : ∀ x ∈ K, ∀ y ∈ K, x-y ∈ K) (tors : ∀ x : G, T.card • x = 0 → x ∈ K) :
    best T = (T ∩ K).card := by
  apply le_antisymm
  · apply Finset.sup_le
    intro H hh
    obtain ⟨s,c⟩ := (mem_filter.mp hh).2
    apply card_le_card
    intro x hx
    obtain ⟨xt,xh⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨xt, tors x ?_⟩
    let S := subgroupOfDiffClosed (H : Set G) (by simpa using c x xh x xh) c
    have szS : Fintype.card S = T.card := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card ↥H = _
      rw [Nat.card_eq_fintype_card]
      simpa using s
    have h : Fintype.card S • (⟨x,xh⟩ : S) = 0 := card_nsmul_eq_zero
    rw [szS] at h
    exact congrArg Subtype.val h
  · exact le_sup (f := fun H => (T ∩ H).card) (s := candidates T)
      (b := K) (mem_filter.mpr ⟨mem_univ _,sz,cl⟩)

set_option maxRecDepth 8192 in
theorem endpoint_distances :
    let d := fun n k : ℝ => 2*(n-k)/n
    d 3 (best ({0,1,8} : Finset (ZMod 9))) = 4/3 ∧
    d 9 (best T81) = 4/3 ∧ (1-Real.sqrt (1-8*(2/9)/3))/2 < 4/3 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have b : best ({0,1,8} : Finset (ZMod 9)) = 1 :=
      (best_of_torsion _ {0,3,6} (by decide) (by decide) (by decide)).trans (by decide)
    rw [b]; norm_num
  · have b : best T81 = 3 :=
      (best_of_torsion T81 {0,9,18,27,36,45,54,63,72}
        (by decide) (by decide) (by decide)).trans (by decide)
    rw [b]; norm_num
  · linarith [Real.sqrt_nonneg (1-8*(2/9)/3)]

#print axioms local_bound
#print axioms average_bound
#print axioms nonsubgroup_endpoint
#print axioms endpoint_distances
end EPDF.TilingGap
