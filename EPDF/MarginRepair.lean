import EPDF.Margin
namespace EPDF.Critical
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)
variable {a b t : ℝ}

theorem margin_distance (ht : 0<t) (gap : 3*t ≤ 2*a-n-b) {C : ℝ} (cp : 1 ≤ C)
    (good : ∀ i, 5*(bad F a b t i).card < n ∨ 5 ≤ C) :
    distance F * (m*n:ℝ) * t^2 ≤ 2*C*cost F a b := by
  have h (i) : (n:ℝ) - best (F.factors i) ≤ C*(bad F a b t i).card := by
    by_cases l : 5*(bad F a b t i).card < n
    · obtain ⟨H,s,cl,_,k⟩ := reconstruct F i ht gap l
      have hh : H ∈ candidates (F.factors i) := mem_filter.mpr ⟨mem_univ _,s.trans (F.size i).symm,cl⟩
      have e : ((F.factors i) ∩ H).card ≤ best (F.factors i) :=
        le_sup (f := fun K => (F.factors i ∩ K).card) hh
      have w : (n:ℝ) ≤ best (F.factors i) + ((bad F a b t i).card:ℝ) := by
        exact_mod_cast (k.trans (Nat.add_le_add_right e _))
      nlinarith [Nat.cast_nonneg (α:=ℝ) (bad F a b t i).card]
    have c := (good i).resolve_left l
    have w : (n:ℝ) ≤ 5*(bad F a b t i).card := by exact_mod_cast le_of_not_gt l
    nlinarith [Nat.cast_nonneg (α:=ℝ) (bad F a b t i).card,Nat.cast_nonneg (α:=ℝ) (best (F.factors i))]
  have e := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at e
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n; omega)
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  unfold distance overlap
  field_simp
  have w := mul_le_mul_of_nonneg_left (bad_cost F (a:=a) (b:=b) ht) (by linarith : 0 ≤ C)
  linear_combination w + t^2*e

theorem margin (gap : 0 < 2*a-n-b) :
    distance F * (m*n:ℝ) * (2*a-n-b)^2 ≤ 90*cost F a b ∧
    (45*cost F a b < (n:ℝ)*(2*a-n-b)^2 →
      distance F * (m*n:ℝ) * (2*a-n-b)^2 ≤ 18*cost F a b ∧
      ∃ U : ExactFamily (G:=G) n m, ∀ i, diffClosed (U.factors i : Set G) ∧
        n ≤ (F.factors i ∩ U.factors i).card + (bad F a b ((2*a-n-b)/3) i).card) := by
  let t := (2*a-n-b)/3
  have ht : 0<t := by unfold t;linarith
  have g : 3*t ≤ 2*a-n-b := by unfold t;linarith
  constructor
  · have r := margin_distance F ht g (C:=5) (by norm_num) (fun _ => Or.inr le_rfl)
    unfold t at r
    linear_combination 9*r
  intro sm
  have all (i) : 5*(bad F a b t i).card < n := by
    have l := single_le_sum (s:=univ) (f:=fun j => ((bad F a b t j).card:ℝ))
      (fun j _ => by positivity) (mem_univ i)
    have h := (mul_le_mul_of_nonneg_right l (sq_nonneg t)).trans (bad_cost F ht)
    have h' : 5*((bad F a b t i).card:ℝ) < n := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg (2*a-n-b))
      rw [show t^2 = (2*a-n-b)^2/9 by unfold t;ring] at h
      linarith
    exact_mod_cast h'
  constructor
  · have r := margin_distance F ht g le_rfl (fun i => Or.inl (all i))
    unfold t at r
    linear_combination 9*r
  choose H s cl sub near using fun i => reconstruct F i ht g (all i)
  have z (i) : 0 ∈ H i := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(H i).card by rw [s];have := F.nontrivial_n;omega)
    simpa using cl i x hx x hx
  let U : ExactFamily (G:=G) n m :=
    { factors := H
      size := s
      zero_mem := z
      symm := fun i x hx => by simpa using cl i 0 (z i) x hx
      group_size := F.group_size
      nontrivial_n := F.nontrivial_n
      nontrivial_m := F.nontrivial_m
      pair_exact := by
        intro i j ij
        apply (exact_iff_disjoint _ _ (by rw [s,s,F.group_size])).mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b',hb,e⟩
        exact exact_implies_supportDisjoint (F.pair_exact _ _ ij) _
          (sub i (cl i y hy x hx)) (sub j (e ▸ cl j b' hb a ha)) }
  exact ⟨U,fun i => ⟨cl i,near i⟩⟩
end EPDF.Critical
