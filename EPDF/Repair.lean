import EPDF.Correlation
import EPDF.Structure

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

omit [DecidableEq G] in
theorem size_exact (A B : Finset G) (h : exactDifference (A : Set G) B) :
    A.card*B.card=Fintype.card G := by
  let f : A × B → G := fun p => p.2.val - p.1.val
  have b : Function.Bijective f := by
    constructor
    · intro p q he
      obtain ⟨a,b⟩ := exact_implies_crossUnique h _ _ _ _
        p.1.property q.1.property p.2.property q.2.property he
      exact Prod.ext (Subtype.ext a) (Subtype.ext b)
    · intro g
      obtain ⟨p,⟨ha,hb,he⟩,_⟩ := h g
      exact ⟨(⟨_,ha⟩,⟨_,hb⟩),he⟩
  simpa using (Fintype.bijective_iff_injective_and_card f).mp b |>.2

omit [Fintype G] in
/-- A subgroup supported on internal differences with majority overlap
also tiles against each of the original complementary factors. -/
theorem replace_factor (T B H : Finset G) (ex : exactDifference (T : Set G) B)
    (hc : diffClosed (H : Set G)) (sub : (H : Set G) ⊆ diffSupport T)
    (maj : (T \ H).card < H.card) : exactDifference (H : Set G) B := by
  have hd : supportDisjoint (H : Set G) B := by
    rintro g ⟨x,hx,y,hy,rfl⟩ hg
    exact exact_implies_supportDisjoint ex _ (sub (hc y hy x hx)) hg
  intro g
  have rep : ∃ a ∈ H, ∃ b ∈ B, b-a=g := by
    by_contra no
    have e (z : G) : ∃ p : G × G, p.1 ∈ T ∧ p.2 ∈ B ∧ p.2 - p.1 = g+z :=
      (ex (g+z)).exists
    choose p hp using e
    have inj : Set.InjOn (fun z => (p z).1) (H : Set G) := by
      intro x hx y hy he
      change (p x).1 = (p y).1 at he
      have eq : (p y).2-(p x).2=y-x := by
        calc
          _ = ((p y).2-(p y).1) - ((p x).2-(p x).1) := by rw [he]; abel
          _ = _ := by rw [(hp y).2.2,(hp x).2.2]; abel
      exact (sub_eq_zero.mp (hd (y-x) ⟨x,hx,y,hy,rfl⟩
        ⟨_,(hp x).2.1,_,(hp y).2.1,eq⟩)).symm
    apply maj.not_ge
    refine card_le_card_of_injOn _ ?_ inj
    intro z hz
    refine mem_sdiff.mpr ⟨(hp z).1,fun hz' => no ⟨(p z).1+z,?_,_,(hp z).2.1,?_⟩⟩
    · have h0 := hc z hz z hz
      rw [sub_self] at h0
      simpa using hc _ hz' _ (hc _ h0 z hz)
    · rw [← sub_sub,(hp z).2.2,add_sub_cancel_right]
  obtain ⟨a,ha,b,hb,he⟩ := rep
  refine ⟨(a,b),⟨ha,hb,he⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  obtain ⟨e₁,e₂⟩ := (crossUnique_iff_supportDisjoint _ _).mpr hd x a y b hx ha hy hb
    (hxy.trans he.symm)
  exact Prod.ext e₁ e₂

theorem high_subset (T : Finset G) (h : 9*loss T < T.card^2) :
    (high T : Set G) ⊆ diffSupport T := by
  intro g hg
  have pos : 0 < T.card := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h
  simp [high] at hg
  exact count_pos.mp (by omega : 0 < diffCount T T g)

theorem repair_size (i : Fin m) (small : 9*loss (F.factors i) < n^2) :
    (high (F.factors i)).card = n := by
  have hm := F.nontrivial_m
  obtain ⟨j,hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp_all⟩
    · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he)⟩
  have small : 9*loss (F.factors i) < (F.factors i).card^2 := by simpa [F.size]
  have maj : (F.factors i \ high (F.factors i)).card < (high (F.factors i)).card := by
    have := few_outside _ small
    have := card_sdiff_add_card_inter (F.factors i) (high (F.factors i))
    have := card_le_card (inter_subset_right (s₁ := F.factors i) (s₂ := high (F.factors i)))
    omega
  have e := size_exact _ _ (replace_factor _ _ _ (F.pair_exact i j hij)
    (high_closed _ small) (high_subset _ small) maj)
  rw [F.size,F.group_size] at e
  exact Nat.eq_of_mul_eq_mul_right (by have := F.nontrivial_n; omega) e

theorem repair_pair {i j : Fin m} (hij : i ≠ j)
    (hi : 9*loss (F.factors i) < n^2) (hj : 9*loss (F.factors j) < n^2) :
    exactDifference (high (F.factors i) : Set G) (high (F.factors j)) := by
  apply (exact_iff_disjoint _ _ (by rw [repair_size F i hi,repair_size F j hj,F.group_size])).mpr
  have hi : 9*loss (F.factors i) < (F.factors i).card^2 := by simpa [F.size]
  have hj : 9*loss (F.factors j) < (F.factors j).card^2 := by simpa [F.size]
  rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,he⟩
  apply exact_implies_supportDisjoint (F.pair_exact i j hij) _ (high_subset _ hi (high_closed _ hi y hy x hx))
  rw [← he]
  exact high_subset _ hj (high_closed _ hj b hb a ha)
end EPDF
