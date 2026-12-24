import EPDF.Rigidity
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

omit [DecidableEq G] in
theorem exact_iff_disjoint (A B : Finset G) (hc : A.card * B.card = Fintype.card G) :
    exactDifference (A : Set G) B ↔ supportDisjoint (A : Set G) B := by
  refine ⟨exact_implies_supportDisjoint,fun hd => ?_⟩
  let f : A × B → G := fun p => p.2.val - p.1.val
  have hu := (crossUnique_iff_supportDisjoint _ _).mpr hd
  have h : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simpa using hc⟩
    intro p q he
    obtain ⟨a,b⟩ := hu _ _ _ _ p.1.property q.1.property p.2.property q.2.property he
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  intro g
  obtain ⟨p,rfl⟩ := h.2 g
  refine ⟨(p.1,p.2),⟨p.1.property,p.2.property,rfl⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,he⟩
  exact Prod.ext (hu _ _ _ _ hx p.1.property hy p.2.property he).1
    (hu _ _ _ _ hx p.1.property hy p.2.property he).2

theorem block_size (i : Fin m) : (blocks F i).card = n-1 := by
  rw [blocks,card_erase_of_mem (F.zero_mem i),F.size]

theorem block_disjoint : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (blocks F) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hi hj
  exact (mem_erase.mp hi).1 (exact_inter_only_zero (F.zero_mem i) (F.zero_mem j)
    (F.pair_exact i j h) (mem_erase.mp hi).2 (mem_erase.mp hj).2)

theorem support_size : (support F).card = m*(n-1) := by
  rw [support,card_biUnion (block_disjoint F)]
  simp [block_size]

theorem no_zero : 0 ∉ support F := by simp [support,blocks]

include F in
theorem bound : m ≤ n+1 := by
  have hh := F.nontrivial_n
  have h := card_le_card (show support F ⊆ univ.erase 0 from
    fun _ hg => mem_erase.mpr ⟨fun (he : _ = (0:G)) => no_zero F (he ▸ hg),mem_univ _⟩)
  rw [support_size,card_erase_of_mem (mem_univ _),card_univ,F.group_size] at h
  apply le_of_mul_le_mul_right _ (show 0 < n-1 by omega)
  rw [Nat.mul_sub (n+1), Nat.mul_one,add_mul,one_mul]; omega

theorem generates : AddSubgroup.closure (support F : Set G) = ⊤ := by
  have hm := F.nontrivial_m
  have h (i : Fin m) (x : G) (hx : x ∈ F.factors i) :
      x ∈ AddSubgroup.closure (support F : Set G) := by
    by_cases e : x = 0
    · rw [e]; exact zero_mem _
    exact AddSubgroup.subset_closure (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨e,hx⟩⟩)
  apply top_unique
  intro g _
  obtain ⟨p,⟨hx,hy,hg⟩,_⟩ := F.pair_exact ⟨0,by omega⟩ ⟨1,by omega⟩
    (fun he => Nat.zero_ne_one (congrArg Fin.val he)) g
  rw [← hg]
  exact sub_mem (h _ _ hy) (h _ _ hx)

theorem boundary (h : m=n+1) : ∀ i, diffClosed (F.factors i : Set G) := by
  have hs : support F = univ.erase 0 := by
    apply eq_of_subset_of_card_le (fun x hx => mem_erase.mpr
      ⟨fun (he : _ = (0:G)) => no_zero F (he ▸ hx),mem_univ _⟩)
    rw [support_size,card_erase_of_mem (mem_univ _),card_univ,F.group_size,h,
      Nat.mul_sub, Nat.mul_one,add_mul,one_mul]
    omega
  intro i x hx y hy
  by_cases e : x-y=0
  · rw [e]; exact F.zero_mem i
  exact (isolated F e (i := i) (count_pos.mpr ⟨y,hy,x,hx,rfl⟩)).2.mp
    (by rw [hs]; exact mem_erase.mpr ⟨e,mem_univ _⟩)

theorem pds_count {g : G} (hg : g ≠ 0) :
    diffCount (support F) (support F) g = internalCount F g + externalCount F g := by
  have h (A : Finset G) : diffCount A (support F) g = ∑ j, diffCount A (blocks F j) g := by
    simp only [count_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases e : g+x = 0
    · simp [e,no_zero,blocks]
    · simpa [blocks,hit,e] using (hits F e).symm
  rw [internalCount, if_neg hg,externalCount,← sum_add_distrib]
  calc
    _ = ∑ i, diffCount (blocks F i) (support F) g := by
      simp only [count_sum]
      exact sum_biUnion (block_disjoint F)
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [h,← sum_erase_add _ _ (mem_univ i),add_comm]
      congr 1
      rw [← sum_erase_add _ (fun j => if i = j then 0 else diffCount (blocks F i) (blocks F j) g) (mem_univ i)]
      simp only [↓reduceIte,add_zero]
      exact sum_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1.symm).symm

def TwoLevel (S : Finset G) := ∃ a b : ℕ, ∀ g : G, g ≠ 0 →
  diffCount S S g = if g ∈ S then a else b

theorem pds_iff : TwoLevel (support F) ↔ ∀ i, diffClosed (F.factors i : Set G) := by
  rw [← rigidity F]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a-(m-1)*(m-2),b-m*(m-1),fun g hg => ?_⟩
    have e := h g hg
    rw [pds_count F hg,puncturing F g hg] at e
    split_ifs at * <;> omega
  · rintro ⟨a,b,h⟩
    refine ⟨a+(m-1)*(m-2),b+m*(m-1),fun g hg => ?_⟩
    rw [pds_count F hg,puncturing F g hg,h g hg]
    split_ifs <;> rfl

end EPDF
