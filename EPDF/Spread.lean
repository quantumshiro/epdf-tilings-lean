import EPDF.Packing
import Mathlib.GroupTheory.Perm.Cycle.Type
namespace EPDF.Pack
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

theorem spread (h : m=n+1) : support F = univ.erase 0 := by
  apply eq_of_subset_of_card_le (fun x hx => mem_erase.mpr
    ⟨fun (he : _ = (0:G)) => no_zero F (he ▸ hx),mem_univ _⟩)
  rw [support_size,card_erase_of_mem (mem_univ _),card_univ,F.group_size,h,
    Nat.mul_sub,Nat.mul_one,add_mul,one_mul]
  omega

include F in
theorem exponent (h : m=n+1) (p : ℕ) [hp : Fact p.Prime] (d : p ∣ n) :
    ∀ x : G, p • x = 0 := by
  have w (x : G) (ne : x ≠ 0) : ∃ i, x ∈ F.factors i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show x ∈ support F by simp [spread F h,ne])
    exact ⟨i,(mem_erase.mp hi).2⟩
  have sm (i) (x) (hx : x ∈ F.factors i) : p • x ∈ F.factors i :=
    (subgroupOfDiffClosed _ (F.zero_mem i) (boundary F h i)).nsmul_mem hx _
  have transfer (i j) (ij : i ≠ j) (x) (hx : x ∈ F.factors i) (ne : x ≠ 0)
      (kill : p • x = 0) (y) (hy : y ∈ F.factors j) : p • y = 0 := by
    have out : y-x ∉ F.factors j := by
      intro e
      have v : x ∈ F.factors j := by simpa using boundary F h j _ hy _ e
      exact ne (exact_inter_only_zero (F.zero_mem i) (F.zero_mem j) (F.pair_exact i j ij) hx v)
    obtain ⟨k,hk⟩ := w (y-x) (fun e => out (e.symm ▸ F.zero_mem j))
    have jk : j ≠ k := by rintro rfl;exact out hk
    have a := sm _ _ hk
    rw [smul_sub,kill,sub_zero] at a
    exact exact_inter_only_zero (F.zero_mem j) (F.zero_mem k) (F.pair_exact j k jk) (sm _ _ hy) a
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G:=G) p (by rw [F.group_size];exact dvd_mul_of_dvd_left d _)
  have nx : x ≠ 0 := fun e => hp.out.ne_one (by simpa [e] using hx.symm)
  have kill : p • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  obtain ⟨i,hi⟩ := w x nx
  have hm := F.nontrivial_m
  obtain ⟨j,ij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro r;have := congrArg Fin.val r;simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun r => e (congrArg Fin.val r)⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (blocks F j).card by rw [block_size];have := F.nontrivial_n;omega)
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  have ky := transfer i j ij x hi nx kill y hy
  intro z
  obtain ⟨⟨a,b⟩,⟨ha,hb,rfl⟩,_⟩ := F.pair_exact i j ij z
  simp only [smul_sub,transfer i j ij x hi nx kill b hb,transfer j i ij.symm y hy ny ky a ha,sub_self]
end EPDF.Pack
