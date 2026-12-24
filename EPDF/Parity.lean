import EPDF.LeastSquares
namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

def regular := AMD.outside F \ (support F).image (fun x => x+x)
theorem regular_size (big : 8*m^2 ≤ n) : n^2 ≤ 2*(regular F).card := by
  have h := card_le_card (show AMD.outside F ⊆ regular F ∪ (support F).image (fun x => x+x)
    from fun g hg => by by_cases e : g ∈ (support F).image (fun x => x+x) <;> simp [regular,hg,e])
  have s := h.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [AMD.outside_card,support_size] at s
  have hn := F.nontrivial_n
  have hm := F.nontrivial_m
  have small : 4*m ≤ n := by nlinarith
  have r : (n-1)*(n+1-m)+m*(n-1)=(n-1)*(n+1) := by
    rw [mul_comm m,← mul_add,Nat.sub_add_cancel (by omega)]
  have t : (n-1)*(n+1)+1=n^2 := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (n+1) (show 1≤n by omega)
    have hy : 1 ≤ n^2 := by nlinarith
    rw [mul_add,mul_one,← sq]; omega
  have u : 4*(m*(n-1))+2 ≤ n^2 := by
    nlinarith [Nat.mul_le_mul_right (n-1) small,Nat.sub_add_cancel (show 1≤n by omega),
      congrArg (fun a => n*a) (Nat.sub_add_cancel (show 1≤n by omega))]
  omega

theorem regular_even (g : G) (hg : g ∈ regular F) : Even (total F g) := by
  have nz : g ≠ 0 := by
    have h := (mem_sdiff.mp hg).1; simp [AMD.outside] at h; exact h.1
  unfold total
  apply even_sum
  intro i _
  let A := (F.factors i).filter fun x => g+x ∈ F.factors i
  let f (x : G) := -(g+x)
  let r := Fintype.equivFin G
  have cl (x) (hx : x ∈ A) : f x ∈ A := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨F.symm i _ b,by rw [show g+f x= -x by unfold f; abel]; exact F.symm i _ a⟩
  have inv (x) : f (f x)=x := by unfold f; abel
  have ne (x) (hx : x ∈ A) : r x ≠ r (f x) := by
    intro e
    have w : -(g+x)=x := (r.injective e).symm
    have a : -x + -x=g := by nth_rw 1 [← w]; abel
    have p : -x ≠ 0 := by intro t; rw [t,zero_add] at a; exact nz a.symm
    exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨-x,mem_biUnion.mpr
      ⟨i,mem_univ _,mem_erase.mpr ⟨p,F.symm i _ (mem_filter.mp hx).1⟩⟩,a⟩)
  let w (x : G) := if r x < r (f x) then 1 else 0
  have p (x) (hx : x ∈ A) : w x + w (f x) = 1 := by
    have := ne x hx
    simp only [w,inv]; split_ifs <;> omega
  have e := sum_congr rfl p
  have t : ∑ x ∈ A, w (f x) = ∑ x ∈ A, w x :=
    sum_bij' (fun x _ => f x) (fun x _ => f x) cl cl (fun x _ => inv x) (fun x _ => inv x) (fun _ _ => rfl)
  rw [sum_add_distrib,t,sum_const,smul_eq_mul,mul_one] at e
  rw [D,count_sum,← card_filter]
  exact ⟨_,e.symm⟩
end EPDF.Critical
