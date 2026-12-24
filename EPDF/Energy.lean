import EPDF.Structure

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem mass_diff (A B : Finset G) : ∑ g, diffCount A B g = A.card * B.card := by
  have h : ∑ g, (diffCount A B g:ℤ) = (A.card:ℤ)*B.card := by
    simpa using weighted A B (fun _ => (1:ℤ))
  rw [← Nat.cast_sum] at h
  exact_mod_cast h

theorem cross_energy (A B : Finset G) :
    ∑ g, (diffCount A B g)^2 = ∑ g, diffCount A A g * diffCount B B g := by
  have h : ∑ g, (diffCount A B g:ℤ)^2 = ∑ g, (diffCount A A g:ℤ)*diffCount B B g := by
    simp_rw [sq]
    rw [weighted A B (fun g => (diffCount A B g:ℤ)),weighted A A (fun g => (diffCount B B g:ℤ))]
    refine sum_congr rfl fun x _ => ?_
    simp only [count_sum,Nat.cast_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      rw [show z-x+y=y-x+z by abel]
  exact_mod_cast h

theorem correlation_lower (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) :
    ∃ g : G, g ≠ 0 ∧ (∑ h, diffCount A A h * diffCount B B h) ≤
      diffCount A B g * (A.card*B.card) := by
  obtain ⟨g,_,mx⟩ := exists_max_image univ (diffCount A B) univ_nonempty
  have pos : 0 < diffCount A B g := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact (count_pos.mpr ⟨x,hx,y,hy,rfl⟩).trans_le (mx (y-x) (mem_univ _))
  refine ⟨g,?_,?_⟩
  · intro h
    subst g
    obtain ⟨x,hx,y,hy,e⟩ := count_pos.mp pos
    exact disjoint_left.mp hd hx (sub_eq_zero.mp e ▸ hy)
  rw [← cross_energy,← mass_diff, mul_sum]
  exact sum_le_sum fun x hx => by rw [sq]; exact Nat.mul_le_mul_right _ (mx x hx)

omit [Fintype G] in
theorem pair_split (A B : Finset G) (g : G) :
    diffCount A B g = ∑ x ∈ A, hit B (g+x) := count_sum _ _ _

/-- Ordered quadruples (x,y,u,v) of distinct elements with x+y+u+v = 0.
The fourth entry is determined by the other three in an elementary 2-group. -/
def orderedFour (A : Finset G) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, if x=y then 0 else
    ∑ u ∈ (A.erase x).erase y, hit A (y-x+u)

def energy (A : Finset G) := ∑ g, diffCount A A g ^ 2

omit [DecidableEq G] [Fintype G] in
theorem distinct_four (two : ∀ x : G, -x=x) {x y u : G}
    (xy : x ≠ y) (ux : u ≠ x) (uy : u ≠ y) :
    let v := y-x+u
    v ≠ x ∧ v ≠ y ∧ v ≠ u ∧ x+y+u+v=0 := by
  have z (a : G) : a+a=0 := by simpa [two] using add_neg_cancel a
  dsimp
  refine ⟨fun h => uy ?_,fun h => ux ?_,fun h => xy ?_,?_⟩
  · rw [sub_eq_add_neg,two,add_right_comm] at h
    have t := add_right_cancel (b := x) (a := y+u) (c := 0) (by simpa using h)
    exact (eq_neg_of_add_eq_zero_right t).trans (two _)
  · exact sub_eq_zero.mp (by rw [show u-x=y-x+u-y by abel,h,sub_self])
  · exact (sub_eq_zero.mp (add_right_cancel (show y-x+u=0+u by simpa using h))).symm
  · rw [show x+y+u+(y-x+u)=y+y+(u+u) by abel,z,z,zero_add]

theorem energy_four (two : ∀ x : G, -x=x) (A : Finset G) :
    energy A + 2*A.card = 3*A.card^2 + orderedFour A := by
  have e : energy A = ∑ x ∈ A, ∑ y ∈ A, diffCount A A (y-x) := by
    have h := weighted A A (fun g => (diffCount A A g:ℤ))
    unfold energy
    simp_rw [sq]
    exact_mod_cast h
  have row (x : G) (hx : x ∈ A) :
      (∑ y ∈ A, diffCount A A (y-x)) + 2 = 3*A.card +
        ∑ y ∈ A, if x=y then 0 else ∑ u ∈ (A.erase x).erase y, hit A (y-x+u) := by
    have h (y : G) (hy : y ∈ A) :
        diffCount A A (y-x) + (if x=y then 2 else 0) =
        2 + (if x=y then A.card else 0) +
        (if x=y then 0 else ∑ u ∈ (A.erase x).erase y, hit A (y-x+u)) := by
      by_cases ne : x=y
      · subst y; simp [count_sum,add_comm]
      have z : y-x+y=x := by
        rw [sub_eq_add_neg,two,add_right_comm,← two y]
        have hy0 : -y + -y=0 := by nth_rw 1 [two y]; exact add_neg_cancel _
        rw [hy0,zero_add]
      rw [pair_split,← sum_erase_add _ _ hx,
        ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm ne,hy⟩)]
      simp [ne,z,hit,hx,hy]
      omega
    have t := sum_congr rfl h
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,hx,if_true] at t
    omega
  have h := sum_congr rfl row
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  rw [e,orderedFour]
  nlinarith
end EPDF
