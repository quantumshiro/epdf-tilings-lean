import EPDF.Structure
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

namespace EPDF
open Finset

private theorem short {a b h : ℤ} {n : ℕ} (e : (n:ℤ) = 2*h+1)
    (ha : a ∈ Icc (-h) h) (hb : b ∈ Icc (-h) h) (hd : (n:ℤ) ∣ b-a) : a=b := by
  rw [mem_Icc] at ha hb
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

/-- Symmetric representatives and multiples of n in the cyclic group of order n². -/
theorem cyclic (n : ℕ) [NeZero n] (hn : 3 ≤ n) (odd : Odd n) :
    ∃ F : ExactFamily (G := ZMod (n*n)) n 2,
      IsEPDF F 0 2 ∧ ¬ IsDPDF F ∧ AddSubgroup.closure (support F : Set (ZMod (n*n))) = ⊤ := by
  obtain ⟨t,ht⟩ := odd
  let h : ℤ := t
  have e : (n:ℤ) = 2*h+1 := by unfold h; omega
  have hp : 0 < h := by omega
  have nz : (n:ℤ) ≠ 0 := by omega
  let I := Icc (-h) h
  let f : ℤ → ZMod (n*n) := fun x => x
  let p : ℤ → ZMod (n*n) := fun x => f (n*x)
  let A := I.image f
  let B := I.image p
  have card : I.card = n := by rw [Int.card_Icc]; omega
  have dim : (n:ℤ) ∣ ((n*n:ℕ):ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
  have sizeA : A.card = n := by
    refine (card_image_of_injOn ?_).trans card
    intro a ha b hb he
    exact short e ha hb (dim.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp he))
  have sizeB : B.card = n := by
    refine (card_image_of_injOn ?_).trans card
    intro a ha b hb he
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub ((n:ℤ)*a) ((n:ℤ)*b) (n*n)).mp he
    rw [Nat.cast_mul,← mul_sub] at d
    exact short e ha hb ((Int.mul_dvd_mul_iff_left nz).mp d)
  have sym (u : ℤ → ZMod (n*n)) (hu : ∀ a, u (-a) = -u a) :
      symmetric (I.image u : Set (ZMod (n*n))) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [mem_Icc] at ha
    exact mem_image.mpr ⟨-a,mem_Icc.mpr (by omega),hu a⟩
  have dis : supportDisjoint (A : Set (ZMod (n*n))) B := by
    rintro g ⟨a,ha,b,hb,hab⟩ ⟨x,hx,y,hy,hxy⟩
    obtain ⟨a,haI,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbI,rfl⟩ := mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    have he : f ((n:ℤ)*(y-x)) = f (b-a) := by
      simpa [p,f,mul_sub] using hxy.trans hab.symm
    have d := dim.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
    have dd : (n:ℤ) ∣ b-a := by
      simpa using dvd_add d (dvd_mul_right (n:ℤ) (y-x))
    rw [← hab,short e haI hbI dd,sub_self]
  have h0 : (0:ℤ) ∈ I := mem_Icc.mpr (by omega)
  let F : ExactFamily (G := ZMod (n*n)) n 2 :=
    { factors := fun i => if i = 0 then A else B
      size := fun i => by split <;> assumption
      zero_mem := fun i => by
        split
        · exact mem_image.mpr ⟨0,h0,by simp [f]⟩
        · exact mem_image.mpr ⟨0,h0,by simp [p,f]⟩
      symm := fun i => by
        split
        · exact sym f (by simp [f])
        · exact sym p (by simp [p,f])
      pair_exact := by
        intro i j hij
        split_ifs with hi hj hj
        · exact (hij (hi.trans hj.symm)).elim
        · exact (exact_iff_disjoint A B (by rw [sizeA,sizeB,ZMod.card])).mpr dis
        · exact (exact_iff_disjoint B A (by rw [sizeA,sizeB,ZMod.card])).mpr
            fun g hb ha => dis g ha hb
        · exact (hij (Fin.ext (by omega))).elim
      group_size := ZMod.card _
      nontrivial_n := by omega
      nontrivial_m := by decide }
  refine ⟨F,puncturing F,?_,generates F⟩
  intro hd
  have closed : diffClosed (A : Set (ZMod (n*n))) := (rigidity F).mp hd 0
  have bad := closed (f h) (mem_image.mpr ⟨h,mem_Icc.mpr (by omega),rfl⟩)
    (f (-h)) (mem_image.mpr ⟨-h,mem_Icc.mpr (by omega),rfl⟩)
  obtain ⟨z,hz,he⟩ := mem_image.mp bad
  rw [mem_Icc] at hz
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub z (h - -h) (n*n)).mp (by simpa [f] using he)
  rw [Nat.cast_mul] at d
  have := Int.le_of_dvd (by omega) d
  nlinarith
end EPDF
