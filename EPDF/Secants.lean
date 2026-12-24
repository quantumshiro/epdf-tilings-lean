import EPDF.ConeBound

namespace EPDF.Cone
open Finset
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {K : Type*} [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K

/-- Ordered non-proportional pairs with x+y in the cone. -/
def secants (K : Type*) [Field K] [Fintype K] [Module K V] (T : Finset V) :=
  ∑ x ∈ T.erase 0, ((T.filter fun y => x+y ∈ T) \ (univ.image fun c : K => c • x)).card

omit [Fintype V] in
theorem triple_count {T : Finset V} (D : Data K T) :
    triples T=q^2+(q^2-1)*q+secants K T := by
  classical
  have scale (x) (hx : x ∈ T) (a : K) : a • x ∈ T := by
    obtain ⟨i,c,rfl⟩ := D.cover x hx
    rw [smul_smul]; exact D.mem _ _
  have row (x) (hx : x ∈ T.erase 0) :
      diffCount T T x = q + ((T.filter fun y => x+y ∈ T) \ (univ.image fun c : K => c • x)).card := by
    obtain ⟨nz,hx⟩ := mem_erase.mp hx
    have sub : (univ.image fun c : K => c • x) ⊆ T.filter fun y => x+y ∈ T := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨scale x hx a,by simpa [add_smul] using scale x hx (1+a)⟩
    have inj : Function.Injective (fun c : K => c • x) := by
      intro a b e
      dsimp only at e
      have t : (a-b) • x=0 := by rw [sub_smul,e,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_right nz)
    have h := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ] at h
    rw [count_sum,← card_filter,card_sdiff_of_subset sub,card_image_of_injective _ inj,card_univ]
    omega
  rw [triples,← sum_erase_add _ _ D.zero,sum_congr rfl row,sum_add_distrib,
    sum_const,smul_eq_mul,card_erase_of_mem D.zero,show diffCount T T 0=T.card by simp [count_sum],D.size]
  unfold secants
  omega

theorem secant_bound {A B : Finset V} (L : Data K A) (R : Data K B) (card : Fintype.card V=q^4)
    (ex : exactDifference (A : Set V) B) :
    2*(q-1)*(q^2-1) ≤ q*(secants K A+secants K B) := by
  have h := bound L R card ex
  rw [triple_count L,triple_count R] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤q^2 from Nat.pow_pos Fintype.card_pos)] at h
  push_cast at h
  have t : 2*((q:ℝ)-1)*(q^2-1:ℝ) ≤ (q:ℝ)*((secants K A:ℝ)+secants K B) := by
    linear_combination h
  have p : 1≤q := Fintype.card_pos
  have r : 1≤q^2 := Nat.pow_pos Fintype.card_pos
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub p,← Nat.cast_pow,← Nat.cast_sub r] at t
  exact_mod_cast t
end EPDF.Cone
