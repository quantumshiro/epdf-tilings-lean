import EPDF.Characterization
import EPDF.Moments
namespace EPDF.Cone
open Finset
open scoped Classical
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {K : Type*} [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K

/-- The cone is the union of the q+1 specified lines including the origin.
Its cardinality forces the directions to be distinct. -/
structure Data (K : Type*) [Field K] [Fintype K] [Module K V] (T : Finset V) where
  ray : Fin (Fintype.card K+1) → V
  size : T.card = Fintype.card K ^ 2
  zero : 0 ∈ T
  cover : ∀ x ∈ T, ∃ i, ∃ c : K, x = c • ray i
  mem : ∀ i, ∀ c : K, c • ray i ∈ T

noncomputable def W (T : Finset V) (χ : AddChar V ℂ) := ∑ x ∈ T, χ x
def triples (T : Finset V) := ∑ x ∈ T, diffCount T T x

variable {T : Finset V} (D : Data K T)

omit [Fintype V] in
theorem quantized (D : Data K T) (χ : AddChar V ℂ) :
    ∃ k : ℕ, W T χ = (q:ℂ)*((k:ℂ)-1) := by
  classical
  let I := univ (α:=Fin (q+1)) ×ˢ (univ.erase (0:K))
  let f := fun p : Fin (q+1) × K => p.2 • D.ray p.1
  have s : T.erase 0 ⊆ I.image f := by
    intro x hx
    obtain ⟨ne,t⟩ := mem_erase.mp hx
    obtain ⟨i,c,rfl⟩ := D.cover x t
    have h : c ≠ 0 := fun e => ne (by rw [e,zero_smul])
    exact mem_image.mpr ⟨(i,c),by simp [I,h],rfl⟩
  have count : I.card=(T.erase 0).card := by
    simp only [I,card_product,card_univ,Fintype.card_fin,card_erase_of_mem (mem_univ _),
      card_erase_of_mem D.zero,D.size]
    have p : 1≤q := Fintype.card_pos
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,← sq]
    omega
  have e := eq_of_subset_of_card_le s (card_image_le.trans count.le)
  have inj : Set.InjOn f I := card_image_iff.mp (e.symm ▸ count.symm : (I.image f).card=I.card)
  let a (i : Fin (q+1)) : K →+ V :=
    { toFun := fun c => c • D.ray i
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul _ _ _ }
  have r (i) : ∑ c ∈ univ.erase (0:K), χ (c • D.ray i) =
      (if χ.compAddMonoidHom (a i)=0 then (q:ℂ) else 0)-1 := by
    have h := AddChar.sum_eq_ite (χ.compAddMonoidHom (a i))
    rw [← sum_erase_add _ _ (mem_univ 0),AddChar.map_zero_eq_one] at h
    exact eq_sub_of_add_eq h
  let A := univ.filter fun i => χ.compAddMonoidHom (a i)=0
  refine ⟨A.card,?_⟩
  rw [W,← sum_erase_add _ _ D.zero,e,sum_image inj]
  unfold I f
  rw [sum_product]
  simp only [r,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,AddChar.map_zero_eq_one]
  unfold A
  push_cast
  ring

omit [DecidableEq V] [Fintype V] in
lemma negated (D : Data K T) : ∀ x ∈ T, -x ∈ T := by
  intro x hx
  obtain ⟨i,c,rfl⟩ := D.cover x hx
  simpa using D.mem i (-c)

omit [DecidableEq V] [Fintype V] in
lemma negsum (D : Data K T) (χ : AddChar V ℂ) : ∑ x ∈ T, χ (-x)=W T χ :=
  sum_bij' (fun x _ => -x) (fun x _ => -x) (negated D) (negated D)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

theorem moments (D : Data K T) :
    (∑ χ, W T χ) = (Fintype.card V:ℂ) ∧
    (∑ χ, W T χ^2) = (Fintype.card V:ℂ)*T.card ∧
    (∑ χ, W T χ^3) = (Fintype.card V:ℂ)*triples T := by
  classical
  have square (χ) : W T χ^2 = ∑ g, (diffCount T T g:ℂ)*χ g := by
    rw [weighted,sq]
    simp_rw [sub_eq_add_neg,χ.map_add_eq_mul,← sum_mul,← mul_sum,negsum D]
    rfl
  refine ⟨?_,?_,?_⟩
  · unfold W
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,D.zero]
  · simp_rw [square]
    rw [sum_comm]
    simp [← mul_sum,AddChar.sum_apply_eq_ite,mul_ite,count_sum]
    exact mul_comm _ _
  have h (χ) : W T χ^3 =
      ∑ x ∈ T, ∑ g, (diffCount T T g:ℂ)*χ (g-x) := by
    rw [pow_succ,square,← negsum D,mul_sum]
    simp only [sub_eq_add_neg,χ.map_add_eq_mul,sum_mul,mul_assoc]
  simp_rw [h]
  rw [sum_comm]
  unfold triples
  rw [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [← mul_sum,AddChar.sum_apply_eq_ite,mul_ite,sub_eq_zero,mul_comm]
end EPDF.Cone
