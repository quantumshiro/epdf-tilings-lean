import EPDF.Cone
import EPDF.Parity

open Finset
open scoped Classical

namespace EPDF.Critical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

/-- The parity estimate holds for arbitrary trial levels, even with empty outside. -/
theorem parity_cost (odd : Odd m) (a b : ℝ) :
    max ((AMD.outside F).card - (m : ℝ) * (n - 1 : ℝ)) 0 *
      max (1 - |b - (m : ℝ)|) 0 ^ 2 ≤ cost F a b := by
  have size : max ((AMD.outside F).card - (m : ℝ) * (n - 1 : ℝ)) 0 ≤
      ((regular F).card : ℝ) := by
    have s := card_le_card (show AMD.outside F ⊆
        regular F ∪ (support F).image (fun x => x+x) from fun g hg => by
      by_cases e : g ∈ (support F).image (fun x => x+x) <;> simp [regular,hg,e])
    have t := s.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    rw [support_size] at t
    have u : ((AMD.outside F).card : ℝ) ≤ (regular F).card + (m : ℝ) * ↑(n - 1) := by
      exact_mod_cast t
    rw [Nat.cast_sub (by have := F.nontrivial_n; omega), Nat.cast_one] at u
    exact max_le (by linarith) (by positivity)
  have point (g) (hg : g ∈ regular F) :
      max (1 - |b - (m : ℝ)|) 0 ^ 2 ≤ R F a b g ^ 2 := by
    have h := (mem_sdiff.mp hg).1
    simp [AMD.outside] at h
    rw [R, if_neg h.1, if_neg h.2]
    have gap : 1 ≤ |(total F g : ℝ) - m| := by
      obtain ⟨k,hk⟩ := regular_even F g hg
      obtain ⟨r,hr⟩ := odd
      rcases show total F g + 1 ≤ m ∨ m+1 ≤ total F g by omega with t|t
      · have p : (total F g:ℝ)+1 ≤ m := by exact_mod_cast t
        linarith [neg_le_abs ((total F g:ℝ)-m)]
      · have p : (m:ℝ)+1 ≤ total F g := by exact_mod_cast t
        linarith [le_abs_self ((total F g:ℝ)-m)]
    have tri := abs_sub_le (total F g : ℝ) b (m : ℝ)
    have d : max (1 - |b - (m : ℝ)|) 0 ≤ |(total F g : ℝ) - b| :=
      max_le (by linarith) (abs_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) d 2
  have s := (sum_le_sum point).trans
    (sum_le_univ_sum_of_nonneg (fun g => sq_nonneg (R F a b g)))
  rw [sum_const, nsmul_eq_mul] at s
  exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans s

theorem parity_fitted (odd : Odd m) :
    max ((AMD.outside F).card - (m : ℝ) * (n - 1 : ℝ)) 0 *
      max (1 - |level F (AMD.outside F) - (m : ℝ)|) 0 ^ 2 ≤
        cost F (level F (support F) + 2) (level F (AMD.outside F)) :=
  parity_cost F odd _ _

end EPDF.Critical

namespace EPDF.Cone
variable {V K : Type*} [AddCommGroup V] [DecidableEq V] [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K

/-- Nonzero representatives, one per selected projective point. -/
structure Directions (K : Type*) [Field K] [Module K V] (P : Finset V) : Prop where
  nz : ∀ x ∈ P, x ≠ 0
  unique : ∀ x ∈ P, ∀ y ∈ P, ∀ c : K, c • x = y → x = y

noncomputable def rays (K : Type*) [Field K] [Fintype K] [Module K V] (P : Finset V) :=
  insert (0 : V) ((P ×ˢ univ.erase (0 : K)).image fun p => p.2 • p.1)

variable {P : Finset V}

theorem rays_mem (x : V) :
    x ∈ rays K P ↔ x = 0 ∨ ∃ y ∈ P, ∃ c : K, c • y = x := by
  simp only [rays, mem_insert,mem_image,Prod.exists,mem_product,mem_erase,mem_univ,and_true]
  constructor
  · rintro (h|⟨y,c,⟨hy,_⟩,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y,hy,c,e⟩
  rintro (h|⟨y,hy,c,rfl⟩)
  · exact Or.inl h
  by_cases hc : c = 0
  · simp [hc]
  exact Or.inr ⟨y,c,⟨hy,hc⟩,rfl⟩

theorem rays_formula (D : Directions K P) (ℓ : V →ₗ[K] K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) :
    (rays K P).card = 1 + P.card * (q - 1) ∧
    (∑ x ∈ rays K P, ψ (ℓ x)) =
      (q : ℂ) * (P.filter (fun x => ℓ x = 0)).card - ((P.card : ℂ) - 1) := by
  let S := P ×ˢ univ.erase (0 : K)
  let f : V × K → V := fun p => p.2 • p.1
  have nz : (0:V) ∉ S.image f := by
    intro h
    obtain ⟨⟨x,c⟩,hp,hz⟩ := mem_image.mp h
    obtain ⟨hx,hc⟩ := mem_product.mp hp
    exact smul_ne_zero (mem_erase.mp hc).1 (D.nz x hx) hz
  have inj : Set.InjOn f S := by
    rintro ⟨x,c⟩ hp ⟨y,d⟩ hr he
    obtain ⟨hx,hc⟩ := mem_product.mp hp
    obtain ⟨hy,hd⟩ := mem_product.mp hr
    change c • x = d • y at he
    have eq := D.unique x hx y hy (d⁻¹*c) (by
      rw [mul_smul,he,inv_smul_smul₀ (mem_erase.mp hd).1])
    subst y
    exact Prod.ext rfl (sub_eq_zero.mp ((smul_eq_zero.mp
      (show (c-d) • x = 0 by rw [sub_smul,he,sub_self])).resolve_right (D.nz x hx)))
  change (insert 0 (S.image f)).card = _ ∧ (∑ x ∈ insert 0 (S.image f), ψ (ℓ x)) = _
  constructor
  · rw [card_insert_of_notMem nz, card_image_iff.mpr inj]
    simp only [S,card_product,card_erase_of_mem (mem_univ _),card_univ,add_comm]
  have single (x : V) : ∑ c ∈ univ.erase (0 : K), ψ (ℓ (c • x)) =
      (if ℓ x = 0 then (q : ℂ) else 0) - 1 := by
    have full : ∑ c : K, ψ (ℓ (c • x)) = if ℓ x = 0 then (q : ℂ) else 0 := by
      by_cases h : ℓ x = 0
      · simp [h, AddChar.map_zero_eq_one]
      rw [if_neg h]
      refine Eq.trans (Fintype.sum_equiv (Equiv.mulRight₀ (ℓ x) h) _ ψ
        (fun c => ?_)) (AddChar.sum_eq_zero_iff_ne_zero.mpr hψ)
      simp [smul_eq_mul]
    rw [← sum_erase_add _ _ (mem_univ 0),zero_smul,map_zero,AddChar.map_zero_eq_one] at full
    exact eq_sub_of_add_eq full
  rw [sum_insert nz, sum_image inj, map_zero, AddChar.map_zero_eq_one]
  unfold S f
  rw [sum_product]
  simp only [single,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  ring

/-- In the equal-size case in dimension four the kernel meets exactly one
selected direction precisely when the character sum vanishes. -/
theorem rays_zero_iff (D : Directions K P) (ℓ : V →ₗ[K] K)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) (size : (rays K P).card = q^2) :
    P.card = q + 1 ∧
    ((∑ x ∈ rays K P, ψ (ℓ x)) = 0 ↔ (P.filter (fun x => ℓ x = 0)).card = 1) := by
  obtain ⟨count, value⟩ := rays_formula D ℓ ψ hψ
  have hq : 1 < q := Fintype.one_lt_card
  have hp : P.card = q + 1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
    rw [Nat.mul_sub, mul_one] at count
    rw [Nat.mul_sub, mul_one, Nat.mul_sub, mul_one, add_mul, one_mul, ← sq]
    omega
  refine ⟨hp, ?_⟩
  rw [value, hp]
  push_cast
  rw [add_sub_cancel_right, sub_eq_zero]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_eq_left₀ hq']
  exact Nat.cast_eq_one

end EPDF.Cone

#print axioms EPDF.Critical.parity_cost
#print axioms EPDF.Critical.parity_fitted
#print axioms EPDF.Cone.rays_mem
#print axioms EPDF.Cone.rays_formula
#print axioms EPDF.Cone.rays_zero_iff
