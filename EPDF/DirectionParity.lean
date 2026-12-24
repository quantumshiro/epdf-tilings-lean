import EPDF.UniformDirections
import EPDF.Geometry
namespace EPDF.Directions
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable (f : K → K)
lemma not_flat (eq : 2*(bad f).card = q+3) : ¬Flat f := by
  intro flat
  have v : (bad f).card*2 ≤ q-1 := by
    rw [← weight_sum f,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (bad f)))
    apply sum_le_sum
    intro t ht
    have e := (shape f flat t).1
    have := wide f flat ht
    by_contra! h
    rw [show width f t=2 by omega] at e
    omega
  omega

lemma odd_deg (u : K → K) (h : ∀ x, u (-x) = -u x) (odd : Odd q)
    (nz : poly u - Y^q ≠ 0) : Odd (poly u - Y^q).natDegree := by
  let B := poly u - Y^q
  have a : B.comp (-Y) = -B := by
    apply eq_of_sub_eq_zero
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
    · intro x _
      have m := Equiv.prod_comp (Equiv.neg K) (fun z => -x-u z)
      simp only [Equiv.neg_apply,h,show ∀ y : K, -x - -y = -(x-y) by intros;ring,
        prod_neg,card_univ,odd.neg_one_pow,neg_one_mul] at m
      simp only [B,poly,eval_sub,eval_comp,eval_neg,eval_X,eval_pow,eval_prod,eval_C,
        odd.neg_pow,m.symm]
      ring
    have lt : B.natDegree < q := by
      have m := (monic_prod_X_sub_C u univ).coeff_natDegree
      rw [natDegree_finsetProd_X_sub_C_eq_card,card_univ] at m
      have qp := Fintype.card_pos (α:=K)
      suffices B.natDegree ≤ q-1 by omega
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [show B = _ from rfl,coeff_sub,coeff_X_pow]
      split
      next e => subst i; exact sub_eq_zero.mpr m
      next e => rw [coeff_eq_zero_of_natDegree_lt (by simp [poly];omega),sub_zero]
    rw [card_univ]
    exact (natDegree_sub_le _ _).trans_lt (by simp [natDegree_comp,lt])
  have c := congrArg leadingCoeff a
  rw [comp_neg_X_leadingCoeff_eq,leadingCoeff_neg] at c
  by_contra h'
  have ev : Even B.natDegree := Nat.not_odd_iff_even.mp h'
  rw [ev.neg_one_pow,one_mul] at c
  have hc : ringChar K ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr odd)
    (Nat.even_iff.mpr (FiniteField.even_card_iff_char_two.mp he))
  have two : (2:K) ≠ 0 := fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)
  exact (mul_ne_zero two (leadingCoeff_ne_zero.mpr nz))
    (by change 2*B.leadingCoeff = 0;linear_combination c)

theorem parity (sym : ∀ x, f (-x) = -f x) (eq : 2*(bad f).card = q+3) :
    q % 4 = 1 := by
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  by_contra ne
  apply not_flat f eq
  intro t ht
  apply flat_of_small f ht
  have v := bound f t
  by_contra! h
  have nz : poly (proj f t) - Y^q ≠ 0 := fun z => by rw [z,natDegree_zero] at h;omega
  obtain ⟨k,e⟩ := odd_deg (proj f t) (by intro x;simp [proj,sym];ring) odd nz
  omega
end EPDF.Directions
