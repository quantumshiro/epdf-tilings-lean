import EPDF.Graphs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Derivative

namespace EPDF.Directions
open Polynomial Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K

def proj (f : K → K) (t x : K) := t*x - f x
def good (f : K → K) := univ.filter fun t => Function.Injective (proj f t)
def bad (f : K → K) := (good f)ᶜ
def poly (u : K → K) := ∏ x, (Polynomial.X - C (u x))
def R (f : K → K) (s : Finset K) : K[X][X] :=
  ∏ x ∈ s, (Polynomial.X - C (C x*Polynomial.X-C (f x)))
def row (f : K → K) (i : ℕ) : K[X] := (R f univ).coeff i
variable (f : K → K)

theorem partition : (good f).card + (bad f).card = q := by
  rw [bad,card_add_card_compl]

theorem field_poly :
    (∏ x : K, (Polynomial.X - C x)) = (Polynomial.X:K[X])^q-Polynomial.X := by
  let P : K[X] := Polynomial.X^q-Polynomial.X
  have m : P.Monic := monic_X_pow_sub (by simpa using (Fintype.one_lt_card : 1 < q))
  have c : P.roots.card=P.natDegree := by
    simp [P,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C c
  rw [m.leadingCoeff,C_1,one_mul] at h
  rw [show P.roots = univ.val from FiniteField.roots_X_pow_card_sub_X _] at h
  exact h

theorem good_poly (t : K) (h : t ∈ good f) :
    poly (proj f t) = Polynomial.X^q-Polynomial.X := by
  have b := Finite.injective_iff_bijective.mp (mem_filter.mp h).2
  exact (Equiv.prod_comp (Equiv.ofBijective _ b) (fun x => Polynomial.X-C x)).trans field_poly

theorem eval_row (t : K) (i : ℕ) :
    (row f i).eval t = (poly (proj f t)).coeff i := by
  change (evalRingHom t) ((R f univ).coeff i) = _
  rw [← coeff_map]
  simp [R,Polynomial.map_prod,poly,proj]; simp only [mul_comm (C t)]

omit [Fintype K] in
lemma diagonal (s : Finset K) (i j : ℕ) (h : s.card ≤ i+j) :
    ((R f s).coeff i).coeff j =
      if s.card = i+j then (∏ x ∈ s, (Polynomial.X - C x)).coeff i else 0 := by
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    cases i <;> cases j <;> simp [R,coeff_one]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h ⊢
    rw [show R f (insert a s) = Polynomial.X * R f s - C (C a*Polynomial.X-C (f a))*R f s by
          rw [R,prod_insert ha,sub_mul];rfl,coeff_sub,coeff_C_mul,coeff_sub,
      sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,ih i j (by omega),if_neg (by omega)]
    rw [prod_insert ha,sub_mul,coeff_sub,coeff_C_mul]
    have z : ∀ k, s.card < k → (∏ x ∈ s, (Polynomial.X-C x)).coeff k=0 :=
      fun k hk => coeff_eq_zero_of_natDegree_lt (by simpa using hk)
    cases i <;> cases j <;> simp only [coeff_X_mul,coeff_X_mul_zero,coeff_zero]
    all_goals
      try rw [ih _ _ (by omega)]
    all_goals
      try rw [ih _ _ (by omega)]
    all_goals split_ifs <;> first | omega | solve | simp | (rw [z (_+1) (by omega)];simp)

theorem row_degree {i : ℕ} (hi : 1 < i) (h : i < q) :
    (row f i).natDegree ≤ q-i-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [row,diagonal f univ i j (by rw [card_univ];omega),field_poly]
  simp [coeff_X_pow,coeff_X,show i ≠ q by omega,show 1 ≠ i by omega]

theorem row_zero {i : ℕ} (hi : 1 < i) (h : i < q) (e : (bad f).card ≤ i) :
    row f i = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (good f)
  · intro t ht
    rw [eval_row,good_poly _ _ ht]
    simp [coeff_X_pow,coeff_X,show i ≠ q by omega,show 1 ≠ i by omega]
  exact (row_degree f hi h).trans_lt (by have := partition f;omega)

theorem bound (t : K) :
    (poly (proj f t)-Polynomial.X^q).natDegree ≤ max 1 ((bad f).card-1) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,coeff_X_pow]
  by_cases eq : q=i
  · subst i
    have h := (monic_prod_X_sub_C (proj f t) univ).coeff_natDegree
    simp only [natDegree_finsetProd_X_sub_C_eq_card,card_univ] at h
    simp [poly,h]
  rw [if_neg (Ne.symm eq),sub_zero]
  by_cases l : i < q
  · rw [← eval_row,row_zero f (by omega) l (by omega),eval_zero]
  exact coeff_eq_zero_of_natDegree_lt (by simp [poly];omega)
end
end EPDF.Directions
