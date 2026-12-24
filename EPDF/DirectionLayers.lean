import EPDF.TwoLines
namespace EPDF.Directions
open Polynomial Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K]
local notation "Y" => Polynomial.X

lemma layer_calc (H : K[X]) {n : ℕ} (hn : H.natDegree ≤ n+1) (x a : K) (i : ℕ) :
    let B := H*(C x*Y-C a)^i
    B.natDegree ≤ n+1+i ∧ B.coeff (n+1+i) = H.coeff (n+1)*x^i ∧
    B.coeff (n+i) = H.coeff n*x^i-a*H.coeff (n+1)*i*x^(i-1) := by
  induction i with
  | zero => simp [hn]
  | succ i h =>
    let T := H*(C x*Y-C a)^i
    have e : H*(C x*Y-C a)^(i+1) = C x*(Y*T)-C a*T := by unfold T;ring
    dsimp only
    rw [e]
    refine ⟨?_,?_,?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by rw [natDegree_X];have := h.1;unfold T;omega))
      exact (natDegree_C_mul_le _ _).trans (h.1.trans (by omega))
    · have tz : T.coeff (n+1+i+1)=0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.1)
      rw [coeff_sub,coeff_C_mul,coeff_C_mul,← Nat.add_assoc,coeff_X_mul,
        tz,h.2.1,pow_succ]
      ring
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,← Nat.add_assoc,coeff_X_mul,
      h.2.2,show n+i+1=n+1+i by omega,h.2.1]
    cases i <;> simp [pow_succ] <;> ring

variable [Fintype K]
local notation "q" => Fintype.card K
variable (f : K → K)

def W : K[X][X] := R f univ-Y^q+C (Y^(q-1))*Y

lemma low {m : ℕ} (eq : (bad f).card=m+1) (mq : 2*m=q+1) :
    (W f).natDegree ≤ m := by
  have qp := Fintype.one_lt_card (α:=K)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have t : (R f univ).natDegree=q := by simp only [R,natDegree_finsetProd_X_sub_C_eq_card,card_univ]
  rw [W,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,if_neg (show ¬1=i by omega),mul_zero,add_zero]
  split
  next h =>
    rw [h,← t]
    exact sub_eq_zero.mpr (monic_prod_X_sub_C _ _).coeff_natDegree
  next ne =>
    rw [sub_zero]
    by_cases l : i < q
    · exact row_zero f (by omega) l (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma row_bound (i : ℕ) (hi : i < q) :
    ((W f).coeff i).natDegree ≤ q-i-1 := by
  have qp := Fintype.one_lt_card (α:=K)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [W,coeff_add,coeff_sub,coeff_X_pow,if_neg hi.ne,sub_zero,coeff_C_mul,coeff_X]
  rw [coeff_add,diagonal f univ i j (by rw [card_univ];omega),field_poly,card_univ]
  by_cases a : 1=i
  · subst i
    simp [coeff_X_pow,coeff_X,show 1≠q by omega,show (q=1+j) ↔ j=q-1 by omega]
    split <;> simp
  simp [a,coeff_X_pow,coeff_X,hi.ne]

lemma at_point (x : K) :
    (W f).eval (C x*Y-C (f x)) = C (f x) - C (f x)*Y^(q-1) := by
  have z : (R f univ).eval (C x*Y-C (f x)) = 0 := by
    rw [R,eval_prod]
    exact prod_eq_zero (mem_univ x) (by simp)
  have h (a b : K[X]) : (a-b)^q=a^q-b^q := by
    obtain ⟨e,pp,u⟩ := FiniteField.card K (ringChar K)
    have : Fact (ringChar K).Prime := ⟨pp⟩
    rw [u];exact sub_pow_expChar_pow _ _ _
  have e : (Y:K[X])^(q-1)*Y=Y^q := by rw [← pow_succ,Nat.sub_add_cancel Fintype.card_pos]
  rw [W,eval_add,eval_sub,z,eval_mul,eval_C,eval_X,eval_pow,eval_X,h,mul_pow,← map_pow,← map_pow,
      FiniteField.pow_card,FiniteField.pow_card]
  linear_combination (C x)*e

def layer (m k : ℕ) := ∑ i ∈ range (m+1), C (((W f).coeff i).coeff (q-k-i))*Y^i
lemma layer_deg (m k : ℕ) : (layer f m k).natDegree ≤ m := by
  unfold layer
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact Nat.le_of_lt_succ (mem_range.mp hi))

lemma layer_eq {m : ℕ} (eq : (bad f).card=m+1) (mq : 2*m=q+1) (hm : 3 ≤ m) (x : K) :
    (layer f m 1).eval x = -f x ∧
    (layer f m 2).eval x = f x * (derivative (layer f m 1)).eval x := by
  have e := at_point f x
  rw [(W f).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (low f eq mq)),eval_finsetSum] at e
  simp only [eval_mul,eval_C,eval_pow,eval_X] at e
  have u (i : ℕ) (hi : i ∈ range (m+1)) := by
    have l := mem_range.mp hi
    have v := layer_calc ((W f).coeff i) (n:=q-2-i)
      (by rw [show q-2-i+1=q-i-1 by omega];exact row_bound f i (by omega)) x (f x) i
    dsimp only at v
    rw [show q-2-i+1+i=q-1 by omega,show q-2-i+i=q-2 by omega,show q-2-i+1=q-1-i by omega] at v
    exact v.2
  constructor
  · have t := congrArg (fun P : K[X] => P.coeff (q-1)) e
    rw [finsetSum_coeff,coeff_sub,coeff_C,coeff_C_mul,coeff_X_pow,if_pos rfl,if_neg (by omega),mul_one,zero_sub] at t
    simp only [layer,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact Eq.trans (sum_congr rfl fun i hi => (u i hi).1.symm) t
  have t := congrArg (fun P : K[X] => P.coeff (q-2)) e
  rw [finsetSum_coeff,coeff_sub,coeff_C,coeff_C_mul,coeff_X_pow,if_neg (by omega),if_neg (by omega),mul_zero,sub_zero] at t
  apply sub_eq_zero.mp
  simp only [layer,derivative_sum,derivative_C_mul,derivative_X_pow,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_sum,←sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) t
  intro i hi
  rw [(u i hi).2]
  ring


lemma layer_top {m : ℕ} (eq : (bad f).card=m+1) (mq : 2*m=q+1) (hm : 3 ≤ m) :
    (layer f m 1).natDegree = m := by
  apply (layer_deg f m 1).antisymm
  by_contra! d
  have z := coeff_eq_zero_of_natDegree_lt d
  rw [layer,finsetSum_coeff,sum_eq_single_of_mem m (mem_range.mpr (by omega))] at z
  · rw [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one,W,coeff_add,coeff_sub,coeff_X_pow,
        if_neg (show m≠q by omega),sub_zero,coeff_C_mul,coeff_X,if_neg (by omega),mul_zero,add_zero] at z
    have zr : row f m = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (good f)
      · intro t ht
        rw [eval_row,good_poly _ _ ht]
        simp [coeff_X_pow,coeff_X,show m ≠ q by omega,show 1 ≠ m by omega]
      have := partition f
      have v := row_degree f (i:=m) (by omega) (by omega)
      by_contra! h
      rw [show q-1-m=(row f m).natDegree by omega] at z
      have j : row f m ≠ 0 := by intro r;rw [r,natDegree_zero] at h;omega
      exact leadingCoeff_ne_zero.mpr j z
    apply not_flat f (by omega)
    intro t ht
    apply flat_of_small f ht
    have b := bound f t
    by_contra! v
    have c : (poly (proj f t)-Y^q).natDegree=m := by omega
    have h := leadingCoeff_ne_zero.mpr (show poly (proj f t)-Y^q ≠ 0 by
      intro r;rw [r,natDegree_zero] at c;omega)
    apply h
    rw [leadingCoeff,c,coeff_sub,coeff_X_pow,if_neg (by omega),← eval_row,zr,eval_zero,sub_zero]
  intro i _ hi
  simp [coeff_C_mul,coeff_X_pow,Ne.symm hi]

end
end EPDF.Directions
