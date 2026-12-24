import EPDF.DirectionLayers
namespace EPDF.Directions
open Polynomial Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K]
local notation "Y" => Polynomial.X

lemma cross_coeff (A : K[X]) {m k : ℕ} (da : A.natDegree=m) (db : A.eraseLead.natDegree=k)
    (lt : k<m) :
    (A^2).coeff (k+m) = 2 * A.eraseLead.leadingCoeff * A.leadingCoeff := by
  let B := A.eraseLead
  let c := A.leadingCoeff
  have h : A^2 = B^2+C c*(B*Y^m)+C c*(B*Y^m)+C (c^2)*Y^(m+m) := by
    calc
      _ = (B + C c*Y^m)^2 := by rw [← da,eraseLead_add_C_mul_X_pow]
      _ = _ := by rw [map_pow,pow_add]; ring
  have v : (B^2).natDegree < k+m := by rw [natDegree_pow];unfold B;omega
  rw [h,coeff_add,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt v,coeff_C_mul,coeff_mul_X_pow,
      coeff_C_mul,coeff_X_pow,if_neg (by omega)]
  change 0+c*B.coeff k+c*B.coeff k+c^2*0 = 2*B.leadingCoeff*c
  rw [leadingCoeff,show B.natDegree=k from db]
  ring

variable [Fintype K]
local notation "q" => Fintype.card K

lemma vanishes (P : K[X]) (d : P.natDegree ≤ q) (h : ∀ x, P.eval x = 0)
    (i : ℕ) (hi : 1 < i) (l : i < q) : P.coeff i=0 := by
  let A := P-C (P.coeff q)*(Y^q-Y)
  have z : A = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
    · intro x _
      simp [A,h,FiniteField.pow_card]
    rw [card_univ]
    suffices A.natDegree ≤ q-1 by omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases v : j=q
    · subst j
      simp [A,coeff_X_pow,coeff_C_mul,coeff_X,show 1≠q by omega]
    simp [A,coeff_X_pow,coeff_C_mul,coeff_X,show 1≠j by omega,v,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]
  have t := congrArg (fun a : K[X] => a.coeff i) z
  simpa [A,coeff_C_mul,coeff_X_pow,coeff_X,l.ne,hi.ne] using t

lemma second_index (A B : K[X]) {m k : ℕ} (da : A.natDegree=m) (db : A.eraseLead.natDegree=k)
    (b : B.natDegree ≤ m) (mq : 2*m=q+1) (hk : 1<k) (lt : k<m)
    (h : ∀ x, B.eval x = -(A.eval x) * (derivative A).eval x) (two : (2:K) ≠ 0) :
    ringChar K ∣ k+m := by
  let P := derivative (A^2)+C 2*B
  have d : P.natDegree ≤ q := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by omega)))
    exact (natDegree_derivative_le _).trans (by rw [natDegree_pow,da];omega)
  have z (x : K) : P.eval x=0 := by
    simp only [P,pow_two,derivative_mul,eval_add,eval_mul,eval_C,h]
    ring
  have e := vanishes P d z (k+m-1) (by omega) (by omega)
  rw [show P = _ from rfl,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < k+m-1 by omega),mul_zero,add_zero,
      coeff_derivative,show k+m-1+1=k+m by omega,cross_coeff A da db lt] at e
  have a : A ≠ 0 := fun r => by rw [r,natDegree_zero] at da;omega
  have c : A.eraseLead ≠ 0 := fun r => by rw [r,natDegree_zero] at db;omega
  rw [← Nat.cast_succ,show (k+m-1).succ=k+m by omega] at e
  exact (ringChar.spec K _).mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero two (leadingCoeff_ne_zero.mpr c)) (leadingCoeff_ne_zero.mpr a)))


lemma odd_second (A : K[X]) {m k : ℕ} (da : A.natDegree=m) (db : A.eraseLead.natDegree=k)
    (mq : 2*m=q+1) (hk : 1<k) (mo : Odd m)
    (h : ∀ x, A.eval (-x) = -A.eval x) (two : (2:K) ≠ 0) : Odd k := by
  let B := A.eraseLead
  have de := A.eraseLead_add_C_mul_X_pow
  rw [da] at de
  have t := eraseLead_natDegree_le (f:=A)
  have u (x : K) : B.eval (-x)= -B.eval x := by
    have v (y : K) := congrArg (eval y) de
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at v
    have w := v (-x)
    rw [h,mo.neg_pow] at w
    unfold B
    linear_combination w + v x
  have a : B.comp (-Y) = -B := by
    apply eq_of_sub_eq_zero
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
    · intro x _
      simp [eval_comp,u]
    rw [card_univ]
    exact (natDegree_sub_le _ _).trans_lt (by simp [natDegree_comp,B];omega)
  have c := congrArg leadingCoeff a
  rw [comp_neg_X_leadingCoeff_eq,leadingCoeff_neg,show B.natDegree=k from db] at c
  by_contra v
  rw [(Nat.not_odd_iff_even.mp v).neg_one_pow,one_mul] at c
  have nz : B≠0 := by intro r;unfold B at r;rw [r,natDegree_zero] at db;omega
  exact (mul_ne_zero two (leadingCoeff_ne_zero.mpr nz)) (by linear_combination c)


variable (f : K → K)

theorem obstruction (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (eq : 2*(bad f).card=q+3) (ne : ¬ Standard f) :
    let m := (q+1)/2
    let k := (layer f m 1).eraseLead.natDegree
    1<k ∧ k<m-1 ∧ Odd k ∧ ringChar K ∣ k+m := by
  let m := (q+1)/2
  let A := layer f m 1
  let k := A.eraseLead.natDegree
  have r := parity f sym eq
  have qp := Fintype.one_lt_card (α:=K)
  have mq : 2*m=q+1 := by unfold m;omega
  have da : A.natDegree=m := layer_top f (by omega) mq (by omega)
  have t := eraseLead_natDegree_le (f:=A)
  have lt : k<m := by unfold k;omega
  have e (x : K) := layer_eq f (m:=m) (by omega) mq (by omega) x
  have h (x : K) : A.eval x = -f x := (e x).1
  have hk : 1<k := by
    by_contra! l
    apply ne
    have nz : A ≠ 0 := fun v => by rw [v,natDegree_zero] at da;omega
    refine ⟨-A.eraseLead.coeff 1,-A.leadingCoeff,neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz),?_⟩
    have w (x : K) := congrArg (eval x) A.eraseLead_add_C_mul_X_pow
    rw [A.eraseLead.as_sum_range_C_mul_X_pow' (show A.eraseLead.natDegree < 2 from Nat.lt_succ_of_le l),da] at w
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,eval_add,eval_C,eval_mul,eval_pow,eval_X,h] at w
    have v := w 0
    simp [z,zero_pow (show m ≠ 0 by omega)] at v
    intro x
    change f x = _ + _ * x^m
    linear_combination w x - v
  have hc : ringChar K ≠ 2 := fun he => by have := FiniteField.even_card_iff_char_two.mp he;omega
  have two : (2:K) ≠ 0 := fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)
  have mo : Odd m := Nat.odd_iff.mpr (by omega)
  have ko := odd_second A (k:=k) da rfl mq hk mo (by intro x;rw [h,h,sym]) two
  refine ⟨hk,?_,ko,second_index A _ da rfl (layer_deg f m 2) mq hk lt ?_ two⟩
  · rw [Nat.odd_iff] at ko mo
    change k<m-1
    omega
  intro x
  rw [h,neg_neg]
  exact (e x).2


theorem prime_standard (prime : Nat.Prime q) (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (eq : 2*(bad f).card=q+3) : Standard f := by
  have cp : ringChar K = q := by
    obtain ⟨n,p,e⟩ := FiniteField.card K (ringChar K)
    exact ((Nat.dvd_prime prime).mp (show ringChar K ∣ q by
      rw [e];apply dvd_pow_self
      intro v;rw [v,pow_zero] at e;exact prime.ne_one e)).resolve_left p.ne_one
  by_contra ne
  obtain ⟨l,h,_,d⟩ := obstruction f z sym eq ne
  rw [cp] at d
  have := Nat.le_of_dvd (by omega) d
  omega

end
end EPDF.Directions
