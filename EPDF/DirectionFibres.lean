import EPDF.DirectionSecant
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

structure Boundary (f : K → K) (m : ℕ) : Prop where
  zero : f 0 = 0
  sym : ∀ x, f (-x) = -f x
  eq : (bad f).card=m+1
  mq : 2*m=Fintype.card K + 1
  hm : 3 ≤ m

def fibre (f : K → K) (t r : K) := univ.filter fun x => proj f t x=r
def line (f : K → K) (t x : K) := fibre f t (proj f t x)
def singles (f : K → K) (t : K) := univ.filter fun x => (line f t x).card=1
def rad (f : K → K) (t : K) := poly (proj f t)-Y^q+Y

@[simp] lemma mem_fibre {r x : K} : x ∈ fibre f t r ↔ proj f t x=r := by simp [fibre]
@[simp] lemma mem_line {x y : K} : y ∈ line f t x ↔ proj f t y=proj f t x := mem_fibre
@[simp] lemma mem_singles {x : K} : x ∈ singles f t ↔ (line f t x).card=1 := by simp [singles]
lemma own (f : K → K) (t x : K) : x ∈ line f t x := mem_line.mpr rfl
lemma in_vals (f : K → K) (t x : K) : proj f t x ∈ vals f t := mem_image_of_mem _ (mem_univ _)
lemma fibre_pos {r : K} (hr : r ∈ vals f t) : 0 < (fibre f t r).card := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  exact card_pos.mpr ⟨x,own _ _ _⟩
lemma total (f : K → K) (t : K) : ∑ r ∈ vals f t, (fibre f t r).card = q := by
  unfold fibre
  rw [sum_card_fiberwise_eq_card_filter univ (vals f t) (proj f t),filter_true_of_mem (fun x _ => in_vals f t x),card_univ]

variable (b : Boundary f m) (ht : t ∈ bad f)
include b in
lemma Boundary.two : (2:K) ≠ 0 := by
  have h := b.mq
  have hc : ringChar K ≠ 2 := fun he => by have := FiniteField.even_card_iff_char_two.mp he;omega
  exact fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)

include b ht in
lemma rad_degree : (rad f t).natDegree = m := by
  have := b.hm
  have := b.mq
  have := b.eq
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le _ _).trans (max_le ((bound f t).trans (by omega)) (by rw [natDegree_X];omega))
  rw [rad,coeff_add,coeff_X,if_neg (by omega),add_zero,coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero]
  exact top_bad f b.eq b.mq b.hm ht

lemma rad_root {r : K} (hr : r ∈ vals f t) : (rad f t).eval r=0 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  rw [rad,eval_add,eval_sub,eval_X,eval_pow,eval_X,FiniteField.pow_card,sub_add_cancel,poly,eval_prod]
  exact prod_eq_zero (mem_univ x) (by simp)

def portion (f : K → K) (t x : K) := (rad f t) /ₘ (Y-C (proj f t x))
def omitOne (f : K → K) (t x : K) := ∏ y ∈ univ.erase x, (Y-C (proj f t y))

lemma portion_mul (f : K → K) (t x : K) :
    rad f t=(Y-C (proj f t x))*portion f t x :=
  by rw [portion,mul_divByMonic_eq_iff_isRoot.mpr (rad_root (in_vals f t x))]

lemma weighted (f : K → K) (t : K) (w : K → K) :
    rad f t * (∑ x, C (w x)*omitOne f t x) =
    poly (proj f t) * (∑ x, C (w x)*portion f t x) := by
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [portion_mul f t x,poly,← mul_prod_erase _ _ hx]
  unfold omitOne
  ring

lemma portion_eval (f : K → K) (t r : K) (hr : r ∈ vals f t) (w : K → K) :
    (∑ x, C (w x)*portion f t x).eval r =
    (∑ x ∈ fibre f t r, w x) * (derivative (rad f t)).eval r := by
  rw [eval_finsetSum,sum_mul,fibre,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [eval_mul,eval_C]
  split
  next e =>
    conv => rhs; rw [portion_mul f t x]
    simp [derivative_mul,e]
  next n =>
    have v := portion_mul f t x
    · have h := rad_root hr
      rw [v,eval_mul,eval_sub,eval_X,eval_C] at h
      rw [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm n)),mul_zero]



structure TypeAt (f : K → K) (t c : K) : Prop where
  nz : c ≠ 0
  formula : rad f t * derivative (poly (proj f t)) = C c * poly (proj f t)

include b ht in
lemma exists_type : ∃ c, TypeAt f t c := by
  obtain ⟨c,n,e⟩ := differential f b.eq b.mq b.hm ht
  rw [derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,sub_zero,sub_add_cancel] at e
  exact ⟨c,n,e⟩

variable {c : K} (a : TypeAt f t c)
include a
lemma parts : ∑ x, portion f t x = C c := by
  have e := weighted f t (fun _ => 1)
  simp only [C_1,one_mul] at e
  have d : derivative (poly (proj f t)) = ∑ x, omitOne f t x := by
    simp only [poly,derivative_prod_finset,derivative_X_sub_C,mul_one,omitOne]
  rw [← d,a.formula,mul_comm (C c)] at e
  exact mul_left_cancel₀ (show poly (proj f t) ≠ 0 from (monic_prod_X_sub_C _ _).ne_zero) e.symm

lemma sizes {r : K} (hr : r ∈ vals f t) :
    ((fibre f t r).card:K)*(derivative (rad f t)).eval r = c := by
  have e := portion_eval f t r hr (fun _ => 1)
  simpa [parts a] using e.symm

lemma sizes_ne {r : K} (hr : r ∈ vals f t) : ((fibre f t r).card:K) ≠ 0 := by
  intro h
  exact a.nz (by rw [← sizes a hr,h,zero_mul])

include b ht in
lemma count_vals : (vals f t).card=m := by
  have d := rad_degree b ht
  have hm := b.hm
  have n : rad f t ≠ 0 := fun h => by rw [h,natDegree_zero] at d;omega
  apply le_antisymm
  · by_contra! h
    exact n (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (vals f t) (fun _ u => rad_root u) (by omega))
  let B := ∏ r ∈ vals f t, (Y-C r)
  have v : rad f t ∣ C c*B := by
    rw [← parts a,sum_mul]
    apply Finset.dvd_sum
    intro x _
    unfold B
    rw [← mul_prod_erase _ _ (in_vals f t x),← mul_assoc,mul_comm (portion f t x),← portion_mul]
    exact dvd_mul_right _ _
  have bn : B ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
  have h := natDegree_le_of_dvd v (mul_ne_zero (C_ne_zero.mpr a.nz) bn)
  rw [d,natDegree_mul (C_ne_zero.mpr a.nz) bn,natDegree_C,zero_add] at h
  simpa [B] using h


omit a in
lemma drad (f : K → K) (t : K) :
    derivative (rad f t)=derivative (poly (proj f t))+1 := by
  rw [rad,derivative_add,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,
      zero_mul,sub_zero,derivative_X]

omit a in
lemma nonsingle {x : K} (h : x ∉ singles f t) :
    (derivative (poly (proj f t))).eval (proj f t x)=0 := by
  rw [point]
  obtain ⟨y,hy,n⟩ : ∃ y ∈ line f t x, y≠x := by
    by_contra! r
    exact h (mem_singles.mpr (card_eq_one.mpr ⟨x,eq_singleton_iff_unique_mem.mpr ⟨own _ _ _,r⟩⟩))
  exact prod_eq_zero (mem_erase.mpr ⟨n,mem_univ _⟩) (sub_eq_zero.mpr (mem_line.mp hy).symm)

lemma residue {r : K} (hr : r ∈ vals f t) (h : (fibre f t r).card ≠ 1) :
    ((fibre f t r).card:K)=c := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  have v := sizes a (in_vals f t x)
  rw [drad,eval_add,nonsingle (x:=x) (by rw [mem_singles];exact h),eval_one,zero_add,mul_one] at v
  exact v

lemma pencil_value (x : K) :
    (pencil f x).eval t = if x ∈ singles f t then 1-c else 0 := by
  have u := pencil_eval f x t
  split
  next v =>
    have e := sizes a (in_vals f t x)
    rw [show (fibre f t (proj f t x)).card=1 from mem_singles.mp v,
      Nat.cast_one,one_mul,drad,eval_add,eval_one] at e
    linear_combination u-e
  next v => rw [nonsingle v] at u;exact neg_eq_zero.mp u.symm

include b ht in
lemma types : c=2 ∨ 2*c=1 := by
  let P := poly (proj f t)
  let A := rad f t
  have e := congrArg derivative (congrArg derivative a.formula)
  simp only [derivative_mul,derivative_add,derivative_C,zero_mul,zero_add,drad,derivative_one,add_zero] at e
  have r (x : K) (hx : x ∈ vals f t) :
      (3*(derivative A).eval x-1-c)*(derivative (derivative A)).eval x=0 := by
    have h := congrArg (eval x) e
    simp only [eval_add,eval_mul,rad_root hx,zero_mul,eval_one,eval_C] at h
    simp only [A,drad,derivative_add,derivative_one,add_zero,eval_add,eval_one]
    linear_combination h
  have h1 := b.hm
  have h2 := b.mq
  have da : A.natDegree=m := rad_degree b ht
  have an : A≠0 := fun v => by rw [v,natDegree_zero] at da;omega
  have ca := leadingCoeff_ne_zero.mpr an
  rw [leadingCoeff,da] at ca
  have u : (2:K)*m=1 := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,h2,Nat.cast_add,Nat.cast_card_eq_zero,Nat.cast_one,zero_add]
  have l : (m:K)≠0 := fun v => one_ne_zero (by rw [← u,v,mul_zero])
  have j : ((m-1:ℕ):K)≠0 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    intro v
    exact (one_ne_zero : (1:K) ≠ 0) (by linear_combination u-2*v)
  by_contra! v
  have w : derivative (derivative A)=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (vals f t)
    · intro x hx
      refine (mul_eq_zero.mp (r x hx)).resolve_left ?_
      have g := sizes a hx
      by_cases o : (fibre f t x).card=1
      · rw [o,Nat.cast_one,one_mul] at g
        change (derivative A).eval x=c at g
        rw [g]
        exact fun h => v.2 (by linear_combination h)
      rw [residue a hx o] at g
      have j : (derivative A).eval x=1 := mul_left_cancel₀ a.nz (by rw [mul_one];exact g)
      rw [j]
      exact fun h => v.1 (by linear_combination -h)
    rw [count_vals b ht a]
    have := natDegree_derivative_le A
    have := natDegree_derivative_le (derivative A)
    omega
  have z := coeff_derivative (derivative A) (m-2)
  rw [w,coeff_zero,coeff_derivative,← Nat.cast_succ,← Nat.cast_succ,
    Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m-2+1=m-1 by omega,show m-1+1=m by omega] at z
  exact mul_ne_zero (mul_ne_zero ca l) j z.symm


end
end EPDF.Directions
