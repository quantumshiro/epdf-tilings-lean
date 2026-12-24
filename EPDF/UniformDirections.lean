import EPDF.Redei
namespace EPDF.Directions
open Polynomial Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable (f : K → K)

lemma point (u : K → K) (x : K) :
    (derivative (poly u)).eval (u x) = ∏ y ∈ univ.erase x, (u x-u y) := by
  rw [poly,← mul_prod_erase _ _ (mem_univ x),derivative_mul]
  simp [eval_prod]

lemma distinct (u : K → K) (h : poly u = Y^q-Y) : Function.Injective u := by
  intro x y he
  by_contra e
  have a := point u x
  rw [h,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,derivative_X,
    prod_eq_zero (f:=fun j => u x-u j) (mem_erase.mpr ⟨Ne.symm e,mem_univ y⟩) (sub_eq_zero.mpr he)] at a
  simp at a

lemma divides (u : K → K) : poly u ∣ (poly u-Y^q+Y)*derivative (poly u) := by
  have l : poly u ∣ (Y^q-Y)*derivative (poly u) := by
    rw [poly,derivative_prod_finset,mul_sum]
    refine Finset.dvd_sum fun x hx => ?_
    have a : Y-C (u x) ∣ Y^q-Y := dvd_iff_isRoot.mpr (by simp [IsRoot,FiniteField.pow_card])
    rw [← mul_prod_erase _ _ hx,derivative_X_sub_C,mul_one]
    exact mul_dvd_mul a dvd_rfl
  rw [sub_add,sub_mul]
  exact dvd_sub (dvd_mul_right _ _) l

def Flat := ∀ t ∈ bad f, derivative (poly (proj f t)) = 0

theorem flat_of_small {t : K} (ht : t ∈ bad f)
    (small : 2*(poly (proj f t)-Y^q).natDegree ≤ q) :
    derivative (poly (proj f t)) = 0 := by
  let P := poly (proj f t)
  let n := max 1 (P-Y^q).natDegree
  have qp := Fintype.one_lt_card (α:=K)
  have a : P-Y^q+Y ≠ 0 := by
    intro eq
    have e : P = Y^q-Y := by linear_combination eq
    exact (mem_compl.mp ht) (mem_filter.mpr ⟨mem_univ _,distinct _ e⟩)
  have b : (P-Y^q+Y).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (le_max_right _ _) (by simp [n]))
  have c : (derivative P).natDegree ≤ n-1 := by
    have v := natDegree_derivative_le (P-Y^q)
    rw [derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,sub_zero] at v
    exact v.trans (Nat.sub_le_sub_right (le_max_right _ _) 1)
  by_contra h
  have d := (natDegree_le_of_dvd (divides (proj f t)) (mul_ne_zero a h)).trans
    (natDegree_mul_le_of_le b c)
  change P.natDegree ≤ n+(n-1) at d
  rw [show P.natDegree = q by simp [P,poly]] at d
  unfold n P at d
  omega

theorem flat (few : 2*(bad f).card ≤ q+2) : Flat f := by
  intro t h
  apply flat_of_small f h
  have := bound f t
  have := Fintype.one_lt_card (α:=K)
  omega

def slope (x y : K) := (f x-f y)/(x-y)
def pencil (x : K) := ∏ y ∈ univ.erase x, (Y-C (slope f x y))

lemma pencil_eval (x t : K) :
    (derivative (poly (proj f t))).eval (proj f t x) = -(pencil f x).eval t := by
  have r := point (fun x : K => x) x
  rw [poly,field_poly,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,
      derivative_X] at r
  simp only [zero_sub,eval_neg,eval_one] at r
  rw [point,pencil,eval_prod,← neg_one_mul, r,← prod_mul_distrib]
  refine prod_congr rfl fun y hy => ?_
  have n := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
  simp only [eval_sub,eval_X,eval_C,proj,slope]
  field_simp
  ring

theorem constant_pencil (few : Flat f) (x y : K) :
    pencil f x = pencil f y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
  · intro t _
    have a := pencil_eval f x t
    have b := pencil_eval f y t
    rw [eval_sub]
    by_cases h : t ∈ good f
    · rw [good_poly f t h,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,
        derivative_X,zero_sub,eval_neg,eval_one] at a b
      exact sub_eq_zero.mpr (neg_injective (a.symm.trans b))
    rw [few t (mem_compl.mpr h),eval_zero] at a b
    exact sub_eq_zero.mpr (neg_injective (a.symm.trans b))
  refine (natDegree_sub_le _ _).trans_lt ?_
  simp [pencil]
  have := Fintype.card_pos (α:=K)
  omega


omit [Fintype K] in
lemma mult (s : Finset K) (g : K → K) (t : K) :
    rootMultiplicity t (∏ x ∈ s, (Y - C (g x))) = (s.filter fun x => t=g x).card := by
  rw [card_filter]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (monic_prod_X_sub_C _ _).ne_zero),
        rootMultiplicity_X_sub_C,ih,sum_insert ha]

def width (t : K) := (univ.filter fun x => proj f t x = proj f t 0).card
def vals (t : K) := univ.image (proj f t)

lemma count_line (t x : K) :
    (univ.filter fun y => proj f t y = proj f t x).card = 1+rootMultiplicity t (pencil f x) := by
  rw [pencil,mult,card_filter,← add_sum_erase _ _ (mem_univ x),if_pos rfl,card_filter]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have e : proj f t y = proj f t x ↔ t=slope f x y := by
    rw [slope,eq_div_iff (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1))]
    unfold proj
    constructor <;> intro h <;> linear_combination -h
  simp only [e]

lemma uniform (few : Flat f) {t a : K} (ha : a ∈ vals f t) :
    (univ.filter fun x => proj f t x = a).card = width f t := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [width,count_line,count_line,constant_pencil f few x 0]

theorem shape (few : Flat f) (t : K) :
    (vals f t).card * width f t = q ∧
    poly (proj f t) = (∏ a ∈ vals f t, (Y-C a))^width f t := by
  have m (x) (_ : x ∈ univ) : proj f t x ∈ vals f t := mem_image_of_mem _ (mem_univ _)
  constructor
  · rw [← sum_const_nat (fun a ha => uniform f few (t:=t) (a:=a) ha),
      sum_card_fiberwise_eq_card_filter univ (vals f t) (proj f t),filter_true_of_mem m,card_univ]
  rw [poly,← prod_fiberwise_of_maps_to m,← prod_pow]
  refine prod_congr rfl fun a ha => ?_
  rw [← uniform f few ha,← prod_const]
  exact prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma width_pos (t : K) : 0 < width f t := by rw [width,count_line];omega

lemma weight_sum : ∑ t, (width f t-1) = q-1 := by
  simp only [width,count_line,pencil,mult,Nat.add_sub_cancel_left]
  have e := sum_card_fiberwise_eq_card_filter (univ.erase (0:K)) univ (slope f 0)
  simpa [eq_comm] using e

lemma wide (few : Flat f) {t : K} (h : t ∈ bad f) : 1 < width f t := by
  by_contra! small
  have e : width f t = 1 := by have := width_pos f t; omega
  have a := (shape f few t).1
  rw [e,mul_one] at a
  apply mem_compl.mp h
  rw [good,mem_filter]
  refine ⟨mem_univ _,?_⟩
  have b : (univ.image (proj f t)).card = (univ : Finset K).card := by rw [card_univ];exact a
  exact fun _ _ eq => card_image_iff.mp b (mem_univ _) (mem_univ _) eq
end
end EPDF.Directions
