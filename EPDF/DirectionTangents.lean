import EPDF.DirectionAxis
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

def tang (f : K → K) (x : K) := (bad f).filter fun t => x ∈ singles f t
def fast (f : K → K) (x : K) := (tang f x).filter fun t => TypeAt f t 2
def slow (f : K → K) (x : K) := (tang f x).filter fun t => ¬ TypeAt f t 2
lemma good_pencil (h : t ∈ good f) (x : K) : (pencil f x).eval t=1 := by
  have e := pencil_eval f x t
  rw [good_poly _ _ h,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,
    zero_mul,derivative_X,zero_sub,eval_neg,eval_one] at e
  exact neg_injective e.symm

lemma pencil_sum (f : K → K) (x : K) : ∑ t, (pencil f x).eval t = -1 := by
  let P := pencil f x
  have d : P.natDegree=q-1 := by simp [P,pencil]
  have v : P.coeff (q-1)=1 := by
    rw [← d]
    exact (monic_prod_X_sub_C _ _).coeff_natDegree
  have qp := Fintype.one_lt_card (α:=K)
  change ∑ t, P.eval t = _
  rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < q by omega)]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [sum_comm,sum_eq_single_of_mem (q-1) (mem_range.mpr (by omega))]
  · simp only [v,one_mul]
    rw [← add_sum_erase _ _ (mem_univ (0:K)),zero_pow (by omega : q-1≠0),zero_add]
    have h : ∑ t ∈ univ.erase (0:K), t^(q-1)= ∑ _t ∈ univ.erase (0:K), (1:K) :=
      sum_congr rfl (fun t ht => FiniteField.pow_card_sub_one_eq_one t (mem_erase.mp ht).1)
    rw [h,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,mul_one,
      Nat.cast_sub (by omega),Nat.cast_card_eq_zero,Nat.cast_one,zero_sub]
  intro i hi n
  have := mem_range.mp hi
  rw [← mul_sum,FiniteField.sum_pow_lt_card_sub_one K i (by omega),mul_zero]

lemma slow_info (b : Boundary f m) (s : Small f) (ht : t ∈ bad f) (h : ¬TypeAt f t 2) :
    TypeAt f t 3 ∧ 4*(singles f t).card=q+3 ∧ (5:K)=0 ∧
    ∀ r ∈ vals f t, (fibre f t r).card=1 ∨ (fibre f t r).card=3 := by
  obtain ⟨c,a⟩ := exists_type b ht
  have n : c≠2 := fun v => h (v ▸ a)
  obtain ⟨v,rfl,r⟩ := count_other b s ht a n
  have e := (types b ht a).resolve_left n
  exact ⟨a,v,by linear_combination e,r⟩

lemma weight_tang (b : Boundary f m) (s : Small f) (x : K) :
    ((fast f x).card:K)+2*(slow f x).card=(good f).card+1 := by
  have g : ∑ t ∈ good f, (pencil f x).eval t = ((good f).card:K) := by
    rw [sum_congr rfl (g:=fun _ => (1:K)) (fun t h => good_pencil h x),sum_const,nsmul_eq_mul,mul_one]
  have a : ∑ t ∈ bad f, (pencil f x).eval t = ∑ t ∈ tang f x, (pencil f x).eval t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht n
    obtain ⟨c,a⟩ := exists_type b ht
    rw [pencil_value a,if_neg (fun v => n (mem_filter.mpr ⟨ht,v⟩))]
  have v : ∑ t ∈ fast f x, (pencil f x).eval t = -((fast f x).card:K) := by
    rw [sum_congr rfl (g:=fun _ => (-1:K)) (fun t h => by
      obtain ⟨r,w⟩ := mem_filter.mp h
      rw [pencil_value w,if_pos (mem_filter.mp r).2];ring),sum_const,nsmul_eq_mul];ring
  have w : ∑ t ∈ slow f x, (pencil f x).eval t = -2*((slow f x).card:K) := by
    rw [sum_congr rfl (g:=fun _ => (-2:K)) (fun t h => by
      obtain ⟨r,w⟩ := mem_filter.mp h
      obtain ⟨ht,hx⟩ := mem_filter.mp r
      rw [pencil_value (slow_info b s ht w).1,if_pos hx];ring),sum_const,nsmul_eq_mul];ring
  have u := sum_add_sum_compl (good f) (fun t => (pencil f x).eval t)
  rw [pencil_sum,g,← show bad f=(good f)ᶜ from rfl,a,
    ← sum_filter_add_sum_filter_not (tang f x) (fun t => TypeAt f t 2)] at u
  change ((good f).card:K)+((∑ t ∈ fast f x, (pencil f x).eval t)+(∑ t ∈ slow f x, (pencil f x).eval t)) = -1 at u
  rw [v,w] at u
  linear_combination -u

lemma fast_le (b : Boundary f m) (s : Small f) (na : ¬∀ x y, f (x+y)=f x+f y)
    {x : K} (n : x≠0) : (fast f x).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht v hv
  obtain ⟨h,a⟩ := mem_filter.mp ht
  obtain ⟨h',a'⟩ := mem_filter.mp hv
  obtain ⟨e,w⟩ := mem_filter.mp h
  obtain ⟨e',w'⟩ := mem_filter.mp h'
  exact unique_two b s na n e e' a a' w w'

lemma twice_good (b : Boundary f m) : 2*(((good f).card:K)+1) = -1 := by
  have := b.eq
  have := b.mq
  have := partition f
  rw [← Nat.cast_one (R:=K),← Nat.cast_add,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,
    show 2*((good f).card+1)=q-1 by omega,Nat.cast_sub (by omega),Nat.cast_card_eq_zero,Nat.cast_one,zero_sub]


lemma line_at (b : Boundary f m) (x a : K) : x ∈ line f a 0 ↔ f x=a*x := by
  simp [proj,b.zero,sub_eq_zero,eq_comm]

lemma no_half_single (b : Boundary f m) (s : Small f) {x : K} (h : (slow f x).card=0) :
    (fast f x).card≠0 := by
  intro n
  have e := weight_tang b s x
  rw [n,h,Nat.cast_zero,mul_zero,add_zero] at e
  have v := twice_good b
  rw [← e,mul_zero] at v
  exact one_ne_zero (neg_eq_zero.mp v.symm)

lemma five_many (b : Boundary f m) (s : Small f) (five : (5:K)=0) (x : K)
    (le : (fast f x).card≤1) :
    0 < (slow f x).card ∧ ((fast f x).card=1 → 3 ≤ (slow f x).card) := by
  have w := weight_tang b s x
  have y := twice_good b
  rw [← w] at y
  have z : (fast f x).card=1 → 3 ≤ (slow f x).card := by
    intro e
    rw [e,Nat.cast_one] at y
    by_contra! r
    have k : (slow f x).card=0 ∨ (slow f x).card=1 ∨ (slow f x).card=2 := by omega
    rcases k with k|k|k <;> rw [k] at y <;> push_cast at y
    · exact b.two (by linear_combination five-y)
    · exact b.two (by linear_combination y-five)
    · exact (one_ne_zero : (1:K)≠0) (by linear_combination y-2*five)
  refine ⟨?_,z⟩
  by_contra! n
  have j := no_half_single b s (Nat.eq_zero_of_le_zero n)
  have := z (by omega)
  omega


end
end EPDF.Directions
