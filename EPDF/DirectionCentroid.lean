import EPDF.DirectionFibres
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

set_option maxHeartbeats 500000 in
omit [Fintype K] in
lemma weighted_coeff (f : K → K) (s : Finset K) (i : ℕ) :
    (∑ x ∈ s, C (C x)*R f (s.erase x)).coeff i = -derivative ((R f s).coeff i) := by
  induction s using Finset.induction_on generalizing i with
  | empty => cases i <;> simp [R,coeff_one]
  | @insert a s ha ih =>
    let v := C a*Y-C (f a)
    have r : R f (insert a s) = Y*R f s-C v*R f s := by
      rw [R,prod_insert ha,sub_mul];rfl
    have e : (∑ x ∈ insert a s, C (C x)*R f ((insert a s).erase x)) =
        C (C a)*R f s+(Y-C v)*(∑ x ∈ s, C (C x)*R f (s.erase x)) := by
      rw [sum_insert ha,erase_insert ha,mul_sum]
      refine congrArg (fun z : K[X][X] => C (C a)*R f s + z) ?_
      refine sum_congr rfl fun x hx => ?_
      rw [erase_insert_of_ne (show a≠x from fun u => ha (u.symm ▸ hx)),R,
          prod_insert (show a ∉ s.erase x from fun h => ha (mem_of_mem_erase h))]
      exact mul_left_comm _ _ _
    rw [e,sub_mul,r]
    have w : derivative v=C a := by simp [v]
    cases i <;> simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,ih,
      derivative_sub,derivative_mul,w,map_zero] <;> ring

lemma weighted_bound (b : Boundary f m) (t : K) :
    (∑ x, C x*omitOne f t x).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have v := congrArg (eval t) (weighted_coeff f univ i)
  have e : derivative ((R f univ).coeff i)=0 := by
    have := b.eq
    have := b.hm
    by_cases d : i < q
    · change derivative (row f i)=0
      rw [row_zero f (by omega) d (by omega),map_zero]
    have r := (monic_prod_X_sub_C (fun x => C x*Y-C (f x)) univ).coeff_natDegree
    rw [natDegree_finsetProd_X_sub_C_eq_card,card_univ] at r
    by_cases h : i=q
    · rw [h,R,r,derivative_one]
    rw [coeff_eq_zero_of_natDegree_lt (show (R f univ).natDegree < i by
      rw [R,natDegree_finsetProd_X_sub_C_eq_card,card_univ];omega),map_zero]
  rw [e,neg_zero,eval_zero] at v
  change (evalRingHom t) _ = _ at v
  rw [← coeff_map] at v
  have h (x : K) : (R f (univ.erase x)).map (evalRingHom t)=omitOne f t x := by
    simp [R,Polynomial.map_prod,omitOne,proj,mul_comm (C t)]
  rw [Polynomial.map_sum] at v
  simp only [Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,eval_C,h] at v
  exact v

lemma centroid (b : Boundary f m) (ht : t ∈ bad f) {c : K} (a : TypeAt f t c) :
    ∃ u : K, ∀ r ∈ vals f t, ∑ x ∈ fibre f t r, x = (fibre f t r).card * (u*r) := by
  let B := ∑ x, C x*portion f t x
  have v := weighted f t (fun x => x)
  have d : B.natDegree ≤ 1 := by
    by_cases n : B=0
    · simp [n]
    have h := natDegree_mul_le_of_le (rad_degree b ht).le (weighted_bound b t)
    rw [v,natDegree_mul (show poly (proj f t) ≠ 0 from (monic_prod_X_sub_C _ _).ne_zero) n,
      poly,natDegree_finsetProd_X_sub_C_eq_card,card_univ] at h
    have := b.mq
    omega
  have z : (0:K) ∈ vals f t := by simpa [proj,b.zero] using in_vals f t 0
  have s : ∑ x ∈ fibre f t 0, x = 0 := by
    have g (x : K) (h : x ∈ fibre f t 0) : -x ∈ fibre f t 0 := by
      rw [mem_fibre,proj,b.sym,mul_neg]
      rw [mem_fibre,proj] at h
      linear_combination -h
    have h : ∑ x ∈ fibre f t 0, x = ∑ x ∈ fibre f t 0, -x :=
      sum_bij (fun x _ => -x) g (fun _ _ _ _ e => neg_injective e)
        (fun x hx => ⟨-x,g x hx,neg_neg _⟩) (by simp)
    rw [sum_neg_distrib] at h
    exact (mul_eq_zero.mp (show 2*(∑ x ∈ fibre f t 0, x)=0 by linear_combination h)).resolve_left b.two
  have bz : B.coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero,show B=_ from rfl,portion_eval f t 0 z (fun x => x),s,zero_mul]
  refine ⟨B.coeff 1/c, fun r hr => ?_⟩
  have e := portion_eval f t r hr (fun x => x)
  change B.eval r = _ at e
  rw [B.as_sum_range_C_mul_X_pow' (show B.natDegree < 2 from Nat.lt_succ_of_le d)] at e
  simp only [sum_range_succ,sum_range_zero,bz,C_0,zero_mul,zero_add,pow_one,eval_mul,eval_C,eval_X] at e
  have cn := a.nz
  field_simp
  linear_combination -(fibre f t r).card * e - (∑ x ∈ fibre f t r, x) * (sizes a hr)



end
end EPDF.Directions
