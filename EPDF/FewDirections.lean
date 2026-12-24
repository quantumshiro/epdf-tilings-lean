import EPDF.DirectionGap
namespace EPDF.Directions
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable (f : K → K) {p : ℕ} [hp : Fact p.Prime] [CharP K p]

lemma many {j : ℕ} (hi : 1 < j) (hj : j < q) (u : K) (h : (poly (proj f u)).coeff j ≠ 0) :
    j < (univ.filter fun t => (poly (proj f t)).coeff j ≠ 0).card := by
  let S := univ.filter fun t => (poly (proj f t)).coeff j ≠ 0
  by_contra! a
  have e : row f j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Sᶜ
    · intro i h
      rw [eval_row];simpa [S] using h
    have l := card_add_card_compl S
    change S.card ≤ j at a
    exact (row_degree f hi hj).trans_lt (by omega)
  exact h (by rw [← eval_row,e,eval_zero])

lemma light {j : ℕ} (hi : 1 < j) (hj : j < q) (u : K) (h : (poly (proj f u)).coeff j ≠ 0) :
    ∃ t ∈ bad f, (poly (proj f t)).coeff j ≠ 0 ∧ j*(width f t-1) < q := by
  let S := univ.filter fun t => (poly (proj f t)).coeff j ≠ 0
  have l : j < S.card := many f hi hj u h
  obtain ⟨t,ht,min⟩ := exists_min_image S (width f) ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have nz := (mem_filter.mp ht).2
  refine ⟨t,mem_compl.mpr (fun g => nz ?_),nz,?_⟩
  · rw [good_poly f _ g]
    simp [coeff_X_pow,coeff_X,show j ≠ q by omega,show 1 ≠ j by omega]
  have w : S.card*(width f t-1) ≤ q-1 := by
    rw [← weight_sum f,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ S))
    exact sum_le_sum fun i h => Nat.sub_le_sub_right (min _ h) _
  have qp := Fintype.card_pos (α:=K)
  exact ((Nat.mul_le_mul_right _ l.le).trans w).trans_lt (by omega)

include hp in
theorem sparse (odd : Odd q) (few : 2*(bad f).card ≤ q+2) (t : K) :
    Sparse p 0 (poly (proj f t)) := by
  obtain ⟨e,_,qe⟩ := FiniteField.card K p
  have qp := Fintype.one_lt_card (α:=K)
  let S := (range q).filter fun i => 1 < i ∧ ¬Power p i ∧ ∃ y, (poly (proj f y)).coeff i ≠ 0
  have high (x : K) (i : ℕ) (np : ¬Power p i) (ge : q≤ i) :
      (poly (proj f x)).coeff i = 0 := by
    have ne : q ≠ i := fun h => np ⟨e,h.symm.trans qe⟩
    exact coeff_eq_zero_of_natDegree_lt (by simp [poly];omega)
  intro i hi np
  by_cases g : q ≤ i
  · exact high _ i np g
  by_contra h
  have bi : 1 < i := by
    by_contra! l
    exact np ⟨0,by rw [pow_zero];omega⟩
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),bi,np,t,h⟩⟩
  let j := S.max' ne
  obtain ⟨l,hj,nn,u,hu⟩ := mem_filter.mp (max'_mem S ne)
  change 1 < j at hj
  change ¬Power p j at nn
  have jq : j < q := mem_range.mp l
  obtain ⟨v,hv,nz,size⟩ := light f hj jq u hu
  let A := ∏ a ∈ vals f v, (Y - C a)
  obtain ⟨num,eq⟩ := shape f (flat f few) v
  have deg : A.natDegree = (vals f v).card := natDegree_finsetProd_X_sub_C_eq_card _ id
  have card : A.natDegree*width f v = q := by rw [deg,num]
  have big : 3 ≤ width f v := by
    have w := wide f (flat f few) hv
    by_contra! sm
    rw [show width f v=2 by omega,mul_two] at card
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨d,_,dg⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show A.natDegree ∣ p^(e:ℕ) from ⟨width f v,qe.symm.trans card.symm⟩)
  obtain ⟨b,_,bw⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show width f v ∣ p^(e:ℕ) from ⟨A.natDegree,by rw [mul_comm,card,qe]⟩)
  let P := poly (proj f v)
  have top : Sparse p j P := by
    intro k hk nk
    by_cases w : q ≤ k
    · exact high v k nk w
    by_contra z
    have m : k ≤ j := le_max' S k (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,nk,v,z⟩)
    omega
  have pe : P = A^(p^b) := by rw [← bw];exact eq
  have av : A ∣ P := by rw [pe]; exact dvd_pow_self _ (pow_pos hp.out.pos b).ne'
  have dv : A ∣ Y^q-(Y:K[X]) := by
    rw [← field_poly]; exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  rw [bw] at big card size
  apply gap A (monic_prod_X_sub_C _ _) dg big hj nn (by rw [card];exact size)
    (by rw [← pe];exact top) (P-Y^q+Y)
  · rw [sub_add];exact dvd_sub av dv
  · rw [derivative_add,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,
      derivative_X,flat f few v hv,sub_zero,zero_add]
  · rw [card]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt ((bound f v).trans_lt (by omega)) (by rw [natDegree_X];omega))
  · intro k hk nk
    simp [coeff_X_pow,coeff_X,top _ hk nk,show k≠q from fun a => nk ⟨e,a.trans qe⟩,show 1≠k by omega]
  · simpa [P,coeff_X_pow,coeff_X,show j ≠ q by omega,show 1≠j by omega] using nz


lemma projections (a z : K) (hits : ∀ t, ∃ x, proj f t x = t*a-z) : f a=z := by
  by_contra h
  let S := (univ.erase a).image fun x => (f x-z)/(x-a)
  have all : univ ⊆ S := by
    intro t _
    obtain ⟨x,hx⟩ := hits t
    unfold proj at hx
    have ne : x≠a := by
      rintro rfl
      exact h (sub_right_inj.mp hx)
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,mem_univ _⟩,
      (div_eq_iff (sub_ne_zero.mpr ne)).mpr (by linear_combination -hx)⟩
  have e := (card_le_card all).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),card_univ] at e
  have := Fintype.card_pos (α:=K)
  omega

theorem additive (odd : Odd q) (few : 2*(bad f).card ≤ q+2) (z : f 0=0) (x y : K) :
    f (x+y)=f x+f y := by
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  apply projections
  intro t
  let P := poly (proj f t)
  have root (a : K) : P.eval (proj f t a)=0 := by
    rw [show P=poly (proj f t) from rfl,poly,eval_prod]
    exact prod_eq_zero (mem_univ a) (by simp)
  have zero : P.coeff 0 = 0 := by simpa [proj,z,coeff_zero_eq_eval_zero] using root 0
  have add (a b : K) : P.eval (a+b)=P.eval a+P.eval b := by
    simp only [eval_eq_sum,Polynomial.sum_def,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have nz := mem_support_iff.mp hi
    have power : Power p i := by
      by_contra n
      exact nz (sparse (p:=p) f odd few t i (Nat.pos_of_ne_zero (by rintro rfl; contradiction)) n)
    obtain ⟨e,rfl⟩ := power
    rw [add_pow_expChar_pow,mul_add]
  have e : P.eval (t*(x+y)-(f x+f y))=0 := by
    rw [show t*(x+y)-(f x+f y) = proj f t x + proj f t y by unfold proj;ring,add,root,root,add_zero]
  simp [P,poly,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero] at e
  exact e.imp fun _ h => h.symm

theorem lower (odd : Odd q) (z : f 0=0) (nonadd : ¬∀ x y, f (x+y)=f x+f y) :
    q+3 ≤ 2*(bad f).card := by
  by_contra! h
  exact nonadd (additive f odd (by omega) z)

end EPDF.Directions
