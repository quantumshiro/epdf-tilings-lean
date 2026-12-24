import EPDF.DirectionEquality
namespace EPDF.Directions
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable (f : K → K)

lemma full_secant (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (eq : 2*(bad f).card=q+3) {a : K} (wide : 2*width f a=q+1) : Two f := by
  let S := univ.filter fun x => f x=a*x
  have sw : S.card = width f a := by
    unfold S width
    congr 1
    ext x
    simp [proj,z,sub_eq_zero,eq_comm]
  have qp := Fintype.one_lt_card (α:=K)
  have ha : a ∈ bad f := by
    by_contra n
    have t := (mem_filter.mp (notMem_compl.mp n : a ∈ good f)).2
    have b : S ⊆ {0} := by
      intro x hx
      exact mem_singleton.mpr (t (by simp [proj,z,(mem_filter.mp hx).2]))
    have := card_le_card b
    rw [card_singleton] at this
    omega
  have hneg (x : K) (hx : x ∈ S) : -x ∈ S := mem_filter.mpr ⟨mem_univ _,
    by rw [sym,(mem_filter.mp hx).2,mul_neg]⟩
  have ss : ∑ x ∈ S, x = 0 := by
    have h : ∑ x ∈ S, x = ∑ x ∈ S, -x :=
      sum_bij (fun x _ => -x) hneg (fun _ _ _ _ e => neg_injective e)
        (fun x hx => ⟨-x,hneg x hx,neg_neg _⟩) (by simp)
    rw [sum_neg_distrib] at h
    have hc : ringChar K ≠ 2 := fun he => by have := FiniteField.even_card_iff_char_two.mp he;omega
    have two : (2:K) ≠ 0 := fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)
    exact (mul_eq_zero.mp (show 2*(∑ x ∈ S, x)=0 by linear_combination h)).resolve_left two
  let D := (bad f).erase a
  let r := ∑ t ∈ D, (t-a)⁻¹
  have v (y : K) (hy : f y ≠ a*y) : r*(f y-a*y)=S.card*y := by
    have n (x) (hx : x ∈ S) : x≠y := fun e => hy (e ▸ (mem_filter.mp hx).2)
    have w (x) (hx : x ∈ S) : (slope f y x-a)*(y-x)=f y-a*y := by
      rw [slope,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (n x hx).symm),(mem_filter.mp hx).2]
      ring
    have u (x) (hx : x ∈ S) : slope f y x-a ≠ 0 := fun e =>
      sub_ne_zero.mpr hy (by rw [← w x hx,e,zero_mul])
    have inj : Set.InjOn (slope f y) S := by
      intro x hx t ht e
      have h := w x hx
      rw [e] at h
      exact sub_right_injective (mul_left_cancel₀ (u t ht) (h.trans (w t ht).symm))
    have d : S.image (slope f y) = D := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_erase.mpr ⟨sub_ne_zero.mp (u x hx),(slope_iff _ _).mpr ⟨y,x,(n x hx).symm,rfl⟩⟩
      rw [card_image_of_injOn inj,show D = _ from rfl,card_erase_of_mem ha]
      omega
    unfold r
    rw [← d,sum_image inj,sum_mul]
    calc
      _ = ∑ x ∈ S, (y-x) := sum_congr rfl fun x hx => by rw [← w x hx,inv_mul_cancel_left₀ (u x hx)]
      _ = _ := by rw [sum_sub_distrib,ss,sub_zero,sum_const,nsmul_eq_mul]
  by_cases h : r=0
  · have c : (S.card:K)≠0 := by
      have t : (2:K)*S.card=1 := by
        rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,show 2*S.card=q+1 by omega,
            Nat.cast_add,Nat.cast_card_eq_zero,Nat.cast_one,zero_add]
      exact fun e => one_ne_zero (by rw [← t,e,mul_zero])
    refine ⟨a,a,fun y => Or.inl ?_⟩
    by_contra n
    have t := v y n
    rw [h,zero_mul] at t
    have := (mul_eq_zero.mp t.symm).resolve_left c
    exact n (by rw [this,z,mul_zero])
  refine ⟨a,a+S.card/r,fun y => or_iff_not_imp_left.mpr fun n => ?_⟩
  have t := v y n
  field_simp
  linear_combination t

lemma top_bad {m : ℕ} (eq : (bad f).card=m+1) (mq : 2*m=q+1) (hm : 3 ≤ m)
    {a : K} (ha : a ∈ bad f) : (poly (proj f a)).coeff m ≠ 0 := by
  intro h
  have e : row f m = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert a (good f))
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · rw [eval_row];exact h
      rw [eval_row,good_poly _ _ ht]
      simp [coeff_X_pow,coeff_X,show m ≠ q by omega,show 1 ≠ m by omega]
    rw [card_insert_of_notMem (mem_compl.mp ha)]
    have := partition f
    exact (row_degree f (by omega) (by omega)).trans_lt (by omega)
  have d := layer_top f eq mq hm
  have l := leadingCoeff_ne_zero.mpr (show layer f m 1 ≠ 0 by intro u;rw [u,natDegree_zero] at d;omega)
  apply l
  rw [leadingCoeff,d,layer,finsetSum_coeff,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one,W,coeff_add,coeff_sub,coeff_X_pow,
        if_neg (show m≠q by omega),sub_zero,coeff_C_mul,coeff_X,if_neg (by omega),mul_zero,add_zero]
    change (row f m).coeff _=0
    rw [e,coeff_zero]
  intro i _ hi
  simp [coeff_C_mul,coeff_X_pow,Ne.symm hi]

lemma differential {m : ℕ} (eq : (bad f).card=m+1) (mq : 2*m=q+1) (hm : 3 ≤ m)
    {a : K} (ha : a ∈ bad f) :
    let Z := poly (proj f a)-Y^q
    ∃ c : K, c≠0 ∧ (Z+Y)*derivative Z=C c*(Z+Y^q) := by
  let P := poly (proj f a)
  let Z := P-Y^q
  have n : Z.coeff m≠0 := by
    rw [show Z=_ from rfl,coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero]
    exact top_bad f eq mq hm ha
  have d : Z.natDegree ≤ m := (bound f a).trans (by omega)
  have v : derivative Z=derivative P := by
    rw [show Z=_ from rfl,derivative_sub,derivative_X_pow,Nat.cast_card_eq_zero,C_0,zero_mul,sub_zero]
  have mn : (m:K)≠0 := by
    have t : (2:K)*m=1 := by
      rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,mq,Nat.cast_add,Nat.cast_card_eq_zero,Nat.cast_one,zero_add]
    exact fun e => one_ne_zero (by rw [← t,e,mul_zero])
  have nd : derivative Z ≠ 0 := by
    intro e
    have r := coeff_derivative Z (m-1)
    rw [e,coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at r
    exact mul_ne_zero n mn r.symm
  have nz : Z+Y ≠ 0 := by
    intro e
    have r := coeff_add Z Y m
    rw [e,coeff_zero,coeff_X,if_neg (by omega),add_zero] at r
    exact n r.symm
  have b : P ∣ (Z+Y)*derivative Z := by rw [v];exact divides _
  obtain ⟨B,t⟩ := b
  have bn : B ≠ 0 := fun u => mul_ne_zero nz nd (by rw [t,u,mul_zero])
  have dp : P.natDegree=q := by simp [P,poly]
  have db : B.natDegree=0 := by
    have h := natDegree_mul_le_of_le
      (show (Z+Y).natDegree ≤ m from (natDegree_add_le _ _).trans (max_le d (by rw [natDegree_X];omega)))
      (natDegree_derivative_le Z)
    have pn : P≠0 := by intro u;rw [u,natDegree_zero] at dp;omega
    rw [t,natDegree_mul pn bn,dp] at h
    omega
  obtain ⟨c,rfl⟩ : ∃ c, B=C c := ⟨_,eq_C_of_natDegree_eq_zero db⟩
  refine ⟨c,fun u => bn (by simp [u]),?_⟩
  change (Z+Y)*derivative Z=C c*(P-Y^q+Y^q)
  rw [t,sub_add_cancel,mul_comm]

lemma jump (Z : K[X]) {m k : ℕ} (mq : 2*m=q+1) (hm : 3 ≤ m)
    (d : Z.natDegree ≤ m) (s : Y^k ∣ Z) (large : m+1 < 2*k)
    {c : K} (cn : c≠0) (e : (Z+Y)*derivative Z=C c*(Z+Y^q)) : Y^m ∣ Z := by
  have j : Y^(k-1) ∣ derivative Z := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_derivative,X_pow_dvd_iff.mp s (i+1) (by omega),zero_mul]
  have l : Y^(m+1) ∣ Z*derivative Z :=
    dvd_trans (pow_dvd_pow _ (show m+1 ≤ k+(k-1) by omega))
      (by rw [pow_add];exact mul_dvd_mul s j)
  have r : Y*derivative Z-C c*Z=0 := by
    have a : Y^(m+1) ∣ Y*derivative Z-C c*Z := by
      rw [show Y*derivative Z-C c*Z=C c*Y^q-Z*derivative Z by linear_combination e]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) l
    by_contra ne
    have v := (natDegree_le_of_dvd a ne).trans (natDegree_sub_le _ _)
    rw [natDegree_X_pow] at v
    have b := natDegree_C_mul_le c Z
    have t := natDegree_mul_le_of_le (natDegree_X (R:=K)).le (natDegree_derivative_le Z)
    omega
  have h : Z^2=(Y^m)^2 := by
    apply mul_left_cancel₀ (show C c ≠ 0 from C_ne_zero.mpr cn)
    rw [← pow_mul,mul_comm m,mq,pow_succ]
    linear_combination Y*e-(Z+Y)*r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with v|v <;> simp [v]

theorem secant (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (eq : 2*(bad f).card=q+3) {a : K} (large : q+3 < 4*width f a) :
    2*width f a=q+1 ∧ Two f := by
  let m := (q+1)/2
  have qp := Fintype.one_lt_card (α:=K)
  have := parity f sym eq
  have mq : 2*m=q+1 := by unfold m;omega
  have hm : 3 ≤ m := by omega
  have b : (bad f).card=m+1 := by omega
  have ha : a ∈ bad f := by
    by_contra n
    have t := (mem_filter.mp (notMem_compl.mp n : a ∈ good f)).2
    have u : (univ.filter fun x => proj f a x=proj f a 0) ⊆ {0} := fun x hx =>
      mem_singleton.mpr (t (mem_filter.mp hx).2)
    have := card_le_card u
    rw [card_singleton] at this
    unfold width at large
    omega
  let P := poly (proj f a)
  have pn : P ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
  have w : rootMultiplicity 0 P = width f a := by
    unfold P poly; rw [mult,width]
    congr 1
    ext x
    simp [proj,z,eq_comm]
  have y (k : ℕ) : k ≤ width f a ↔ Y^k ∣ P := by
    rw [← w,le_rootMultiplicity_iff pn,map_zero,sub_zero]
  have v : width f a ≤ m := by
    by_contra! h
    exact top_bad f b mq hm ha (X_pow_dvd_iff.mp ((y _).mp le_rfl) m h)
  obtain ⟨c,cn,e⟩ := differential f b mq hm ha
  have t : Y^(width f a) ∣ P-Y^q := dvd_sub ((y _).mp le_rfl) (pow_dvd_pow _ (by omega))
  have h := jump (P-Y^q) mq hm ((bound f a).trans (by omega)) t (by omega) cn e
  have r : m ≤ width f a := (y m).mpr (by
    simpa using dvd_add h (pow_dvd_pow (Y : K[X]) (show m≤q by omega)))
  exact ⟨by omega,full_secant f z sym eq (a:=a) (by omega)⟩

/-- At the direction threshold, one large line through the origin suffices. -/
theorem secant_iff (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (na : ¬∀ x y, f (x+y)=f x+f y) (eq : 2*(bad f).card=q+3) :
    Standard f ↔ ∃ a, q+3 < 4*width f a := by
  rw [← two_iff f z na eq]
  constructor
  · rintro ⟨a,b,h⟩
    let S (t : K) := univ.filter fun x => proj f t x=proj f t 0
    have u : univ ⊆ S a ∪ S b := by
      intro x _
      rcases h x with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simp [proj,z,e]⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simp [proj,z,e]⟩)
    have n := (card_le_card u).trans (card_union_le _ _)
    rw [card_univ] at n
    change q ≤ width f a + width f b at n
    have := parity f sym eq
    have := Fintype.one_lt_card (α:=K)
    by_cases l : q+3 < 4*width f a
    · exact ⟨a,l⟩
    exact ⟨b,by omega⟩
  rintro ⟨a,h⟩
  exact (secant f z sym eq (a:=a) h).2

end EPDF.Directions
