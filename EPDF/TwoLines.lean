import EPDF.Directions
namespace EPDF.Directions
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
variable (f : K → K)

noncomputable def spoke (a : K) := univ.filter fun x => x≠0 ∧ f x=a*x
def Two := ∃ a b : K, ∀ x, f x=a*x ∨ f x=b*x
def Standard := ∃ c d : K, d≠0 ∧ ∀ x, f x = c*x+d*x^((q+1)/2)

lemma spoke_bad (z : f 0=0) {a : K} (h : (spoke f a).Nonempty) : a ∈ bad f := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨n,e⟩ := (mem_filter.mp hx).2
  exact (slope_iff _ _).mpr ⟨x,0,n,by rw [slope,e,z,sub_zero,sub_zero,mul_div_cancel_right₀ _ n]⟩

lemma spoke_size (z : f 0=0) (na : ¬∀ x y, f (x+y)=f x+f y) {a : K}
    (h : (spoke f a).Nonempty) : (spoke f a).card+2 ≤ (bad f).card := by
  obtain ⟨y,hy⟩ : ∃ y, f y≠a*y := by
    by_contra! e
    exact na (by simp [e,mul_add])
  let S := insert (0:K) (spoke f a)
  have u (x) (hx : x ∈ S) : f x=a*x := by
    rcases mem_insert.mp hx with rfl|hx
    · simp [z]
    exact (mem_filter.mp hx).2.2
  have n (x) (hx : x ∈ S) : x≠y := fun e => hy (e ▸ u x hx)
  have v (x) (hx : x ∈ S) {t : K} (e : slope f y x=t) :
      f y-t*y=(a-t)*x := by
    have r := (div_eq_iff (sub_ne_zero.mpr (n x hx).symm)).mp e
    rw [u x hx] at r
    linear_combination r
  have t (x) (hx : x ∈ S) : slope f y x ≠ a := fun e => hy
    (sub_eq_zero.mp (by simpa using v x hx e))
  have b : S.card ≤ ((bad f).erase a).card := by
    apply card_le_card_of_injOn (slope f y)
    · intro x hx
      exact mem_erase.mpr ⟨t x hx,(slope_iff _ _).mpr ⟨y,x,(n x hx).symm,rfl⟩⟩
    intro x hx w hw e
    exact mul_left_cancel₀ (sub_ne_zero.mpr (t w hw).symm) ((v x hx e).symm.trans (v w hw rfl))
  have e := spoke_bad f z h
  have r : S.card = (spoke f a).card+1 := card_insert_of_notMem (by simp [spoke])
  have := card_pos.mpr (show (bad f).Nonempty from ⟨_,e⟩)
  rw [r,card_erase_of_mem e] at b
  omega

lemma line_ratio (z : f 0=0) {a b : K} (ha : (spoke f a).Nonempty)
    (hb : (spoke f b).Nonempty) (cover : ∀ x, f x=a*x ∨ f x=b*x)
    (s : K) (hs : s ∈ good f) :
    let r := (s-a)/(s-b)
    r≠0 ∧ ∀ x ∈ spoke f a, r*x ∈ spoke f a := by
  have sa : s≠a := fun e => mem_compl.mp (spoke_bad f z ha) (e ▸ hs)
  have sb : s≠b := fun e => mem_compl.mp (spoke_bad f z hb) (e ▸ hs)
  have rn := div_ne_zero (sub_ne_zero.mpr sa) (sub_ne_zero.mpr sb)
  refine ⟨rn,fun x hx => mem_filter.mpr ⟨mem_univ _,mul_ne_zero rn (mem_filter.mp hx).2.1,?_⟩⟩
  let y := (s-a)/(s-b)*x
  rcases cover y with h|h
  · exact h
  have eq : proj f s y=proj f s x := by
    rw [proj,proj,h,(mem_filter.mp hx).2.2]
    have w : (s-b)*y=(s-a)*x := by unfold y;rw [← mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr sb)]
    linear_combination w
  change f y=a*y
  rw [(mem_filter.mp hs).2 eq]
  exact (mem_filter.mp hx).2.2

lemma ratio_power (a r : K) (n : r≠0) (h : ∀ x ∈ spoke f a, r*x ∈ spoke f a) :
    r^(spoke f a).card=1 := by
  let S := spoke f a
  have e : S.image (r*·) = S := eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective _ (mul_right_injective₀ n)).ge
  have p : (∏ x ∈ S, r*x) = ∏ x ∈ S, x := by
    have t := prod_image (s:=S) (f:=fun x : K => x) (mul_right_injective₀ n).injOn
    rw [e] at t
    exact t.symm
  rw [prod_mul_distrib,prod_const] at p
  have nz : (∏ x ∈ S, x) ≠ (0:K) := prod_ne_zero_iff.mpr fun x hx => (mem_filter.mp hx).2.1
  exact mul_right_cancel₀ nz (p.trans (one_mul _).symm)

lemma identify (z : f 0=0) (na : ¬∀ x y, f (x+y)=f x+f y) (eq : 2*(bad f).card = q+3)
    {a b : K} (one : f 1=a) (hb : (spoke f b).Nonempty) (ab : a≠b)
    (cover : ∀ x, f x=a*x ∨ f x=b*x) :
    ∀ x : K, f x = ((a+b)/2)*x+((a-b)/2)*x^((q+1)/2) := by
  let S := spoke f a
  have h1 : (1:K) ∈ S := mem_filter.mpr ⟨mem_univ _,one_ne_zero,by simp [one]⟩
  have ha : S.Nonempty := ⟨_,h1⟩
  let r := fun s => (s-a)/(s-b)
  have ns (s) (hs : s ∈ good f) : s-b≠0 :=
    sub_ne_zero.mpr fun e => mem_compl.mp (spoke_bad f z hb) (e ▸ hs)
  have inj : Set.InjOn r (good f) := by
    intro s hs t ht e
    have v := (div_eq_div_iff (ns _ hs) (ns _ ht)).mp e
    exact mul_left_cancel₀ (sub_ne_zero.mpr ab) (by linear_combination v)
  have size := spoke_size f z na ha
  have card := partition f
  let T := insert (1:K) ((good f).image r)
  have ct : T.card = (good f).card+1 := by
    have n : (1:K) ∉ (good f).image r := by
      intro h
      obtain ⟨s,hs,e⟩ := mem_image.mp h
      exact ab (by linear_combination -((div_eq_iff (ns _ hs)).mp e))
    rw [show T= _ from rfl,card_insert_of_notMem n,card_image_of_injOn inj]
  have ts : T ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | v
    · exact h1
    obtain ⟨s,hs,rfl⟩ := mem_image.mp v
    simpa [r] using (line_ratio f z ha hb cover s hs).2 1 h1
  change S.card+2 ≤ _ at size
  have st : S=T := (eq_of_subset_of_card_le ts (by omega)).symm
  have cs : S.card = q/2 := by rw [st];omega
  let D := univ.filter fun x : K => x^(q/2) = 1
  have sub : S ⊆ D := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [st] at hx
    rcases mem_insert.mp hx with rfl|v
    · simp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp v
    have v := line_ratio f z ha hb cover s hs
    rw [← cs]
    exact ratio_power f a _ v.1 v.2
  have qp := Fintype.one_lt_card (α:=K)
  have d : D=S := by
    symm
    apply eq_of_subset_of_card_le sub
    rw [cs]
    by_contra! small
    let P : K[X] := Polynomial.X^(q/2)-1
    have e := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P D
      (fun x hx => by simp [P,(mem_filter.mp hx).2])
      ((Polynomial.natDegree_sub_le _ _).trans_lt (by simp;exact small))
    have b := congrArg (Polynomial.eval 0) e
    simp [P,zero_pow (by omega : q/2 ≠ 0)] at b
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hc : ringChar K ≠ 2 := fun h => by have := FiniteField.even_card_iff_char_two.mp h;omega
  have two : (2:K) ≠ 0 := fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)
  intro x
  rw [← twist_eq odd,Geometry.twist]
  by_cases nz : x=0
  · simp [nz,z]
  have e : quadraticChar K x=1 ↔ x∈S := by
    rw [← d,quadraticChar_one_iff_isSquare nz,FiniteField.isSquare_iff hc nz]
    simp [D]
  simp only [e]
  split
  next h => rw [(mem_filter.mp h).2.2];field_simp;ring
  next h =>
    rw [(cover x).resolve_left (fun u => h (mem_filter.mpr ⟨mem_univ _,nz,u⟩))]
    field_simp;ring

theorem two_iff (z : f 0=0) (na : ¬∀ x y, f (x+y)=f x+f y) (eq : 2*(bad f).card = q+3) :
    Two f ↔ Standard f := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨b,c⟩ : ∃ b, ∀ x, f x=f 1*x ∨ f x=b*x := by
      have e := h 1
      simp only [mul_one] at e
      rcases e with l|l
      · exact ⟨v,by rw [l]; exact h⟩
      · exact ⟨u,by rw [l];exact fun x => (h x).symm⟩
    obtain ⟨x,hx⟩ : ∃ x, f x≠f 1*x := by
      by_contra! e
      exact na (fun x y => by rw [e (x+y),e x,e y,mul_add])
    have b' := (c x).resolve_left hx
    have ab : f 1 ≠ b := fun e => hx (by rw [e,b'])
    have n : x≠0 := by rintro rfl; simp [z] at hx
    have hb : (spoke f b).Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,n,b'⟩⟩
    have hc : ringChar K ≠ 2 := fun h => by have := FiniteField.even_card_iff_char_two.mp h;omega
    have two : (2:K) ≠ 0 := fun e => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -e)
    exact ⟨_,_,div_ne_zero (sub_ne_zero.mpr ab) two, identify f z na eq rfl hb ab c⟩
  rintro ⟨a,b,_,h⟩
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  refine ⟨a+b,a-b,fun x => ?_⟩
  rw [h,← twist_eq odd,Geometry.twist]
  split
  · left;ring
  · right;ring

end EPDF.Directions
