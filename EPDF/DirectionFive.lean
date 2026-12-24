import EPDF.DirectionPencils
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}


def maxima (f : K → K) := univ.filter fun d => 4*width f d=q+3

lemma four_axes (_b : Boundary f m) : (maxima f).card ≤ 4 := by
  have v : (maxima f).card * (q-1) ≤ 4*(q-1) := by
    rw [show (maxima f).card*(q-1) = ∑ _ ∈ maxima f, (q-1) by rw [sum_const,smul_eq_mul]]
    conv => rhs;rw [← weight_sum f,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (maxima f)))
    apply sum_le_sum
    intro d hd
    have := (mem_filter.mp hd).2
    omega
  exact le_of_mul_le_mul_right v (by have := Fintype.one_lt_card (α:=K);omega)

lemma slow_axis (b : Boundary f m) (s : Small f) {x : K} (n : x≠0)
    (h : t ∈ slow f x) :
    f x/x ∈ maxima f ∧ singles f t=line f (f x/x) 0 := by
  obtain ⟨w,g⟩ := mem_filter.mp h
  obtain ⟨ht,hx⟩ := mem_filter.mp w
  obtain ⟨a,l,_⟩ := slow_info b s ht g
  obtain ⟨u,c⟩ := centroid b ht a
  have p := (axis (u:=u) c hx n).2
  have e : f x/x=t-u⁻¹ := (div_eq_iff n).mpr (p x hx)
  have r : singles f t ⊆ line f (f x/x) 0 := by
    rw [e]
    exact fun y hy => (line_at b y _).mpr (p y hy)
  have v : (singles f t).card ≤ width f (f x/x) := card_le_card r
  have := s (f x/x)
  exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,eq_of_subset_of_card_le r
    (show width f (f x/x) ≤ _ by omega)⟩

lemma all_axes (b : Boundary f m) (s : Small f) (na : ¬∀ x y, f (x+y)=f x+f y)
    (five : (5:K)=0) {x : K} (n : x≠0) : f x/x ∈ maxima f := by
  obtain ⟨t,h⟩ := card_pos.mp (five_many b s five x (fast_le b s na n)).1
  exact (slow_axis b s n h).1

lemma has_fast (b : Boundary f m) (s : Small f) :
    ∃ x : K, x≠0 ∧ 0 < (fast f x).card := by
  let d := f 1
  have h : proj f d 1=proj f d 0 := by simp [proj,b.zero,d]
  have hd : d ∈ bad f := mem_compl.mpr (fun j => one_ne_zero ((mem_filter.mp j).2 h))
  have n : 0 ∉ singles f d := by
    intro hx
    obtain ⟨z,hz⟩ := card_eq_one.mp (mem_singles.mp hx)
    have u := own f d 0
    have v := mem_line.mpr h
    rw [hz,mem_singleton] at u v
    exact one_ne_zero (v.trans u.symm)
  obtain ⟨c,a⟩ := exists_type b hd
  obtain ⟨x,hx⟩ : (singles f d).Nonempty := by
    by_contra g
    have v : (∑ _r ∈ vals f d, 2) ≤ ∑ r ∈ vals f d, (fibre f d r).card := by
      apply sum_le_sum
      intro r hr
      have w := fibre_pos hr
      by_contra! j
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      exact g ⟨x,mem_singles.mpr (show (fibre f d (proj f d x)).card=1 by omega)⟩
    rw [sum_const,smul_eq_mul,count_vals b hd a,total] at v
    have := b.mq
    omega
  have neg : x≠0 := fun e => n (e ▸ hx)
  have u : d ∈ tang f x := mem_filter.mpr ⟨hd,hx⟩
  refine ⟨x,neg,card_pos.mpr ⟨d,mem_filter.mpr ⟨u,?_⟩⟩⟩
  by_contra j
  have l := (slow_axis b s neg (t:=d) (mem_filter.mpr ⟨u,j⟩)).2
  exact n (l.symm ▸ own f _ 0)


lemma triple (b : Boundary f m) (s : Small f) (na : ¬∀ x y, f (x+y)=f x+f y)
    {x : K} (n : x≠0) (h : t ∈ slow f x) :
    let d := f x/x
    let S := (maxima f).erase d
    S.card=3 ∧ t ∉ S ∧ ∑ v ∈ S, (d-v)/(t-v)=0 := by
  let d := f x/x
  let S := (maxima f).erase d
  let slope0 (y : K) := f y/y
  obtain ⟨dm,dx⟩ := slow_axis b s n h
  obtain ⟨w,g⟩ := mem_filter.mp h
  obtain ⟨ht,hx⟩ := mem_filter.mp w
  obtain ⟨a,_,five,sz⟩ := slow_info b s ht g
  obtain ⟨u,c⟩ := centroid b ht a
  have e : d=t-u⁻¹ := (div_eq_iff n).mpr ((axis (u:=u) c hx n).2 x hx)
  have v : u*(t-d)=1 := by rw [e,sub_sub_cancel,mul_inv_cancel₀ (axis (u:=u) c hx n).1]
  obtain ⟨y,ny⟩ : ∃ y, f y≠d*y := by
    by_contra! j
    exact na (fun x y => by rw [j (x+y),j x,j y,mul_add])
  let r := proj f t y
  let L := fibre f t r
  have hr : r ∈ vals f t := in_vals f t y
  have cy : y ∉ singles f t := by rw [dx,line_at b];exact ny
  have l : L.card=3 := (sz r hr).resolve_left (fun j => cy (mem_singles.mpr j))
  have out (z : K) (hz : z ∈ L) : f z≠d*z := by
    intro p
    have h1 : z ∈ singles f t := by rw [dx,line_at b];exact p
    have j := mem_singles.mp h1
    unfold line at j
    rw [mem_fibre.mp hz] at j
    change L.card=1 at j
    omega
  have nz (z : K) (hz : z ∈ L) : z≠0 := fun j => out z hz (by rw [j,b.zero,mul_zero])
  have rn : r≠0 := fun j => nz 0 (mem_fibre.mpr (by simp [proj,b.zero,j])) rfl
  have sl (z : K) (hz : z ∈ L) : slope0 z*z=f z := div_mul_cancel₀ _ (nz z hz)
  have key (z : K) (hz : z ∈ L) : (t-slope0 z)*z=r := by
    rw [sub_mul,sl z hz];exact mem_fibre.mp hz
  have diff (z : K) (hz : z ∈ L) : t-slope0 z≠0 := fun j => rn (by rw [← key z hz,j,zero_mul])
  have inj : Set.InjOn slope0 L := by
    intro z hz k hk eq
    have p := key z hz
    rw [eq] at p
    exact mul_left_cancel₀ (diff k hk) (p.trans (key k hk).symm)
  have im : L.image slope0=S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_erase.mpr ⟨fun j => out z hz (by rw [← j,sl z hz]),all_axes b s na five (nz z hz)⟩
    rw [card_image_of_injOn inj,l,show S=_ from rfl,card_erase_of_mem dm]
    have := four_axes b
    omega
  change S.card=3 ∧ t ∉ S ∧ ∑ v ∈ S, (d-v)/(t-v)=0
  rw [← im,card_image_of_injOn inj,l,sum_image inj]
  refine ⟨rfl,?_,?_⟩
  · intro j
    obtain ⟨z,hz,qz⟩ := mem_image.mp j
    exact diff z hz (sub_eq_zero.mpr qz.symm)
  apply mul_right_cancel₀ rn
  rw [sum_mul,zero_mul]
  have qz : (∑ z ∈ L, z)=L.card*(u*r) := c r hr
  calc
    _ = ∑ z ∈ L, (r-(t-d)*z) := by
      apply sum_congr rfl
      intro z hz
      rw [← key z hz,← mul_assoc,div_mul_cancel₀ _ (diff z hz)]
      ring
    _ = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,qz]
      linear_combination -((L.card:K)*r)*v

end
end EPDF.Directions
