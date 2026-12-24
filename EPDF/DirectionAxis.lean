import EPDF.DirectionCounts
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

lemma good_one (h : t ∈ good f) (x : K) : (line f t x).card=1 := by
  exact card_eq_one.mpr ⟨x,eq_singleton_iff_unique_mem.mpr ⟨own _ _ _,
    fun y hy => (mem_filter.mp h).2 (mem_line.mp hy)⟩⟩

lemma line_nz (b : Boundary f m) (t x : K) : ((line f t x).card:K) ≠ 0 := by
  by_cases h : t ∈ good f
  · rw [good_one h,Nat.cast_one];exact one_ne_zero
  obtain ⟨c,a⟩ := exists_type b (t:=t) (mem_compl.mpr h)
  exact sizes_ne a (in_vals f t x)

lemma axis_sum (b : Boundary f m) {u d : K} (p : Preserves f t u) (e : u*(t-d)=1)
    (y : K) : (∑ x ∈ line f d y, x) = -((line f d y).card:K)*u*proj f d y := by
  let S := line f d y
  have w (x : K) (hx : x ∈ S) : flip f t u x=x+2*u*proj f d y := by
    rw [← mem_line.mp hx]
    unfold flip proj
    linear_combination 2*x*e
  have sub : S.image (fun x => -(x+2*u*proj f d y)) ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← w x hx]
    have h := p x
    have g := mem_line.mp hx
    rw [mem_line,proj,b.sym,mul_neg]
    unfold proj at h g
    have L := w x hx
    unfold proj at L
    unfold proj
    linear_combination -h+(t-d)*L-g+2*(d*y-f y)*e
  have inj : Function.Injective (fun x : K => -(x+2*u*proj f d y)) :=
    fun _ _ h => add_right_cancel (neg_injective h)
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj])
  have h := sum_image (s:=S) (f:=fun x => x) inj.injOn
  rw [eq,sum_neg_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  apply mul_left_cancel₀ b.two
  change 2*(∑ x ∈ S, x) = 2*(-(S.card:K)*u*proj f d y)
  linear_combination h

lemma unique_two (b : Boundary f m) (s : Small f) (na : ¬∀ x y, f (x+y)=f x+f y)
    {x v : K} (n : x≠0) (ht : t ∈ bad f) (hv : v ∈ bad f) (a : TypeAt f t 2)
    (a' : TypeAt f v 2) (h : x ∈ singles f t) (h' : x ∈ singles f v) : t=v := by
  obtain ⟨u,hu⟩ := centroid b ht a
  obtain ⟨w,hw⟩ := centroid b hv a'
  let d := f x/x
  have e (t u : K) (h : x=u*proj f t x) : u*(t-d)=1 := by
    unfold d
    unfold proj at h
    field_simp
    linear_combination -h
  have e1 := e t u (centered (u:=u) hu h)
  have e2 := e v w (centered (u:=w) hw h')
  obtain ⟨y,ny⟩ : ∃ y, proj f d y≠0 := by
    by_contra! j
    have k (r : K) : f r=d*r := (sub_eq_zero.mp (j r)).symm
    exact na (fun x y => by rw [k (x+y),k x,k y,mul_add])
  have g := axis_sum b (count_two b s ht a (u:=u) hu) e1 y
  have j := axis_sum b (count_two b s hv a' (u:=w) hw) e2 y
  have z := mul_left_cancel₀ (neg_ne_zero.mpr (line_nz b d y)) (mul_right_cancel₀ ny (g.symm.trans j))
  subst w
  have un : u≠0 := fun l => one_ne_zero (by rw [← e1,l,zero_mul])
  exact sub_left_inj.mp (mul_left_cancel₀ un (e1.trans e2.symm))


end
end EPDF.Directions
