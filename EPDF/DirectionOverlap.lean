import EPDF.DirectionCentroid
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

lemma scale_bound (g : K → K) (c : K) (d : (poly g-Y^q).natDegree ≤ m) :
    (poly (fun x => c*g x)-Y^q).natDegree ≤ m := by
  by_cases h : c=0
  · simp [poly,h]
  have e : poly (fun x => c*g x)-Y^q =
      C (c^q)*(poly g-Y^q).comp (C c⁻¹*Y) := by
    rw [sub_comp,mul_sub,pow_comp,X_comp,mul_pow,← mul_assoc,← map_pow,← map_mul,
        ← mul_pow,mul_inv_cancel₀ h,one_pow,map_one,one_mul]
    apply congrArg (fun z : K[X] => z-Y^q)
    rw [poly,poly,Polynomial.prod_comp, map_pow,← card_univ (α:=K),← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [sub_comp,X_comp,C_comp,mul_sub,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul,map_mul]
  rw [e]
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp];simpa [h] using d)

lemma form_bound (b : Boundary f m) (a c : K) :
    (poly (fun x => a*x-c*f x)-Y^q).natDegree ≤ m := by
  have := b.hm
  have := b.eq
  by_cases n : c=0
  · simp only [n,zero_mul,sub_zero]
    exact scale_bound (fun x : K => x) a (by rw [poly,field_poly];simp;omega)
  rw [show (fun x => a*x-c*f x)=(fun x => c*proj f (a/c) x) by
    funext x;unfold proj; field_simp]
  exact scale_bound _ c ((bound f _).trans (by omega))

lemma common_poly (u v : K → K) (hu : (poly u-Y^q).natDegree ≤ m)
    (hv : (poly v-Y^q).natDegree ≤ m)
    (s : Finset K) (h : m < s.card) (g : K → K) (i : Set.InjOn g s)
    (e : ∀ x ∈ s, u x=v (g x)) : poly u=poly v := by
  let D := ∏ x ∈ s, (Y-C (u x))
  have a : D ∣ poly u := prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  have b : D ∣ poly v := by
    have w : D = ∏ x ∈ s.image g, (Y-C (v x)) := by
      rw [prod_image i]
      exact prod_congr rfl (fun x hx => by rw [e x hx])
    rw [w]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  apply sub_eq_zero.mp
  by_contra n
  have d := natDegree_le_of_dvd (dvd_sub a b) n
  rw [show D=_ from rfl,natDegree_finsetProd_X_sub_C_eq_card] at d
  rw [show poly u-poly v=(poly u-Y^q)-(poly v-Y^q) by ring] at d
  exact h.not_ge (d.trans ((natDegree_sub_le _ _).trans (max_le hu hv)))

def flip (f : K → K) (t u x : K) := 2*u*proj f t x-x
def Preserves (f : K → K) (t u : K) := ∀ x, proj f t (flip f t u x)=proj f t x

lemma extend_flip (b : Boundary f m) (u : K) (s : Finset K) (h : m < s.card)
    (e : ∀ x ∈ s, proj f t (flip f t u x)=proj f t x) : Preserves f t u := by
  have i : Set.InjOn (flip f t u) s := by
    intro x hx y hy v
    have r := e x hx
    rw [v,e y hy] at r
    unfold flip at v
    rw [r] at v
    exact sub_right_inj.mp v
  intro x
  have w : f (flip f t u x)=t*flip f t u x-proj f t x := by
    apply projections
    intro d
    let g (y : K) := (d-t)*flip f t u y + proj f t y
    have j : (poly g-Y^q).natDegree ≤ m := by
      rw [show g=(fun y => ((d-t)*(2*u*t-1)+t)*y-((d-t)*(2*u)+1)*f y) by
        funext y;unfold g flip proj;ring]
      exact form_bound b _ _
    have := b.hm
    have := b.eq
    have l := common_poly g (proj f d) j ((bound f d).trans (by omega)) s h _ i (by
      intro y hy
      unfold g
      rw [← e y hy]
      unfold proj
      ring)
    have r : (poly (proj f d)).eval (g x)=0 := by
      rw [← l,poly,eval_prod]
      exact prod_eq_zero (mem_univ x) (by simp)
    simp [poly,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero] at r
    obtain ⟨y,hy⟩ := r
    exact ⟨y,by unfold g at hy;linear_combination -hy⟩
  change t*flip f t u x-f (flip f t u x)=_
  rw [w,sub_sub_cancel]


def Center (f : K → K) (t u : K) :=
  ∀ r ∈ vals f t, ∑ x ∈ fibre f t r, x = (fibre f t r).card * (u*r)

lemma centered {u x : K} (h : Center f t u) (hx : x ∈ singles f t) :
    x=u*proj f t x := by
  have r := h _ (in_vals f t x)
  obtain ⟨y,hy⟩ := card_eq_one.mp (mem_singles.mp hx)
  have e := own f t x
  rw [hy,mem_singleton] at e
  change fibre f t (proj f t x)={y} at hy
  rw [hy,sum_singleton,card_singleton,Nat.cast_one,one_mul] at r
  exact e.trans r

lemma small_flip {u x : K} (h : Center f t u) (hx : (line f t x).card ≤ 2) :
    proj f t (flip f t u x)=proj f t x := by
  have r := h _ (in_vals f t x)
  by_cases n : (line f t x).card=1
  · rw [show flip f t u x=x by unfold flip;linear_combination -2*centered h (mem_singles.mpr n)]
  have := card_pos.mpr (show (line f t x).Nonempty from ⟨x,own _ _ _⟩)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((line f t x).erase x).card=1 by
    rw [card_erase_of_mem (own _ _ _)];omega)
  have e := insert_erase (own f t x)
  have yn := notMem_erase x (line f t x)
  rw [hy] at e yn
  rw [mem_singleton] at yn
  change insert x {y}=fibre f t (proj f t x) at e
  rw [← e,sum_insert (by simpa using yn),sum_singleton,card_insert_of_notMem (by simpa using yn),
    card_singleton,Nat.cast_add,Nat.cast_one] at r
  rw [show flip f t u x=y by unfold flip;linear_combination -r]
  exact mem_line.mp (show y ∈ fibre f t (proj f t x) by rw [← e];simp)


end
end EPDF.Directions
