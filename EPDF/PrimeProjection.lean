import EPDF.Characterization
import EPDF.DirectionClassification
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
namespace EPDF.Plane
open Finset Polynomial Directions
noncomputable section
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "V" => ZMod p × ZMod p
local notation "Y" => Polynomial.X

lemma vanishing (A : Finset V) (size : A.card=p) (g : V → K)
    (h : ∑ x ∈ A, ZMod.stdAddChar (g x)=0) : Set.InjOn g A := by
  let ζ := ZMod.stdAddChar (1:K)
  have ev (n : ℕ) : ζ^n=ZMod.stdAddChar (n:K) := by
    rw [show ζ=_ from rfl,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one]
  have root : IsPrimitiveRoot ζ p := by
    apply IsPrimitiveRoot.mk_of_lt _ hp.out.pos
    · rw [ev,ZMod.natCast_self,AddChar.map_zero_eq_one]
    intro l hl lt
    rw [ev,← (ZMod.stdAddChar (N:=p)).map_zero_eq_one,Ne,ZMod.injective_stdAddChar.eq_iff,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hl lt
  let P := ∑ x ∈ A, (Y:ℚ[X])^(g x).val
  have d : cyclotomic p ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat root hp.out.pos]
    apply minpoly.dvd
    simpa [P,aeval_X,ev] using h
  obtain ⟨B,e⟩ := d
  have n : B≠0 := by
    intro v
    have l := congrArg (eval (1:ℚ)) e
    simp [P,v,eval_finsetSum,size,hp.out.ne_zero] at l
  have db : B.natDegree=0 := by
    have dp : P.natDegree ≤ p-1 :=
      natDegree_sum_le_of_forall_le _ _ fun x _ => by rw [natDegree_X_pow];have := (g x).val_lt;omega
    rw [e,natDegree_mul (cyclotomic_ne_zero _ _) n,natDegree_cyclotomic,Nat.totient_prime hp.out] at dp
    omega
  have z : B.coeff 0≠0 := by intro u;exact n ((eq_C_of_natDegree_eq_zero db).trans (by rw [u,C_0]))
  have all : univ ⊆ A.image g := by
    intro t _
    by_contra v
    have u : P.coeff t.val=0 := by
      rw [show P=_ from rfl,finsetSum_coeff]
      exact sum_eq_zero fun x hx => by
        rw [coeff_X_pow,if_neg (fun r => v (mem_image.mpr ⟨x,hx,ZMod.val_injective _ r.symm⟩))]
    rw [e,eq_C_of_natDegree_eq_zero db,coeff_mul_C,cyclotomic_prime,finsetSum_coeff,
      sum_eq_single_of_mem t.val (mem_range.mpr t.val_lt)] at u
    · simp [coeff_X_pow,z] at u
    intro i _ h
    simp [coeff_X_pow,Ne.symm h]
  apply card_image_iff.mp
  have := card_le_card all
  rw [card_univ,ZMod.card] at this
  exact le_antisymm card_image_le (by rw [size];exact this)

def form : Option K → (V →+ K)
  | none => AddMonoidHom.fst K K
  | some t => {toFun := fun x => t*x.1-x.2
               map_zero' := by simp
               map_add' := by intros;simp;ring}

def dirs (A : Finset V) := univ.filter fun t : Option K => ¬ Set.InjOn (form t) A

variable {m : ℕ} (F : ExactFamily (G:=ZMod p × ZMod p) p m)

lemma separate {i j : Fin m} (ij : i≠j) :
    Disjoint (dirs (F.factors i)) (dirs (F.factors j)) := by
  apply disjoint_left.mpr
  intro t ht hu
  let χ := ZMod.stdAddChar.compAddMonoidHom (form t)
  have ne : χ ≠ 0 := by
    intro h
    have v (x : V) : form t x=0 := ZMod.injective_stdAddChar (by
      change χ x = _
      rw [h,AddChar.map_zero_eq_one];rfl)
    cases t with
    | none => exact one_ne_zero (v (1,0))
    | some a => simpa [form] using v (0,1)
  have h := (exact_iff_fourier (F.factors i) (F.factors j)
    (by rw [F.size,F.size,F.group_size])).mp (F.pair_exact i j ij) χ ne
  rcases mul_eq_zero.mp h with e|e
  · have u := vanishing _ (F.size i) (fun x => form t (-x)) e
    apply (mem_filter.mp ht).2
    intro x hx y hy a
    exact u hx hy (by simp [a])
  exact (mem_filter.mp hu).2 (vanishing _ (F.size j) _ e)


def coords : Option K → (V ≃ₗ[K] V)
  | none => LinearEquiv.refl _ _
  | some a =>
    { toFun := fun z => (a*z.1-z.2,z.1)
      invFun := fun z => (z.2,a*z.2-z.1)
      map_add' := by intros;ext <;> simp;ring
      map_smul' := by intros;ext <;> simp;ring
      left_inv := by intro z;simp
      right_inv := by intro z;simp }

def back : Option K → K → Option K
  | none,t => some t
  | some a,t => if t=0 then none else some (a-t⁻¹)

lemma back_inj (d : Option K) : Function.Injective (back d) := by
  intro t u e
  cases d
  · exact Option.some.inj e
  simp only [back] at e
  split_ifs at e <;> simp_all

lemma pull (d : Option K) (t : K) (x y : V)
    (h : form (some t) (coords d x)=form (some t) (coords d y)) :
    form (back d t) x = form (back d t) y := by
  cases d with
  | none => exact h
  | some a =>
    simp [form,coords] at h
    by_cases z : t=0
    · simpa [form,back,z] using h
    simp [form,back,z]
    field_simp
    linear_combination h

lemma direction (A : Finset V) (c : A.card=p) : (dirs A).Nonempty := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp (show 1 < A.card by rw [c];exact hp.out.one_lt)
  by_cases h : x.1=y.1
  · exact ⟨none,mem_filter.mpr ⟨mem_univ _,fun r => n (r hx hy h)⟩⟩
  refine ⟨some ((x.2-y.2)/(x.1-y.1)),mem_filter.mpr ⟨mem_univ _,fun r => n (r hx hy ?_)⟩⟩
  simp only [form,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  field_simp [sub_ne_zero.mpr h]
  ring

lemma describe (i : Fin m) :
    ∃ d : Option K, ∃ f : K → K, (F.factors i).image (coords d)=graph f ∧
      f 0=0 ∧ (∀ x, f (-x)= -f x) ∧ (bad f).card ≤ (dirs (F.factors i)).card := by
  have hm := F.nontrivial_m
  obtain ⟨j,ij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  obtain ⟨d,hd⟩ := direction _ (F.size j)
  have inj : Set.InjOn (form d) (F.factors i) := by
    by_contra v
    exact disjoint_left.mp (separate F ij) (mem_filter.mpr ⟨mem_univ _,v⟩) hd
  have sur : (F.factors i).image (form d)=univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn inj,F.size,card_univ,ZMod.card])
  choose g hg h using fun x : K => mem_image.mp (show x ∈ (F.factors i).image (form d) by rw [sur];simp)
  let f (x : K) := (coords d (g x)).2
  have v (x : K) : coords d (g x)=(x,f x) := Prod.ext
    (by cases d <;> exact h x) rfl
  have e : (F.factors i).image (coords d)=graph f := by
    apply eq_of_subset_of_card_le _ (by rw [graph_card,card_image_of_injective _ (coords d).injective,F.size,ZMod.card])
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have r := inj (hg (form d x)) hx (h _)
    rw [← r,v];simp
  refine ⟨d,f,e,?_,?_,?_⟩
  · have u := mem_image_of_mem (coords d) (F.zero_mem i)
    rw [e,map_zero] at u
    exact mem_graph.mp u
  · intro x
    have u := mem_image_of_mem (coords d) (show -g x ∈ F.factors i from F.symm i _ (hg x))
    rw [e,map_neg,v] at u
    exact mem_graph.mp u
  apply card_le_card_of_injOn (back d) _ (back_inj d).injOn
  intro t ht
  obtain ⟨x,y,n,st⟩ := (slope_iff f t).mp ht
  have u := (eq_div_iff (sub_ne_zero.mpr n)).mp st
  have he : proj f t x=proj f t y := by unfold proj;linear_combination u
  refine mem_filter.mpr ⟨mem_univ _,fun r => n ?_⟩
  have eq := r (hg x) (hg y) (pull d t _ _ (by rw [v,v];exact he))
  exact (h x).symm.trans (by rw [eq,h])


end
end EPDF.Plane
