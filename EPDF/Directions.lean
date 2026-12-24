import EPDF.FewDirections
import EPDF.DirectionParity

namespace EPDF.Directions
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K

theorem slope_iff (f : K → K) (t : K) :
    t ∈ bad f ↔ ∃ x y : K, x ≠ y ∧ t = slope f x y := by
  rw [bad,mem_compl,good,mem_filter]
  simp only [mem_univ,true_and,Function.Injective]
  push Not
  constructor
  · rintro ⟨x,y,e,n⟩
    exact ⟨x,y,n,(eq_div_iff (sub_ne_zero.mpr n)).mpr
      (by unfold proj at e;linear_combination e)⟩
  rintro ⟨x,y,n,e⟩
  have h := (eq_div_iff (sub_ne_zero.mpr n)).mp e
  exact ⟨x,y,by unfold proj;linear_combination h,n⟩

variable [DecidableEq K]
/-- The point at infinity is represented by none. -/
def L : Option K → Finset (K × K)
  | none => univ.image (fun x : K => ((0:K),x))
  | some t => graph (fun x => t*x)

theorem mem_vertical (x : K × K) : x ∈ L none ↔ x.1=0 := by
  obtain ⟨a,b⟩ := x
  simp [L,eq_comm]

theorem line_iff (A : Finset (K × K)) :
    (∃ d, A=L d) ↔ ∃ a b : K, (a≠0 ∨ b≠0) ∧ A=univ.image (fun x : K => (a*x,b*x)) := by
  constructor
  · rintro ⟨_|t,rfl⟩
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [L]⟩
    exact ⟨1,t,Or.inl one_ne_zero,by simp [L,graph]⟩
  rintro ⟨a,b,n,rfl⟩
  by_cases h : a=0
  · subst a
    have v := n.resolve_left (not_not.mpr rfl)
    refine ⟨none,?_⟩
    ext ⟨x,y⟩
    rw [mem_vertical,mem_image]
    constructor
    · rintro ⟨z,_,e⟩;exact (congrArg Prod.fst e).symm.trans (zero_mul _)
    intro e
    exact ⟨y/b,mem_univ _,Prod.ext ((zero_mul _).trans e.symm) (mul_div_cancel₀ _ v)⟩
  refine ⟨some (b/a),?_⟩
  ext ⟨x,y⟩
  rw [L,mem_graph,mem_image]
  constructor
  · rintro ⟨z,_,e⟩
    rw [← e];dsimp;field_simp
  intro e
  refine ⟨x/a,mem_univ _,Prod.ext (mul_div_cancel₀ _ h) ?_⟩
  change b*(x/a)=y
  exact (show b*(x/a)=b/a*x by ring).trans e

theorem exact_iff (f : K → K) (d : Option K) :
    exactDifference (graph f : Set (K × K)) (L d) ↔ ∀ t, d=some t → t ∈ good f := by
  cases d with
  | none =>
    simp only [reduceCtorEq,false_implies,implies_true,iff_true]
    rw [exact_iff_disjoint _ _ (by
      rw [graph_card,L,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ,
          Fintype.card_prod])]
    rintro _ ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,e⟩
    have u : y.1=x.1 := sub_eq_zero.mp (by
      change (y-x).1=0
      rw [← e,Prod.fst_sub,mem_vertical _ |>.mp ha,mem_vertical _ |>.mp hb,sub_self])
    exact sub_eq_zero.mpr (Prod.ext u (by rw [← mem_graph.mp hy,← mem_graph.mp hx,u]))
  | some t =>
    simp only [L,graph_exact,Option.some.injEq,forall_eq',good,mem_filter,mem_univ,true_and]
    constructor
    · intro b
      unfold proj; simpa using (b 0).1
    intro u a
    apply Finite.injective_iff_bijective.mp
    intro x y e
    exact u (by unfold proj;linear_combination e)

variable {m : ℕ} (F : ExactFamily (G:=K × K) (Fintype.card K) m) (i : Fin m) (f : K → K)
def withLines : Prop := F.factors i = graph f ∧ ∀ j, j ≠ i → ∃ d, F.factors j = L d

theorem capacity (g : withLines F i f) : m ≤ (good f).card+2 := by
  let J := univ.erase i
  have e (j : J) : ∃ d, F.factors j.val = L d := g.2 _ (mem_erase.mp j.property).1
  choose d hd using e
  have inj : Function.Injective d := by
    intro a b he
    by_contra ne
    have v := F.pair_exact a.val b.val (fun h => ne (Subtype.ext h))
    have eq : F.factors a.val = F.factors b.val := by rw [hd,hd,he]
    rw [eq] at v
    have ss : F.factors b.val ⊆ {0} := fun x hx => mem_singleton.mpr
      (exact_inter_only_zero (F.zero_mem _) (F.zero_mem _) v hx hx)
    have c := card_le_card ss
    rw [F.size,card_singleton] at c
    have := F.nontrivial_n; omega
  let D := insert (none : Option K) ((good f).image some)
  have sub : univ.image d ⊆ D := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have v := F.pair_exact i j.val (mem_erase.mp j.property).1.symm
    rw [g.1,hd] at v
    have w := (exact_iff _ _).mp v
    cases h : d j with
    | none => exact mem_insert_self _ _
    | some t => exact mem_insert_of_mem (mem_image_of_mem _ (w t h))
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at c
  simp [J,D,card_image_of_injective _ (Option.some_injective K)] at c
  omega

theorem extremum (g : withLines F i f) (odd : Odd q) (na : ¬∀ x y, f (x+y)=f x+f y) :
    2*m ≤ q+1 ∧ (2*m=q+1 → 2*(bad f).card=q+3 ∧ q%4=1 ∧ m=(good f).card+2) := by
  have z : f 0=0 := mem_graph.mp (g.1 ▸ F.zero_mem i)
  have sym (x) : f (-x) = -f x := by
    have t := F.symm i (x,f x) (by rw [g.1];simp)
    rw [g.1] at t
    exact mem_graph.mp t
  have := capacity F i f g
  have := partition f
  have := lower f odd z na
  exact ⟨by omega,fun _ => ⟨by omega,parity f sym (by omega),by omega⟩⟩

theorem twist_eq (odd : Odd q) (x : K) : Geometry.twist x = x^((q+1)/2) := by
  have hc : ringChar K ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr odd)
    (Nat.even_iff.mpr (FiniteField.even_card_iff_char_two.mp h))
  have e : (q+1)/2=q/2+1 := by obtain ⟨a,t⟩ := odd;omega
  rw [e,pow_succ,← quadraticChar_eq_pow_of_char_ne_two' hc]
  by_cases h : x=0
  · simp [h,Geometry.twist]
  rcases quadraticChar_dichotomy h with v|v <;> simp [Geometry.twist,v]

theorem sharp (mod : q % 4 = 1) :
    ∃ F : ExactFamily (G:=K × K) q ((q+1)/2), ∃ a,
      withLines F a (fun x => x^((q+1)/2)) ∧ ¬IsDPDF F ∧
      ¬diffClosed (F.factors a : Set (K × K)) := by
  have := Fintype.one_lt_card (α:=K)
  obtain ⟨U,⟨a,h,n,s⟩,_,np,_⟩ := Geometry.positive_explicit K mod ((q+1)/2) (by omega) le_rfl
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  refine ⟨U,a,⟨?_,?_⟩,np,n⟩
  · rw [h,show (@Geometry.twist K _ _ _)=(fun x : K => x^((q+1)/2)) from funext (twist_eq odd)]
  intro j ne
  obtain ⟨t,ht⟩ := s j ne
  refine (line_iff _).mpr ⟨1-t,1+t,?_,ht⟩
  by_cases v : 1-t=0
  · right
    intro w
    have hc : ringChar K ≠ 2 := fun h => by have := FiniteField.even_card_iff_char_two.mp h;omega
    exact Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -(v+w))
  exact Or.inl v

theorem sharp_iff (odd : Odd q) :
    (∃ U : ExactFamily (G:=K × K) q ((q+1)/2), ∃ a g,
      withLines U a g ∧ ¬∀ x y, g (x+y)=g x+g y) ↔ q%4=1 := by
  constructor
  · rintro ⟨U,a,g,b,n⟩
    exact ((extremum U a g b odd n).2 (by obtain ⟨k,h⟩ := odd;omega)).2.1
  intro mod
  obtain ⟨U,a,g,_,n⟩ := sharp mod
  refine ⟨U,a,_,g,?_⟩
  intro h
  apply n
  rw [g.1]
  intro x hx y hy
  apply mem_graph.mpr
  rw [Prod.fst_sub,Prod.snd_sub,← mem_graph.mp hx,← mem_graph.mp hy]
  exact eq_sub_iff_add_eq.mpr ((h _ _).symm.trans (by rw [sub_add_cancel]))
end EPDF.Directions
