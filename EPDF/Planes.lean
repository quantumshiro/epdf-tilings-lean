import EPDF.Rank
namespace EPDF.Planes
open Finset
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {K : Type*} [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K

def line (K : Type*) [Field K] [Fintype K] [Module K V] (x : V) :=
  univ.image fun c : K => c • x
def span (K : Type*) [Field K] [Fintype K] [Module K V] (p : V × V) :=
  univ.image fun c : K × K => c.1 • p.1 + c.2 • p.2
def frames (K : Type*) [Field K] [Fintype K] [Module K V] (B : V → V → V) :=
  univ.filter fun p : V × V => p.1 ≠ 0 ∧ p.2 ∉ line K p.1 ∧ B p.1 p.2=0
def planes (K : Type*) [Field K] [Fintype K] [Module K V] (B : V → V → V) :=
  (frames K B).image (span K)

omit [Fintype V] in
lemma line_size {x : V} (ne : x ≠ 0) : (line K x).card=q := by
  unfold line
  rw [card_image_of_injective,card_univ]
  intro a b h
  dsimp at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-b) • x=0 by rw [sub_smul,h,sub_self])).resolve_right ne)

omit [Fintype V] in
lemma span_size {x y : V} (ne : x ≠ 0) (ny : y ∉ line K x) :
    (span K (x,y)).card=q^2 := by
  rw [span,card_image_of_injective,card_univ,Fintype.card_prod,sq]
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  dsimp at eq
  have t : (b-d) • y=(c-a) • x := by
    rw [sub_smul,sub_smul,show b • y-d • y = (a • x+b • y)-d • y-a • x by abel,eq]
    abel
  have e : b=d := by
    by_contra h
    exact ny (mem_image.mpr ⟨(b-d)⁻¹*(c-a),mem_univ _,by
      rw [mul_smul,← t,inv_smul_smul₀ (sub_ne_zero.mpr h)]⟩)
  subst d
  have h := add_right_cancel eq
  exact Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp (show (a-c) • x=0 by rw [sub_smul,h,sub_self])).resolve_right ne)) rfl

omit [Fintype V] in
lemma span_sub {x y : V} {p : V × V} (hx : x ∈ span K p) (hy : y ∈ span K p) :
    span K (x,y) ⊆ span K p := by
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hy
  intro z hz
  obtain ⟨⟨r,s⟩,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(r*a+s*c,r*b+s*d),mem_univ _,by
    simp only [add_smul,mul_smul,smul_add]; abel⟩

structure Alternating (K : Type*) [Field K] [Module K V] (B : V → V → V) : Prop where
  diag : ∀ x, B x x = 0
  symm : ∀ x y, B x y=B y x
  lin : ∀ x y z (a b : K), B x (a • y+b • z)=a • B x y+b • B x z

variable {B : V → V → V}
omit [Fintype K] [Fintype V] [DecidableEq V] in
lemma vanish (h : Alternating K B) {x y} (hz : B x y=0) (a b c d : K) :
    B (a • x+b • y) (c • x+d • y)=0 := by
  rw [h.lin,h.symm _ x,h.symm _ y,h.lin,h.lin,h.diag,h.diag,hz,h.symm y x,hz]
  simp

theorem fibre (h : Alternating K B) {P : Finset V} (hp : P ∈ planes K B) :
    ((frames K B).filter (fun p => span K p=P)).card=(q^2-1)*(q^2-q) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
  obtain ⟨na,nb,hb⟩ := (mem_filter.mp hab).2
  let A := span K (a,b)
  have size : A.card=q^2 := span_size na nb
  have z : (0:V) ∈ A := mem_image.mpr ⟨(0,0),mem_univ _,by simp⟩
  let S := fun x => (A \ line K x).image (fun y => (x,y))
  have e : (frames K B).filter (fun p => span K p=A) = (A.erase 0).biUnion S := by
    ext ⟨x,y⟩
    simp only [mem_filter,frames,mem_univ,true_and,mem_biUnion,S,mem_image,Prod.mk.injEq,
      mem_erase,mem_sdiff]
    constructor
    · rintro ⟨⟨nx,ny,_⟩,r⟩
      have hx : x ∈ A := r ▸ (show x ∈ span K (x,y) from mem_image.mpr ⟨(1,0),mem_univ _,by simp⟩)
      have hy : y ∈ A := r ▸ (show y ∈ span K (x,y) from mem_image.mpr ⟨(0,1),mem_univ _,by simp⟩)
      exact ⟨x,⟨nx,hx⟩,y,⟨hy,ny⟩,rfl,rfl⟩
    rintro ⟨u,⟨ne,hx⟩,v,⟨hy,nv⟩,rfl,rfl⟩
    refine ⟨⟨ne,nv,?_⟩,eq_of_subset_of_card_le (span_sub hx hy) (by rw [size,span_size ne nv])⟩
    obtain ⟨⟨r,s⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hy
    exact vanish h hb r s c d
  rw [e,card_biUnion]
  · rw [← size,← card_erase_of_mem z]
    apply sum_const_nat
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have sub : line K x ⊆ A := by
      intro y hy
      obtain ⟨c,_,rfl⟩ := mem_image.mp hy
      exact span_sub hx z (mem_image.mpr ⟨(c,0),mem_univ _,by simp⟩)
    unfold S
    rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
      card_sdiff_of_subset sub,line_size ne]
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,_,rfl⟩ := mem_image.mp hp
  obtain ⟨v,_,e⟩ := mem_image.mp hq
  exact ne (congrArg Prod.fst e.symm)

theorem grassmann (h : Alternating K B) :
    (∑ x ∈ univ.erase (0:V), (univ.filter fun y => B x y=0).card) =
      (Fintype.card V-1)*q + (q^2-1)*(q^2-q)*(planes K B).card := by
  classical
  have tot : (frames K B).card = (q^2-1)*(q^2-q)*(planes K B).card := by
    conv_lhs => rw [card_eq_sum_card_image (span K) (frames K B)]
    change (∑ P ∈ planes K B, _) = _
    rw [sum_congr rfl (fun _ hp => fibre h hp),sum_const,smul_eq_mul,mul_comm (planes K B).card]
  rw [← tot]
  have sub (x : V) : line K x ⊆ univ.filter fun y => B x y=0 := by
    intro y hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,by simpa [h.diag] using h.lin x x x c 0⟩
  have r (x : V) (hx : x ∈ univ.erase 0) :
      (univ.filter fun y => B x y=0).card =
      q + ((frames K B).filter fun p => p.1=x).card := by
    have e : ((frames K B).filter fun p => p.1=x) =
        ((univ.filter fun y => B x y=0) \ line K x).image fun y => (x,y) := by
      ext ⟨a,b⟩
      by_cases ha : a=x
      · subst a; simp [frames,(mem_erase.mp hx).1,and_comm]
      simp [frames,ha,Ne.symm ha]
    have u := card_le_card (sub x)
    rw [line_size (mem_erase.mp hx).1] at u
    rw [e,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
      card_sdiff_of_subset (sub x),line_size (mem_erase.mp hx).1]
    omega
  rw [sum_congr rfl r,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  congr 1
  symm
  exact card_eq_sum_card_fiberwise (f:=Prod.fst)
    (fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2.1,mem_univ _⟩)
end EPDF.Planes
