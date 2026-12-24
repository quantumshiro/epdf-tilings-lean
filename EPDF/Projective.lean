import EPDF.Secants
import EPDF.Planes
namespace EPDF.Cone
open Finset Planes
variable {V : Type*} [AddCommGroup V] [DecidableEq V]
variable {K : Type*} [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K

def pairs (K : Type*) [Field K] [Fintype K] [Module K V] (T : Finset V) :=
  ((T.erase 0) ×ˢ T).filter fun p => p.1+p.2 ∈ T ∧ p.2 ∉ line K p.1
def triple (K : Type*) [Field K] [Fintype K] [Module K V] (p : V × V) :=
  ({line K p.1,line K p.2,line K (p.1+p.2)} : Finset (Finset V))

/-- Unordered triples of distinct directions with nonzero representatives
satisfying x+y=z. This is collinearity in projective space. -/
def collinear (K : Type*) [Field K] [Fintype K] [Module K V] (T : Finset V) :=
  (pairs K T).image (triple K)

lemma pair_size (T : Finset V) : (pairs K T).card = secants K T := by
  classical
  rw [pairs,card_filter,sum_product,secants]
  apply sum_congr rfl
  intro x _
  rw [sdiff_eq_filter,card_filter, sum_filter]
  simp [line,ite_and]

lemma on_line (x : V) : x ∈ line K x := mem_image.mpr ⟨1,mem_univ _,one_smul _ _⟩
lemma origin (x : V) : (0:V) ∈ line K x := mem_image.mpr ⟨0,mem_univ _,zero_smul _ _⟩
lemma line_closed (x : V) : diffClosed (line K x : Set V) := by
  intro a ha b hb
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨r-s,mem_univ _,sub_smul _ _ _⟩

lemma same_line {x y : V} (hy : y ≠ 0) (h : y ∈ line K x) : line K y = line K x := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp h
  have n := smul_ne_zero_iff.mp hy
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨d,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨d*c,mem_univ _,mul_smul _ _ _⟩
  rw [line_size hy,line_size n.2]

variable {T : Finset V}
lemma distinct {p : V × V} (h : p ∈ pairs K T) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1+p.2 ≠ 0 ∧
    line K p.1 ≠ line K p.2 ∧ line K p.1 ≠ line K (p.1+p.2) ∧
    line K p.2 ≠ line K (p.1+p.2) := by
  have nx := (mem_erase.mp (mem_product.mp (mem_filter.mp h).1).1).1
  have u := (mem_filter.mp h).2.2
  have ny : p.2 ≠ 0 := fun e => u (e.symm ▸ origin _)
  have v : p.1+p.2 ∉ line K p.1 := fun e =>
    u (by simpa using line_closed p.1 _ e _ (on_line (K:=K) p.1))
  have w : p.1+p.2 ∉ line K p.2 := by
    intro hz
    have x : p.1 ∈ line K p.2 := by simpa using line_closed p.2 _ hz _ (on_line (K:=K) p.2)
    exact u (by rw [same_line nx x];exact on_line _)
  exact ⟨nx,ny,fun e => v (e.symm ▸ origin _),fun e => u (by rw [e];exact on_line _),
    fun e => v (by rw [e];exact on_line _),fun e => w (by rw [e];exact on_line _)⟩

theorem triple_props {S : Finset (Finset V)} (h : S ∈ collinear K T) :
    S.card=3 ∧ ∀ L ∈ S, L.card=q ∧ (0:V) ∈ L := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨x,y,z,u,v,w⟩ := distinct hp
  constructor
  · simp [triple,u,v,w]
  intro L hL
  simp only [triple,mem_insert,mem_singleton] at hL
  rcases hL with rfl|rfl|rfl <;> exact ⟨line_size (by assumption),origin _⟩

theorem triple_fibre {S : Finset (Finset V)} (h : S ∈ collinear K T) :
    ((pairs K T).filter fun p => triple K p=S).card ≤ 6*(q-1) := by
  obtain ⟨size,all⟩ := triple_props h
  let U := S.sigma fun L => L.erase 0 ×ˢ S.erase L
  have card : U.card = 6*(q-1) := by
    unfold U
    rw [card_sigma]
    have t (L) (hL : L ∈ S) : (L.erase 0 ×ˢ S.erase L).card = (q-1)*2 := by
      rw [card_product,card_erase_of_mem hL,card_erase_of_mem (all L hL).2,(all L hL).1,size]
    rw [sum_congr rfl t,sum_const,smul_eq_mul,size];ring
  rw [← card]
  apply card_le_card_of_injOn (fun p : V × V =>
    (⟨line K p.1,p.1,line K p.2⟩ : Σ _ : Finset V, V × Finset V))
  · intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨x,_,_,u,_⟩ := distinct hp
    simp [U,← eq,triple,x,Ne.symm u,on_line]
  intro p hp r hr e
  obtain ⟨hp,eq⟩ := mem_filter.mp hp
  obtain ⟨hr,eq'⟩ := mem_filter.mp hr
  have e1 : p.1=r.1 := congrArg (fun a : Σ _ : Finset V, V × Finset V => a.2.1) e
  have e2 : line K p.2=line K r.2 := congrArg (fun a : Σ _ : Finset V, V × Finset V => a.2.2) e
  obtain ⟨_,_,_,_,v,w⟩ := distinct hp
  have l : line K (p.1+p.2) ∈ triple K r := by rw [eq',← eq];simp [triple]
  simp only [triple,mem_insert,mem_singleton,← e1,← e2,Ne.symm v,Ne.symm w,false_or] at l
  apply Prod.ext e1
  by_contra ne
  have a : p.2-r.2 ∈ line K p.2 := line_closed _ _ (on_line _) _ (by rw [e2];exact on_line _)
  have b : p.2-r.2 ∈ line K (p.1+p.2) := by
    have t : r.1+r.2 ∈ line K (p.1+p.2) := by rw [e1];rw [e1] at l;rw [l];exact on_line _
    have u := line_closed _ _ (on_line (K:=K) (p.1+p.2)) _ t
    simpa [e1] using u
  exact w ((same_line (sub_ne_zero.mpr ne) a).symm.trans (same_line (sub_ne_zero.mpr ne) b))

theorem triple_bound (T : Finset V) : secants K T ≤ (collinear K T).card*(6*(q-1)) := by
  rw [← pair_size,card_eq_sum_card_image (triple K) (pairs K T)]
  exact (sum_le_sum (fun _ h => triple_fibre (K:=K) (T:=T) h)).trans_eq (by
    rw [sum_const,smul_eq_mul])

theorem projective [Fintype V] {A B : Finset V} (L : Data K A) (R : Data K B)
    (card : Fintype.card V=q^4) (ex : exactDifference (A : Set V) B) :
    q^2-1 ≤ 3*q*((collinear K A).card + (collinear K B).card) := by
  have e := (secant_bound L R card ex).trans (Nat.mul_le_mul_left q
    (Nat.add_le_add (triple_bound (K:=K) A) (triple_bound (K:=K) B)))
  have p : 1<q := Fintype.one_lt_card
  apply le_of_mul_le_mul_left _ (show 0<2*(q-1) by omega)
  exact e.trans_eq (by ring)
end EPDF.Cone
