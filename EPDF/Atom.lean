import EPDF.Polarization
namespace EPDF.Pack
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def addSet (A B : Finset G) := (A ×ˢ B).image fun p => p.1+p.2
omit [Fintype G] in
lemma mem_add {A B : Finset G} {x : G} :
    x ∈ addSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b=x := by
  simp [addSet];grind

omit [Fintype G] in
lemma self {A B : Finset G} (z : 0 ∈ B) : A ⊆ addSet A B :=
  fun x hx => mem_add.mpr ⟨x,hx,0,z,add_zero x⟩

omit [Fintype G] in
lemma into {A B : Finset G} (K : AddSubgroup G) (ha : (A:Set G) ⊆ K) (hb : (B:Set G) ⊆ K) :
    (addSet A B:Set G) ⊆ K := by
  intro x hx
  obtain ⟨a,u,b,v,rfl⟩ := mem_add.mp hx
  exact K.add_mem (ha u) (hb v)

def move (A : Finset G) (g : G) := A.image (g+·)
omit [Fintype G] in
lemma move_size (A : Finset G) (g : G) : (move A g).card=A.card :=
  card_image_of_injective _ (fun _ _ h => add_left_cancel h)
omit [Fintype G] in
lemma move_add (A B : Finset G) (g : G) : addSet (move A g) B = move (addSet A B) g := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,mem_add.mpr ⟨z,hz,b,hb,rfl⟩,(add_assoc _ _ _).symm⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,b,hb,rfl⟩ := mem_add.mp ha
    exact mem_add.mpr ⟨_,mem_image.mpr ⟨z,hz,rfl⟩,b,hb,add_assoc _ _ _⟩

omit [Fintype G] in
lemma submod (A B T : Finset G) :
    (addSet (A ∪ B) T).card + (addSet (A ∩ B) T).card ≤
      (addSet A T).card + (addSet B T).card := by
  rw [← card_union_add_card_inter (addSet A T) (addSet B T)]
  apply Nat.add_le_add <;> apply card_le_card <;> intro x hx <;>
    obtain ⟨a,ha,t,ht,rfl⟩ := mem_add.mp hx
  · rcases mem_union.mp ha with u|u
    · exact mem_union_left _ (mem_add.mpr ⟨a,u,t,ht,rfl⟩)
    exact mem_union_right _ (mem_add.mpr ⟨a,u,t,ht,rfl⟩)
  exact mem_inter.mpr ⟨mem_add.mpr ⟨a,(mem_inter.mp ha).1,t,ht,rfl⟩,
    mem_add.mpr ⟨a,(mem_inter.mp ha).2,t,ht,rfl⟩⟩

noncomputable def elems (K : AddSubgroup G) := univ.filter fun x => x ∈ K
omit [DecidableEq G] in
lemma el {K : AddSubgroup G} {x : G} : x ∈ elems K ↔ x ∈ K := by simp [elems]

set_option maxHeartbeats 800000 in
theorem atom (K : AddSubgroup G) (T : Finset G) (sub : (T:Set G) ⊆ K)
    (z : 0 ∈ T) (s : symmetric (T:Set G)) (small : (addSet T T).card < (elems K).card) :
    ∃ H : Finset G, 0 ∈ H ∧ diffClosed (H : Set G) ∧ H ⊆ (elems K) ∧
      H.card < (elems K).card ∧ (addSet H T).card + T.card ≤ (addSet T T).card + H.card := by
  let N := (elems K).card
  let U := univ.filter fun A : Finset G =>
    (A:Set G) ⊆ K ∧ A.Nonempty ∧ (addSet A T).card < N
  have tt : T ∈ U := mem_filter.mpr ⟨mem_univ _,sub,⟨0,z⟩,small⟩
  let d (A : Finset G) := (addSet A T).card-A.card
  obtain ⟨M,hM,min⟩ := exists_min_image U d ⟨_,tt⟩
  let V := U.filter fun A => d A = d M
  obtain ⟨A,hA,least⟩ := exists_min_image V card ⟨M,mem_filter.mpr ⟨hM,rfl⟩⟩
  have best (X) (hx : X ∈ U) :
      A.card + (addSet X T).card ≥ X.card + (addSet A T).card ∧
      (A.card + (addSet X T).card ≤ X.card + (addSet A T).card → A.card ≤ X.card) := by
    have e := min X hx
    rw [← (mem_filter.mp hA).2] at e
    have := card_le_card (self (A:=X) z)
    have := card_le_card (self (A:=A) z)
    unfold d at e
    refine ⟨by omega,fun h => least X (mem_filter.mpr ⟨hx,?_⟩)⟩
    rw [← (mem_filter.mp hA).2];unfold d;omega
  obtain ⟨aK,⟨a,ha⟩,sz⟩ := (mem_filter.mp (mem_filter.mp hA).1).2
  have aS : A ⊆ (elems K) := fun _ hx => el.mpr (aK hx)
  have ss : addSet A T ⊆ (elems K) := fun _ hx => el.mpr (into K aK sub hx)
  have inc := card_le_card (self (A:=A) z)
  have half : A.card + (addSet A T).card ≤ N := by
    let D := (elems K) \ addSet A T
    have dy : D.card=N-(addSet A T).card := card_sdiff_of_subset ss
    have subD : (D:Set G) ⊆ K := fun _ hx => el.mp (mem_sdiff.mp hx).1
    have dis : addSet D T ⊆ (elems K) \ A := by
      intro x hx
      refine mem_sdiff.mpr ⟨el.mpr (into K subD sub hx),?_⟩
      obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp hx
      exact fun h => (mem_sdiff.mp hy).2 (mem_add.mpr ⟨_,h,-t,s _ ht,by abel⟩)
    have dc := card_le_card dis
    rw [card_sdiff_of_subset aS] at dc
    change _ ≤ N - A.card at dc
    have := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
    have du : D ∈ U := mem_filter.mpr ⟨mem_univ _,subD,card_pos.mp (by omega),by omega⟩
    have := (best D du).2 (by omega)
    omega
  have invariant (g : G) (hg : g ∈ K) (touch : (A ∩ move A g).Nonempty) : move A g ⊆ A := by
    let B := move A g
    have bK : (B:Set G) ⊆ K := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact K.add_mem hg (aK hy)
    have b : B.card=A.card := move_size _ _
    have bt : (addSet B T).card = (addSet A T).card := by rw [show B=move A g from rfl,move_add,move_size]
    have sc : addSet (A ∩ B) T ⊆ addSet A T := by
      intro x hx
      obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp hx
      exact mem_add.mpr ⟨y,(mem_inter.mp hy).1,t,ht,rfl⟩
    have l := best (A ∩ B) (mem_filter.mpr ⟨mem_univ _,fun _ hx => aK (mem_inter.mp hx).1,
      touch,(card_le_card sc).trans_lt sz⟩)
    have w := submod A B T
    have k := card_union_add_card_inter A B
    have p : 0 < (A ∩ B).card := card_pos.mpr touch
    have u : (addSet (A ∪ B) T).card < N := by omega
    have q := (best (A ∪ B) (mem_filter.mpr ⟨mem_univ _,by
      intro x hx;exact (mem_union.mp hx).elim (fun h => aK h) (fun h => bK h),
      ⟨a,mem_union_left _ ha⟩,u⟩)).1
    have r := l.2 (by omega)
    exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card))
  let H := move A (-a)
  have hk : H ⊆ (elems K) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact el.mpr (K.add_mem (K.neg_mem (aK ha)) (aK hy))
  have k : H.card=A.card := move_size A _
  refine ⟨H,mem_image.mpr ⟨a,ha,neg_add_cancel a⟩,?_,hk,by omega,?_⟩
  · intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    have u := invariant (b-c) (K.sub_mem (aK hb) (aK hc))
      ⟨b,mem_inter.mpr ⟨hb,mem_image.mpr ⟨c,hc,sub_add_cancel _ _⟩⟩⟩
    exact mem_image.mpr ⟨_,u (mem_image.mpr ⟨a,ha,rfl⟩),by abel⟩
  · rw [k,show H=move A (-a) from rfl,move_add,move_size]
    have := (best T tt).1
    omega
end EPDF.Pack
