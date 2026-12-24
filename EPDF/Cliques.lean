import EPDF.Correlation
import EPDF.Structure

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T I : Finset G}
variable {lo hi μ k l : ℕ}

def nbr (T : Finset G) (x : G) := T.filter fun z => x-z ∈ T
def Independent (T I : Finset G) :=
  I ⊆ T.erase 0 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → x-y ∉ T
def exclusive (T I : Finset G) (x : G) :=
  ((nbr T x).erase 0) \ ((I.erase x).biUnion (nbr T))

structure Band (T : Finset G) (lo hi μ : ℕ) : Prop where
  zero : 0 ∈ T
  sym : symmetric (T : Set G)
  inside : ∀ x ∈ T, x ≠ 0 → lo ≤ diffCount T T x ∧ diffCount T T x ≤ hi
  outside : ∀ x ∉ T, diffCount T T x ≤ μ

omit [DecidableEq G] in
lemma flip (s : symmetric (T : Set G)) {x y : G} (h : x-y ∈ T) : y-x ∈ T := by
  simpa using s _ h

lemma card_nbr (s : symmetric (T : Set G)) (x : G) : (nbr T x).card = diffCount T T x := by
  rw [count_sum,← card_filter]
  refine card_bij' (fun z _ => -z) (fun z _ => -z) ?_ ?_ (by simp) (by simp)
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨s _ a,by simpa [sub_eq_add_neg] using b⟩
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨s _ a,by simpa using b⟩

lemma common (T : Finset G) (x y : G) :
    (nbr T x ∩ nbr T y).card ≤ diffCount T T (x-y) := by
  rw [count_sum,← card_filter]
  apply card_le_card_of_injOn (fun z => y-z)
  · intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp b).2,by rw [show x-y+(y-z)=x-z by abel]; exact (mem_filter.mp a).2⟩
  · exact fun _ _ _ _ e => sub_right_inj.mp e

lemma ex_mem {x z : G} : z ∈ exclusive T I x ↔
    z ≠ 0 ∧ z ∈ T ∧ x-z ∈ T ∧ ∀ y ∈ I, y ≠ x → y-z ∉ T := by
  simp [exclusive,nbr]
  grind

lemma separate {x y : G} (hy : y ∈ I) (ne : x ≠ y) :
    Disjoint (exclusive T I x) (exclusive T I y) := by
  exact disjoint_left.mpr fun _ hx hz => (ex_mem.mp hx).2.2.2 y hy ne.symm (ex_mem.mp hz).2.2.1

lemma large (b : Band T lo hi μ) (ind : Independent T I) (ik : I.card ≤ k)
    (margin : l+1+k*μ ≤ lo) {x : G} (hx : x ∈ I) : l ≤ (exclusive T I x).card := by
  let W := fun y => nbr T x ∩ nbr T y
  let U := (I.erase x).biUnion W
  have hu : U.card ≤ k*μ := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ μ ?_).trans ?_)
    · intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      exact (common T x y).trans (b.outside _ (ind.2 x hx y mem ne.symm))
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans ik)
  have sub : nbr T x ⊆ insert 0 (exclusive T I x ∪ U) := by
    intro z hz
    by_cases h : z=0
    · simp [h]
    by_cases e : z ∈ exclusive T I x
    · simp [e]
    apply mem_insert_of_mem
    apply mem_union_right
    have he := (not_and.mp (mt mem_sdiff.mpr e)) (mem_erase.mpr ⟨h,hz⟩)
    obtain ⟨y,hy,hm⟩ := mem_biUnion.mp (not_not.mp he)
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz,hm⟩⟩
  have e := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_nbr b.sym] at e
  obtain ⟨nz,mem⟩ := mem_erase.mp (ind.1 hx)
  have := (b.inside x mem nz).1
  have := card_union_le (exclusive T I x) U
  omega

lemma small_independent (b : Band T lo hi μ) (ind : Independent T I)
    (margin : l+1+k*μ ≤ lo) (big : T.card < k*l) : I.card < k := by
  by_contra! h
  obtain ⟨J,sub,size⟩ := exists_subset_card_eq h
  have j : Independent T J := ⟨sub.trans ind.1,fun x hx y hy => ind.2 x (sub hx) y (sub hy)⟩
  have union : J.biUnion (exclusive T J) ⊆ T := by
    intro z hz
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
    exact (ex_mem.mp h).2.1
  have e := card_le_card union
  rw [card_biUnion (fun _ _ _ hy ne => separate hy ne)] at e
  apply big.not_ge
  apply le_trans _ e
  conv_lhs => lhs; rw [← size]
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hx => large b j size.le margin hx

lemma clique (b : Band T lo hi μ) (ind : Independent T I)
    (maxi : ∀ J, Independent T J → J.card ≤ I.card) {x : G} (hx : x ∈ I)
    {y z : G} (hy : y ∈ exclusive T I x) (hz : z ∈ exclusive T I x) : y-z ∈ T := by
  by_contra e
  have h (a : G) (ha : a ∈ exclusive T I x) : a ∉ I.erase x := by
    intro mem
    obtain ⟨ne,m⟩ := mem_erase.mp mem
    exact (ex_mem.mp ha).2.2.2 a m ne (by simpa using b.zero)
  have ne : y ≠ z := by intro eq; exact e (by rw [eq,sub_self]; exact b.zero)
  have aux (a : G) (ha : a ∈ exclusive T I x) (w : G) (hw : w ∈ I.erase x) :
      w-a ∉ T ∧ a-w ∉ T := by
    have hn := (ex_mem.mp ha).2.2.2 w (mem_erase.mp hw).2 (mem_erase.mp hw).1
    exact ⟨hn,fun h => hn (flip b.sym h)⟩
  have hj : Independent T (insert y (insert z (I.erase x))) := by
    constructor
    · apply insert_subset (mem_erase.mpr ⟨(ex_mem.mp hy).1,(ex_mem.mp hy).2.1⟩)
      apply insert_subset (mem_erase.mpr ⟨(ex_mem.mp hz).1,(ex_mem.mp hz).2.1⟩)
      exact (erase_subset _ _).trans ind.1
    · intro a ha c hc he
      simp only [mem_insert] at ha hc
      rcases ha with rfl|rfl|ha <;> rcases hc with rfl|rfl|hc
      · contradiction
      · exact e
      · exact (aux _ hy _ hc).2
      · exact fun h => e (flip b.sym h)
      · contradiction
      · exact (aux _ hz _ hc).2
      · exact (aux _ hy _ ha).1
      · exact (aux _ hz _ ha).1
      · exact ind.2 _ (mem_erase.mp ha).2 _ (mem_erase.mp hc).2 he
  have m := maxi _ hj
  rw [card_insert_of_notMem (by simp [ne,h y hy]),card_insert_of_notMem (h z hz),
    card_erase_of_mem hx] at m
  omega
end EPDF.Critical
