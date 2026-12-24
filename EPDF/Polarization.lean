import EPDF.Repair
import EPDF.Cliques

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {lo hi μ k l : ℕ} {A B T : Finset G}

structure Cluster (T A : Finset G) : Prop where
  sub : A ⊆ T.erase 0
  adjacent : ∀ x ∈ A, ∀ y ∈ A, x-y ∈ T

lemma dense (b : Band T lo hi μ) (c : Cluster T A) {g : G} (hg : g ∈ diffSupport A) :
    3*A.card ≤ diffCount A A g + 2*hi := by
  have h (x : G) (hx : x ∈ A) : 2*A.card ≤ (nbr A x).card + hi := by
    let R := A.image (x-·)
    have sub : A ∪ R ⊆ nbr T x := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · exact mem_filter.mpr ⟨(mem_erase.mp (c.sub h)).2,c.adjacent x hx y h⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨c.adjacent x hx z hz,by simpa using (mem_erase.mp (c.sub hz)).2⟩
    have he : A ∩ R = nbr A x := by
      ext z
      rw [mem_inter,nbr,mem_filter]
      refine and_congr_right fun _ => ⟨?_,fun hz => mem_image.mpr ⟨x-z,hz,by abel⟩⟩
      intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      simpa using hy
    have size : R.card=A.card := card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)
    have a := card_union_add_card_inter A R
    rw [he] at a
    have hsub := card_le_card sub
    rw [card_nbr b.sym] at hsub
    obtain ⟨ne,t⟩ := mem_erase.mp (c.sub hx)
    have := (b.inside _ t ne).2
    omega
  obtain ⟨y,hy,x,hx,rfl⟩ := hg
  have := h x hx
  have := h y hy
  have := card_union_add_card_inter (nbr A x) (nbr A y)
  have := common A x y
  have := card_le_card (show nbr A x ∪ nbr A y ⊆ A from
    union_subset (filter_subset _ _) (filter_subset _ _))
  omega

lemma cluster_disjoint (b : Band T lo hi μ) (a : Cluster T A) (c : Cluster T B)
    (d : Disjoint A B) (size : 5*hi < 3*A.card+3*B.card) :
    supportDisjoint (A : Set G) B := by
  intro g ha hb
  by_contra nz
  have e := dense b a ha
  have f := dense b c hb
  obtain ⟨x,hx,y,hy,rfl⟩ := ha
  have u := (b.inside _ (a.adjacent y hy x hx) nz).2
  let g := y-x
  have p : diffCount A A g + diffCount B B g ≤ diffCount T T g := by
    rw [count_sum,count_sum,count_sum,← card_filter,← card_filter,← card_filter,
      ← card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))]
    refine card_le_card (union_subset ?_ ?_)
    · intro z hz
      have s := a.sub.trans (erase_subset _ _)
      exact mem_filter.mpr ⟨s (mem_filter.mp hz).1,s (mem_filter.mp hz).2⟩
    · intro z hz
      have s := c.sub.trans (erase_subset _ _)
      exact mem_filter.mpr ⟨s (mem_filter.mp hz).1,s (mem_filter.mp hz).2⟩
  unfold g at p
  omega

variable [Fintype G]

omit [DecidableEq G] in
theorem packing (A B : Finset G) (d : supportDisjoint (A : Set G) B) :
    A.card * B.card ≤ Fintype.card G := by
  have hu := (crossUnique_iff_supportDisjoint _ _).mpr d
  rw [← card_product]
  apply card_le_card_of_injOn (t := univ) (fun p : G × G => p.2-p.1) (fun _ _ => mem_univ _)
  intro p hp q hq he
  obtain ⟨a,b⟩ := hu _ _ _ _ (mem_product.mp hp).1 (mem_product.mp hq).1
    (mem_product.mp hp).2 (mem_product.mp hq).2 he
  exact Prod.ext a b

theorem cluster_packing (a : Cluster T A) (c : Cluster T B) (d : supportDisjoint (A : Set G) B)
    (S : Finset G) (h : supportDisjoint (T : Set G) S) :
    A.card*B.card*S.card ≤ Fintype.card G := by
  let D := (A ×ˢ B).image fun p => p.2-p.1
  have eq : D.card = A.card*B.card := by
    rw [show D = _ from rfl, card_image_of_injOn,card_product]
    intro p hp q hq he
    obtain ⟨u,v⟩ := (crossUnique_iff_supportDisjoint _ _).mpr d _ _ _ _
      (mem_product.mp hp).1 (mem_product.mp hq).1 (mem_product.mp hp).2 (mem_product.mp hq).2 he
    exact Prod.ext u v
  rw [← eq]
  apply packing
  rintro _ ⟨x,hx,y,hy,rfl⟩ hs
  obtain ⟨⟨x,u⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨y,v⟩,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨ax,bu⟩ := mem_product.mp hp
  obtain ⟨ay,bv⟩ := mem_product.mp hq
  exact h _ ⟨_,a.adjacent y ay x ax,_,c.adjacent v bv u bu,by dsimp; abel⟩ hs

/-- Finite, single-factor form of the intermediate-correlation obstruction.
No graph-theoretic classification or asymptotic hypotheses are needed. -/
theorem band_closed (S : Finset G) (ex : exactDifference (T : Set G) S)
    (b : Band T lo hi μ) (margin : l+1+k*μ ≤ lo)
    (width : 5*hi < 6*l) (big : T.card < k*l) (sq : T.card < l*l) :
    diffClosed (T : Set G) := by
  classical
  by_contra bad
  unfold diffClosed at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,e⟩ := bad
  have nx : x ≠ 0 := by intro z; exact e (by simpa [z] using b.sym y hy)
  have ny : y ≠ 0 := by intro z; exact e (by simpa [z] using hx)
  have ne : x ≠ y := by intro z; exact e (by simpa [z] using b.zero)
  have pair : Independent T {x,y} := by
    constructor
    · simp [insert_subset_iff,nx,ny]; exact ⟨hx,hy⟩
    · intro u hu v hv h
      have rev : y-x ∉ T := fun h => e (flip b.sym h)
      simp at hu hv
      grind
  let pool := T.powerset.filter (Independent T)
  have mem (J : Finset G) (h : Independent T J) : J ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (h.1.trans (erase_subset _ _)),h⟩
  obtain ⟨I,hiI,mx⟩ := exists_max_image pool Finset.card ⟨_,mem _ pair⟩
  have ind := (mem_filter.mp hiI).2
  have maxi (J : Finset G) (h : Independent T J) := mx _ (mem _ h)
  have ge := maxi _ pair
  rw [card_pair ne] at ge
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp ge
  have cl (z : G) (hz : z ∈ I) : Cluster T (exclusive T I z) := by
    refine ⟨fun w hw => mem_erase.mpr ⟨(ex_mem.mp hw).1,(ex_mem.mp hw).2.1⟩,?_⟩
    exact fun _ ha _ hb => clique b ind maxi hz ha hb
  have small := small_independent b ind margin big
  have lu := large b ind small.le margin hu
  have lv := large b ind small.le margin hv
  have dis := cluster_disjoint b (cl u hu) (cl v hv) (separate hv uv) (by omega)
  have pack := cluster_packing (cl u hu) (cl v hv) dis S (exact_implies_supportDisjoint ex)
  rw [← size_exact T S ex] at pack
  have pos : 0 < S.card := by
    obtain ⟨p,hp,_⟩ := ex 0
    exact card_pos.mpr ⟨p.2,hp.2.1⟩
  exact sq.not_ge ((Nat.mul_le_mul lu lv).trans (le_of_mul_le_mul_right pack pos))
end EPDF.Critical
