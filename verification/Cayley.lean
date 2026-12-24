import Graph

/-! Subgroups from cliques and the packing obstruction in §5.3. -/
namespace EPDF.CliqueProof
open Finset Critical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T C : Finset G}
    {h : ℝ} {o : (0:G) ∈ T} {s : symmetric (T : Set G)}

def cayley (T : Finset G) (o : (0:G) ∈ T) (s : symmetric (T : Set G)) : Graph G where
  N x := T.image (fun t => x-t)
  self x := mem_image.mpr ⟨0,o,sub_zero x⟩
  sym := by
    intro x y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨-t,s t ht,by abel⟩

lemma memN {x y : G} : y ∈ (cayley T o s).N x ↔ x-y ∈ T := by
  change y ∈ T.image (fun t => x-t) ↔ _
  constructor
  · intro hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    simpa using ht
  · exact fun h' => mem_image.mpr ⟨_,h',by abel⟩

lemma degree (x : G) : ((cayley T o s).N x).card = T.card :=
  card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)

lemma common_count (x y : G) :
    ((cayley T o s).N x ∩ (cayley T o s).N y).card = diffCount T T (x-y) := by
  rw [count_sum,← card_filter]
  refine card_bij' (fun z _ => y-z) (fun t _ => y-t) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨p,q⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨memN.mp q,by rw [show x-y+(y-z)=x-z by abel]; exact memN.mp p⟩
  · intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    exact mem_inter.mpr ⟨memN.mpr (by rw [show x-(y-t)=x-y+t by abel];exact q),
      memN.mpr (by simpa using p)⟩
  · intros; abel
  · intros; abel

/-- Reflection in the unordered edge {0,c} preserves the large clique on it. -/
lemma reflect (un : Unique (cayley T o s) h) (z : (0:G) ∈ C)
    (sz : h ≤ C.card) (mx : Maximal (cayley T o s) C)
    {c : G} (hc : c ∈ C) (nc : c ≠ 0) {d : G} (hd : d ∈ C) : c-d ∈ C := by
  let B := C.image (fun t => c-t)
  have zero : (0:G) ∈ B := mem_image.mpr ⟨c,hc,sub_self c⟩
  have cl : Clique (cayley T o s) B := by
    intro u hu v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    apply memN.mpr
    rw [show c-p-(c-q)=q-p by abel]
    exact memN.mp (mx.1 _ hq _ hp)
  obtain ⟨D,sub,m⟩ := extend cl zero
  have eq : B.card = C.card := card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)
  have ge : h ≤ D.card := sz.trans (by exact_mod_cast eq ▸ card_le_card sub)
  have dc : c ∈ D := sub (mem_image.mpr ⟨0,z,sub_zero c⟩)
  have same : D = C := (un 0 c nc.symm (mx.1 _ z _ hc)).unique
    ⟨sub zero,dc,ge,m⟩ ⟨z,hc,sz,mx⟩
  rw [← same]
  exact sub (mem_image.mpr ⟨d,hd,rfl⟩)

/-- Subgroups from cliques. Two reflections give -d = (c-d)-c for c distinct from 0,d. -/
theorem subgroup_clique (un : Unique (cayley T o s) h) (hh : 3 ≤ h)
    (z : (0:G) ∈ C) (sz : h ≤ C.card) (mx : Maximal (cayley T o s) C) :
    ∃ H : AddSubgroup G, (H : Set G) = (C : Set G) := by
  have neg (d : G) (hd : d ∈ C) : -d ∈ C := by
    have ext : ¬ C ⊆ {0,d} := by
      intro sub
      have two := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_singleton] at two
      have three : 3 ≤ C.card := by exact_mod_cast hh.trans sz
      omega
    obtain ⟨c,hc,t⟩ := not_subset.mp ext
    simp only [mem_insert,mem_singleton,not_or] at t
    have cd := reflect un z sz mx hc t.1 hd
    have y := reflect un z sz mx cd (sub_ne_zero.mpr t.2) hc
    rwa [show c-d-c = -d by abel] at y
  have sub (c : G) (hc : c ∈ C) (d : G) (hd : d ∈ C) : c-d ∈ C := by
    by_cases nc : c=0
    · simpa [nc] using neg _ hd
    exact reflect un z sz mx hc nc hd
  exact ⟨{ carrier := (C : Set G)
           zero_mem' := z
           add_mem' := fun {c d} hc hd => by simpa using sub c hc (-d) (neg d hd)
           neg_mem' := fun {d} hd => neg d hd },rfl⟩

lemma closed_clique (un : Unique (cayley T o s) h) (hh : 3 ≤ h)
    (z : (0:G) ∈ C) (sz : h ≤ C.card) (mx : Maximal (cayley T o s) C) :
    diffClosed (C : Set G) := by
  obtain ⟨H,e⟩ := subgroup_clique un hh z sz mx
  rw [← e]
  exact fun _ hu _ hv => H.sub_mem hu hv


/-- The two subgroups in a nonclosed factor yield a set D = K-H = K+H.
Its own difference set still lies inside T-T. -/
theorem two_subgroups (un : Unique (cayley T o s) h) (hh : 3 ≤ h)
    (bad : ¬ diffClosed (T : Set G)) :
    ∃ D : Finset G, h*h ≤ D.card ∧ diffClosed (D : Set G) ∧ (0:G) ∈ D ∧
      diffSupport (D : Set G) ⊆ diffSupport (T : Set G) := by
  unfold diffClosed at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,ne⟩ := bad
  have nx : x ≠ 0 := by intro e; exact ne (by simpa [e] using s _ hy)
  have ny : y ≠ 0 := by intro e; exact ne (by simpa [e] using hx)
  have edge (x : G) (hx : x ∈ T) : x ∈ (cayley T o s).N 0 := memN.mpr (by simpa using s _ hx)
  obtain ⟨H,⟨zh,xh,sh,mh⟩,_⟩ := un _ _ nx.symm (edge _ hx)
  obtain ⟨K,⟨zk,yk,sk,mk⟩,_⟩ := un _ _ ny.symm (edge _ hy)
  have hc := closed_clique un hh zh sh mh
  have kc := closed_clique un hh zk sk mk
  have ht : H ⊆ T := fun p hp => by simpa using memN.mp (mh.1 p hp _ zh)
  have kt : K ⊆ T := fun p hp => by simpa using memN.mp (mk.1 p hp _ zk)
  have dis : supportDisjoint (H : Set G) K := by
    rintro z ⟨u,hu,v,hv,rfl⟩ ⟨w,hw,t,hh',eq⟩
    by_contra nz
    have a := hc v hv u hu
    have b : v-u ∈ K := eq ▸ show t-w ∈ K from kc t hh' w hw
    have same : H = K := (un 0 _ (Ne.symm nz) (edge _ (ht a))).unique
      ⟨zh,a,sh,mh⟩ ⟨zk,b,sk,mk⟩
    exact ne (ht (hc _ xh _ (same.symm ▸ yk)))
  let D := (H ×ˢ K).image fun p => p.2-p.1
  have card : D.card = H.card*K.card := by
    unfold D
    rw [card_image_of_injOn,card_product]
    intro p hp q hq eq
    obtain ⟨u,v⟩ := (crossUnique_iff_supportDisjoint _ _).mpr dis _ _ _ _
      (mem_product.mp hp).1 (mem_product.mp hq).1 (mem_product.mp hp).2 (mem_product.mp hq).2 eq
    exact Prod.ext u v
  have dc : diffClosed (D : Set G) := by
    intro p hp q hq
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨c,d⟩,cd,rfl⟩ := mem_image.mp hq
    obtain ⟨aa,bb⟩ := mem_product.mp ab
    obtain ⟨cc,dd⟩ := mem_product.mp cd
    exact mem_image.mpr ⟨(a-c,b-d),mem_product.mpr ⟨hc _ aa _ cc,kc _ bb _ dd⟩,by dsimp; abel⟩
  refine ⟨D,?_,dc,mem_image.mpr ⟨(0,0),mem_product.mpr ⟨zh,zk⟩,sub_self _⟩,?_⟩
  · rw [card,Nat.cast_mul]
    exact mul_le_mul sh sk (by linarith) (by positivity)
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    obtain ⟨⟨a,b⟩,ab,eq⟩ := mem_image.mp (show q-p ∈ D from dc _ hq _ hp)
    exact ⟨a,ht (mem_product.mp ab).1,b,kt (mem_product.mp ab).2,eq⟩

variable [Fintype G]

/-- Product bound used in §5.3, with both factors supplying a sum of subgroups. -/
theorem pair_bound {S : Finset G} {o' : (0:G) ∈ S} {s' : symmetric (S : Set G)}
    (un : Unique (cayley T o s) h) (un' : Unique (cayley S o' s') h)
    (hh : 3 ≤ h) (d : supportDisjoint (T : Set G) S)
    (bad : ¬ diffClosed (T : Set G)) (bad' : ¬ diffClosed (S : Set G)) :
    (h*h)*(h*h) ≤ Fintype.card G := by
  obtain ⟨D,dd,_,_,di⟩ := two_subgroups un hh bad
  obtain ⟨E,ee,_,_,ei⟩ := two_subgroups un' hh bad'
  have p := packing D E (fun _ a b => d _ (di a) (ei b))
  have pp : (D.card:ℝ)*E.card ≤ Fintype.card G := by exact_mod_cast p
  exact (mul_le_mul dd ee (by nlinarith) (by positivity)).trans pp

/-- Sharper: one sum of subgroups and any tiling complement already suffice. -/
theorem forced_closure (un : Unique (cayley T o s) h) (hh : 3 ≤ h)
    (sq : (T.card:ℝ) < h*h) (S : Finset G) (ex : exactDifference (T : Set G) S) :
    diffClosed (T : Set G) := by
  by_contra bad
  obtain ⟨D,dd,_,_,di⟩ := two_subgroups un hh bad
  have p := packing D S (fun _ a b => exact_implies_supportDisjoint ex _ (di a) b)
  rw [← size_exact T S ex] at p
  obtain ⟨t,ht,_⟩ := ex 0
  have sp : 0 < S.card := card_pos.mpr ⟨t.2,ht.2.1⟩
  exact sq.not_ge (dd.trans (by exact_mod_cast le_of_mul_le_mul_right p sp))

end EPDF.CliqueProof
