import EPDF.Bounds

/-! Large maximal cliques. We store the closed neighbourhood, so no ambient finiteness
assumption is needed. On an edge the common-neighbour count increases by two. -/
namespace EPDF.CliqueProof
open Finset Filter Topology
variable {V : Type*} [DecidableEq V]

structure Graph (V : Type*) where
  N : V → Finset V
  self : ∀ x, x ∈ N x
  sym : ∀ {x y}, y ∈ N x → x ∈ N y

variable (R : Graph V) (x : V)
def Clique (C : Finset V) : Prop := ∀ u ∈ C, ∀ v ∈ C, v ∈ R.N u
def Maximal (C : Finset V) : Prop :=
  Clique R C ∧ ∀ D, Clique R D → C ⊆ D → D ⊆ C
def Unique (h : ℝ) : Prop :=
  ∀ x y, x ≠ y → y ∈ R.N x →
    ∃! C : Finset V, x ∈ C ∧ y ∈ C ∧ h ≤ C.card ∧ Maximal R C

def openN := (R.N x).erase x
def Indep (I : Finset V) : Prop :=
  I ⊆ openN R x ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → v ∉ R.N u
def part (I : Finset V) (u : V) :=
  (openN R x ∩ R.N u) \ (I.erase u).biUnion R.N

variable {R x} {u v z : V} {I : Finset V} {a b c h : ℝ} {k : ℕ}

lemma part_iff : z ∈ part R x I u ↔
    z ∈ openN R x ∧ z ∈ R.N u ∧ ∀ v ∈ I, v ≠ u → z ∉ R.N v := by
  simp [part,and_assoc]
  grind

lemma part_disjoint (hv : v ∈ I) (ne : u ≠ v) :
    Disjoint (part R x I u) (part R x I v) := by
  exact disjoint_left.mpr fun _ hy hz =>
    (part_iff.mp hy).2.2 _ hv ne.symm (part_iff.mp hz).2.1

lemma part_clique (hi : Indep R x I)
    (mx : ∀ J, Indep R x J → J.card ≤ I.card) (hu : u ∈ I) :
    Clique R (part R x I u) := by
  intro y hy z hz
  by_contra e
  have aux (w : V) (hw : w ∈ part R x I u) (t : V) (ht : t ∈ I.erase u) :
      w ∉ R.N t ∧ t ∉ R.N w := by
    have H := (part_iff.mp hw).2.2 t (mem_erase.mp ht).2 (mem_erase.mp ht).1
    exact ⟨H,fun h' => H (R.sym h')⟩
  have outside (w : V) (hw : w ∈ part R x I u) : w ∉ I.erase u :=
    fun h' => (aux _ hw _ h').1 (R.self _)
  have ne : y ≠ z := by rintro rfl; exact e (R.self _)
  have hj : Indep R x (insert y (insert z (I.erase u))) := by
    constructor
    · exact insert_subset (part_iff.mp hy).1 (insert_subset (part_iff.mp hz).1
        ((erase_subset _ _).trans hi.1))
    intro p hp q hq hn
    simp only [mem_insert] at hp hq
    rcases hp with rfl|rfl|hp <;> rcases hq with rfl|rfl|hq
    · contradiction
    · exact e
    · exact (aux _ hy _ hq).2
    · exact fun h' => e (R.sym h')
    · contradiction
    · exact (aux _ hz _ hq).2
    · exact (aux _ hy _ hp).1
    · exact (aux _ hz _ hp).1
    · exact hi.2 _ (mem_erase.mp hp).2 _ (mem_erase.mp hq).2 hn
  have m := mx _ hj
  rw [card_insert_of_notMem (by simp [ne,outside y hy]),card_insert_of_notMem (outside z hz),
    card_erase_of_mem hu] at m
  omega

lemma union_bound (f : V → Finset V) (sz : I.card ≤ k) (hc : 0 ≤ c)
    (each : ∀ i ∈ I, ((f i).card : ℝ) ≤ c) :
    ((I.biUnion f).card : ℝ) ≤ k*c := by
  have h' := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at h'
  have h'' := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := I) (t := f))
  rw [Nat.cast_sum] at h''
  exact h''.trans (h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) hc))

structure Counts (R : Graph V) (a b c : ℝ) : Prop where
  pos : 0 ≤ c
  edge : ∀ u v, u ≠ v → v ∈ R.N u →
    a ≤ (R.N u ∩ R.N v).card ∧ ((R.N u ∩ R.N v).card : ℝ) ≤ b
  off : ∀ u v, v ∉ R.N u → ((R.N u ∩ R.N v).card : ℝ) ≤ c

lemma loss (B : Counts R a b c) (hi : Indep R x I) (sz : I.card ≤ k) (hu : u ∈ I) :
    (((R.N u) ∩ (I.erase u).biUnion R.N).card : ℝ) ≤ k*c := by
  rw [inter_biUnion]
  exact union_bound _ ((card_le_card (erase_subset _ _)).trans sz) B.pos fun v hv =>
    B.off _ _ (hi.2 _ hu _ (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm)

lemma lower (B : Counts R a b c) (hz : z ∈ openN R x) :
    a ≤ ((openN R x ∩ R.N z).card : ℝ) + 1 := by
  obtain ⟨ne,hz'⟩ := mem_erase.mp hz
  have sub : R.N x ∩ R.N z ⊆ insert x (openN R x ∩ R.N z) := by
    intro y hy
    obtain ⟨p,q⟩ := mem_inter.mp hy
    by_cases e : y=x
    · simp [e]
    exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨e,p⟩,q⟩)
  exact (B.edge x z ne.symm hz').1.trans
    (by exact_mod_cast (card_le_card sub).trans (card_insert_le _ _))

lemma size_part (B : Counts R a b c) (hi : Indep R x I) (sz : I.card ≤ k)
    (hu : u ∈ I) (margin : h + 1 + k*c ≤ a) : h ≤ (part R x I u).card := by
  have sub : openN R x ∩ R.N u ⊆ part R x I u ∪ (R.N u ∩ (I.erase u).biUnion R.N) := by
    intro z hz
    by_cases t : z ∈ (I.erase u).biUnion R.N
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).2,t⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,t⟩)
  have s := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at s
  linarith [loss B hi sz hu,lower B (hi.1 hu)]

lemma small (B : Counts R a b c) (hi : Indep R x I)
    (margin : h + 1 + k*c ≤ a) (big : ((R.N x).card : ℝ) < k*h) : I.card < k := by
  by_contra! t
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq t
  have hj : Indep R x J := ⟨sub.trans hi.1,fun p hp q hq => hi.2 p (sub hp) q (sub hq)⟩
  have s : J.biUnion (part R x J) ⊆ R.N x := by
    intro z hz
    obtain ⟨_,_,hz'⟩ := mem_biUnion.mp hz
    exact (mem_erase.mp (part_iff.mp hz').1).2
  have e := card_le_card s
  rw [card_biUnion (fun _ _ _ hv ne => part_disjoint hv ne)] at e
  have p := sum_le_sum (s := J) fun u hu => size_part B hj sz.le hu margin
  rw [sum_const,nsmul_eq_mul,sz] at p
  exact big.not_ge (p.trans (by exact_mod_cast e))


lemma extend {C : Finset V} (cl : Clique R C) (hx : x ∈ C) :
    ∃ D, C ⊆ D ∧ Maximal R D := by
  classical
  let pool := (R.N x).powerset.filter fun D => C ⊆ D ∧ Clique R D
  have mem (D : Finset V) (s : C ⊆ D) (d : Clique R D) : D ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun _ hy => d _ (s hx) _ hy),s,d⟩
  obtain ⟨D,hd,m⟩ := exists_max_image pool Finset.card ⟨C,mem C Subset.rfl cl⟩
  obtain ⟨s,d⟩ := (mem_filter.mp hd).2
  exact ⟨D,s,d,fun E e t => (eq_of_subset_of_card_le t (m E (mem E (s.trans t) e))).symm.subset⟩

lemma through (B : Counts R a b c) (hz : z ∈ openN R x)
    (margin : h + 1 + k*c ≤ a) (big : ((R.N x).card : ℝ) < k*h)
    (cover : 1 + k*(c + k*c) < a) :
    ∃ C : Finset V, x ∈ C ∧ z ∈ C ∧ h ≤ C.card ∧ Maximal R C := by
  classical
  let pool := (openN R x).powerset.filter (Indep R x)
  have mem (J : Finset V) (hj : Indep R x J) : J ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr hj.1,hj⟩
  obtain ⟨I,hI,m⟩ := exists_max_image pool Finset.card
    ⟨∅,mem _ ⟨empty_subset _,by simp⟩⟩
  have hi := (mem_filter.mp hI).2
  have mx (J : Finset V) (hj : Indep R x J) := m J (mem J hj)
  have sz := (small B hi margin big).le
  have dom (w : V) (hw : w ∈ openN R x) : ∃ u ∈ I, w ∈ R.N u := by
    by_contra! bad
    have notin : w ∉ I := fun p => bad w p (R.self _)
    have t : Indep R x (insert w I) := by
      refine ⟨insert_subset hw hi.1,?_⟩
      intro y hy q hq ne
      rcases mem_insert.mp hy with rfl|p <;> rcases mem_insert.mp hq with rfl|q'
      · contradiction
      · exact fun e => bad _ q' (R.sym e)
      · exact bad _ p
      · exact hi.2 _ p _ q' ne
    have := mx _ t
    rw [card_insert_of_notMem notin] at this
    omega
  have hit : ∃ u ∈ I, ∀ w ∈ part R x I u, w ∈ R.N z := by
    by_contra! bad
    let W := openN R x ∩ R.N z
    have sub : W ⊆ I.biUnion (fun u => W ∩ R.N u) := by
      intro y hy
      obtain ⟨u,hu,p⟩ := dom y (mem_inter.mp hy).1
      exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨hy,p⟩⟩
    have bd (u : V) (hu : u ∈ I) : ((W ∩ R.N u).card : ℝ) ≤ c + k*c := by
      obtain ⟨w,hw,nw⟩ := bad u hu
      have sub' : W ∩ R.N u ⊆
          (R.N z ∩ R.N w) ∪ (R.N u ∩ (I.erase u).biUnion R.N) := by
        intro y hy
        obtain ⟨p,q⟩ := mem_inter.mp hy
        obtain ⟨r,s⟩ := mem_inter.mp p
        by_cases e : y ∈ (I.erase u).biUnion R.N
        · exact mem_union_right _ (mem_inter.mpr ⟨q,e⟩)
        have hy' : y ∈ part R x I u := mem_sdiff.mpr ⟨mem_inter.mpr ⟨r,q⟩,e⟩
        exact mem_union_left _ (mem_inter.mpr ⟨s,part_clique hi mx hu _ hw _ hy'⟩)
      have t := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub').trans (card_union_le _ _))
      rw [Nat.cast_add] at t
      exact t.trans (add_le_add (B.off _ _ nw) (loss B hi sz hu))
    have hc := B.pos
    have le := ((Nat.cast_le (α := ℝ)).mpr (card_le_card sub)).trans
      (union_bound _ sz (by positivity) bd)
    have l := lower B hz
    change a ≤ (W.card : ℝ) + 1 at l
    linarith
  obtain ⟨u,hu,p⟩ := hit
  have add (v : V) (C : Finset V) (d : Clique R C) (q : C ⊆ R.N v) :
      Clique R (insert v C) := by
    intro y hy w hw
    rcases mem_insert.mp hy with rfl|py <;> rcases mem_insert.mp hw with rfl|pw
    · exact R.self _
    · exact q pw
    · exact R.sym (q py)
    · exact d _ py _ pw
  have cl := add x _ (add z _ (part_clique hi mx hu) (fun _ hw => p _ hw))
    (insert_subset (mem_erase.mp hz).2 (fun _ hy => (mem_erase.mp (part_iff.mp hy).1).2))
  obtain ⟨D,s,d⟩ := extend cl (mem_insert_self _ _)
  have sub : part R x I u ⊆ D := fun _ hw => s (mem_insert_of_mem (mem_insert_of_mem hw))
  exact ⟨D,s (mem_insert_self _ _),s (mem_insert_of_mem (mem_insert_self _ _)),
    (size_part B hi sz hu margin).trans (by exact_mod_cast card_le_card sub),d⟩

/-- Explicit finite version. Closed neighbourhoods have size degree + 1. -/
theorem finite_cliques (B : Counts R a b c)
    (margin : h + 1 + k*c ≤ a) (big : ∀ x, ((R.N x).card : ℝ) < k*h)
    (cover : 1 + k*(c + k*c) < a) (sep : b+c < 2*h) : Unique R h := by
  intro x z ne hz
  obtain ⟨C,hx,ht,hc,m⟩ := through B (mem_erase.mpr ⟨ne.symm,hz⟩) margin (big x) cover
  refine ⟨C,⟨hx,ht,hc,m⟩,?_⟩
  rintro D ⟨dx,dz,hd,d⟩
  have sub : C ∪ D ⊆ R.N x ∩ R.N z := by
    refine union_subset (fun y hy => mem_inter.mpr ⟨m.1 _ hx _ hy,m.1 _ ht _ hy⟩)
      (fun y hy => mem_inter.mpr ⟨d.1 _ dx _ hy,d.1 _ dz _ hy⟩)
  have bound := ((Nat.cast_le (α := ℝ)).mpr (card_le_card sub)).trans (B.edge _ _ ne hz).2
  have tall : c < ((C ∩ D).card : ℝ) := by
    have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) (card_union_add_card_inter C D)
    simp only [Nat.cast_add] at eq
    linarith
  have cl : Clique R (C ∪ D) := by
    intro u hu v hv
    by_contra e
    have inc (p : V) (hp : p ∈ C ∪ D) : C ∩ D ⊆ R.N p := by
      rcases mem_union.mp hp with r|r
      · exact fun _ hw => m.1 _ r _ (mem_inter.mp hw).1
      · exact fun _ hw => d.1 _ r _ (mem_inter.mp hw).2
    have t := card_le_card (subset_inter (inc u hu) (inc v hv))
    exact tall.not_ge (((Nat.cast_le (α := ℝ)).mpr t).trans (B.off _ _ e))
  exact Subset.antisymm (subset_union_right.trans (m.2 _ cl subset_union_left))
    (subset_union_left.trans (d.2 _ cl subset_union_right))


/-- The slack in the uniform estimates may depend on the graph size. -/
lemma scaled {n r e : ℝ} (np : 0 < n) (he : 0 ≤ e)
    (deg : ∀ x, ((R.N x).card : ℝ) = n)
    (bd : Counts R ((r-e)*n) ((r+e)*n) (e*n))
    (many : 2 < k*r)
    (tiny : 20*(1/n + (1+(k:ℝ)+k*k)*e) < r) :
    Unique R (3*r*n/4) := by
  have t := mul_lt_mul_of_pos_right tiny np
  have hn : 1/n*n = 1 := one_div_mul_cancel np.ne'
  have h₁ : 0 ≤ e*n := by positivity
  have h₂ : 0 ≤ k*(e*n) := by positivity
  have h₃ : 0 ≤ k*(k*(e*n)) := by positivity
  apply finite_cliques bd (k := k)
  · linarith
  · intro x
    rw [deg]
    linarith [mul_lt_mul_of_pos_right many np]
  · linarith
  · linarith

/-- Large maximal cliques. The bounds concern ordinary common neighbours (both endpoints
removed on edges), with one error sequence uniform in the vertices. -/
theorem unique_large_cliques {W : ℕ → Type*} [∀ j, DecidableEq (W j)]
    (S : ∀ j, Graph (W j)) {n : ℕ → ℕ} {e : ℕ → ℝ} {ρ : ℝ}
    (grow : Tendsto n atTop atTop) (pos : 0 < ρ)
    (lim : Tendsto e atTop (𝓝 0)) (nonneg : ∀ j, 0 ≤ e j)
    (degree : ∀ j x, ((S j).N x).card = n j)
    (near : ∀ j x y, x ≠ y → y ∈ (S j).N x →
      |(((S j).N x ∩ (S j).N y).card : ℝ) - 2 - ρ*n j| ≤ e j*n j)
    (far : ∀ j x y, y ∉ (S j).N x →
      (((S j).N x ∩ (S j).N y).card : ℝ) ≤ e j*n j) :
    ∀ᶠ j in atTop, Unique (S j) (3*ρ*n j/4) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ρ)
  have many := (div_lt_iff₀ pos).mp hk
  have inc : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have l := ((inc.const_div_atTop 1).add
    ((lim.add (inc.const_div_atTop 2)).const_mul (1+(k:ℝ)+k*k))).const_mul 20
  simp only [add_zero,mul_zero] at l
  filter_upwards [inc.eventually (eventually_gt_atTop 0),l.eventually (gt_mem_nhds pos)]
    with j np t
  have ep := nonneg j
  have eq : 2/(n j:ℝ)*n j = 2 := div_mul_cancel₀ _ np.ne'
  apply scaled np (show 0 ≤ e j + 2/(n j:ℝ) by positivity)
    (fun x => by exact_mod_cast degree j x) _ many t
  refine ⟨by positivity,?_,?_⟩
  · intro x y ne hy
    obtain ⟨a',b'⟩ := abs_le.mp (near j x y ne hy)
    constructor <;> linarith
  · intro x y hy
    linarith [far j x y hy]

end EPDF.CliqueProof
