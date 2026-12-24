import EPDF.Definitions

/-! Set-theoretic foundations of exact factorization. -/
namespace EPDF
variable {G : Type*} [AddCommGroup G]

theorem exact_implies_crossUnique {A B : Set G} (h : exactDifference A B) :
    crossUnique A B := by
  intro x x' y y' hx hx' hy hy' heq
  rcases h (y - x) with ⟨p, _, hp⟩
  have h₁ : (x, y) = p := hp (x, y) ⟨hx, hy, rfl⟩
  have h₂ : (x', y') = p := hp (x', y') ⟨hx', hy', heq.symm⟩
  have hpair := h₁.trans h₂.symm
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

theorem crossUnique_iff_supportDisjoint (A B : Set G) :
    crossUnique A B ↔ supportDisjoint A B := by
  constructor
  · intro hu g ha hb
    rcases ha with ⟨a, ha, a', ha', hga⟩
    rcases hb with ⟨b, hb, b', hb', hgb⟩
    have he : b - a = b' - a' := by
      calc
        b - a = (b' - a') + (a' - a) - (b' - b) := by abel
        _ = b' - a' := by rw [hga, hgb]; abel
    have hsame := (hu a a' b b' ha ha' hb hb' he).1
    calc
      g = a' - a := hga.symm
      _ = 0 := by rw [hsame, sub_self]
  · intro hd x x' y y' hx hx' hy hy' heq
    have he : y' - y = x' - x := by
      calc
        y' - y = (y' - x') - (y - x) + (x' - x) := by abel
        _ = x' - x := by rw [← heq]; abel
    have hz : x' - x = 0 := hd (x' - x)
      ⟨x, hx, x', hx', rfl⟩ ⟨y, hy, y', hy', he⟩
    exact ⟨(sub_eq_zero.mp hz).symm, (sub_eq_zero.mp (he.trans hz)).symm⟩

theorem exact_implies_supportDisjoint {A B : Set G} (h : exactDifference A B) :
    supportDisjoint A B :=
  (crossUnique_iff_supportDisjoint A B).mp (exact_implies_crossUnique h)

theorem exact_inter_only_zero {A B : Set G} (ha : (0 : G) ∈ A) (hb : (0 : G) ∈ B)
    (h : exactDifference A B) {g : G} (hga : g ∈ A) (hgb : g ∈ B) : g = 0 := by
  have hu := exact_implies_crossUnique h
  exact (hu g 0 g 0 hga ha hgb hb (by simp)).1

/-- Local puncturing principle: a cross difference survives deletion of both
origins exactly outside the two completed factors. See also EPDF.remove_origins. -/
theorem punctured_rep_iff {A B : Set G} (ha : (0 : G) ∈ A) (hb : (0 : G) ∈ B)
    (hs : symmetric A) (he : exactDifference A B) (g : G) :
    (∃ x ∈ puncture A, ∃ y ∈ puncture B, y - x = g) ↔
      g ∉ A ∧ g ∉ B := by
  have hu := exact_implies_crossUnique he
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, y, ⟨hy, hy0⟩, hxy⟩
    constructor
    · intro hga
      have hz : y - x = (0 : G) - (-g) := by simpa using hxy
      exact hy0 (hu x (-g) y 0 hx (hs g hga) hy hb hz).2
    · intro hgb
      have hz : y - x = g - (0 : G) := by simpa using hxy
      exact hx0 (hu x 0 y g hx ha hy hgb hz).1
  · rintro ⟨hga, hgb⟩
    rcases he g with ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, _⟩
    have hx0 : x ≠ 0 := by
      intro h0
      have : y = g := by simpa [h0] using hxy
      exact hgb (by simpa [← this] using hy)
    have hy0 : y ≠ 0 := by
      intro h0
      have : -x = g := by simpa [h0] using hxy
      exact hga (by simpa [← this] using hs x hx)
    exact ⟨x, ⟨hx, hx0⟩, y, ⟨hy, hy0⟩, hxy⟩

/-- If one finite-group factor is difference-closed, its set is a subgroup.
This is the elementary endpoint, not the difficult positive-beta exclusion. -/
def subgroupOfDiffClosed (T : Set G) (h0 : (0 : G) ∈ T)
    (hc : diffClosed T) : AddSubgroup G where
  carrier := T
  zero_mem' := h0
  add_mem' := by
    intro x y hx hy
    have hy' : -y ∈ T := by simpa using hc 0 h0 y hy
    simpa using hc x hx (-y) hy'
  neg_mem' := by
    intro x hx
    simpa using hc 0 h0 x hx

end EPDF
