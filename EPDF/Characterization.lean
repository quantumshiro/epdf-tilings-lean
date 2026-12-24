import EPDF.Structure

namespace EPDF
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- For a character χ, χ(-x) is the complex conjugate of χ(x). -/
omit [DecidableEq G] in
theorem exact_iff_fourier (A B : Finset G) (card : A.card * B.card = Fintype.card G) :
    exactDifference (A : Set G) B ↔
    ∀ χ : AddChar G ℂ, χ ≠ 0 → (∑ x ∈ A, χ (-x)) * (∑ y ∈ B, χ y) = 0 := by
  classical
  have tr (χ : AddChar G ℂ) :
      ∑ g, (diffCount A B g : ℂ) * χ g = (∑ x ∈ A, χ (-x)) * (∑ y ∈ B, χ y) := by
    rw [weighted]
    simp_rw [sub_eq_add_neg,χ.map_add_eq_mul,← sum_mul,← mul_sum]
    rw [mul_comm]
  constructor
  · intro h χ ne
    rw [← tr]
    simp [exact_count h, AddChar.sum_eq_ite,ne]
  intro h g
  have t (χ : AddChar G ℂ) :
      (∑ a, (diffCount A B a : ℂ) * χ a) * χ (-g) =
        if χ = 0 then (Fintype.card G : ℂ) else 0 := by
    rw [tr]
    split_ifs with e
    · subst χ; simp [← Nat.cast_mul,card]
    · rw [h χ e,zero_mul]
  have tot := sum_congr (s₁ := univ) rfl (fun χ _ => t χ)
  simp only [sum_mul,mul_assoc,← AddChar.map_add_eq_mul,sum_ite_eq',mem_univ,if_true] at tot
  rw [sum_comm] at tot
  simp only [← mul_sum, AddChar.sum_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,if_true] at tot
  have eq : (diffCount A B g : ℂ) = 1 :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
      (by rw [one_mul]; exact tot)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show diffCount A B g = 1 by exact_mod_cast eq)
  have aux (q : G × G) : q.1 ∈ A ∧ q.2 ∈ B ∧ q.2-q.1=g ↔ q=p := by
    conv_rhs => rw [← mem_singleton,← hp,mem_filter,mem_product,and_assoc]
  exact ⟨p,(aux p).mpr rfl,fun q hq => (aux q).mp hq⟩

omit [Fintype G] in
theorem cross_iff_count (A B : Finset G) :
    crossUnique (A : Set G) B ↔ ∀ g, diffCount A B g ≤ 1 := by
  simp only [diffCount,card_le_one_iff,mem_filter,mem_product]
  constructor
  · rintro hu g ⟨x,y⟩ ⟨x',y'⟩ ⟨⟨hx,hy⟩,he⟩ ⟨⟨hx',hy'⟩,he'⟩
    obtain ⟨a,b⟩ := hu x x' y y' hx hx' hy hy' (he.trans he'.symm)
    exact Prod.ext a b
  · intro h x x' y y' hx hx' hy hy' he
    have e : (x,y) = (x',y') := h (y-x) ⟨⟨hx,hy⟩,rfl⟩ ⟨⟨hx',hy'⟩,he.symm⟩
    exact Prod.mk.inj e

omit [Fintype G] in
private theorem split_support (A : Finset G) (hz : 0 ∈ A) (hs : symmetric (A : Set G)) (g : G) :
    g ∈ diffSupport (A : Set G) ↔
      g ∈ A ∨ g ∈ diffSupport (A.erase 0 : Set G) := by
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    by_cases xx : x=0
    · left; simpa [xx] using hy
    by_cases yy : y=0
    · left; simpa [yy] using hs x hx
    exact Or.inr ⟨x,mem_erase.mpr ⟨xx,hx⟩,y,mem_erase.mpr ⟨yy,hy⟩,rfl⟩
  · rintro (h|⟨x,hx,y,hy,e⟩)
    · exact ⟨0,hz,g,h,sub_zero _⟩
    exact ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,e⟩

theorem exact_iff_blocks (A B : Finset G) (card : A.card * B.card = Fintype.card G)
    (a : 0 ∈ A) (b : 0 ∈ B) (sa : symmetric (A : Set G)) (sb : symmetric (B : Set G))
    (dis : Disjoint (A.erase 0) (B.erase 0)) :
    exactDifference (A : Set G) B ↔
      (∀ g, diffCount (A.erase 0) (B.erase 0) g ≤ 1) ∧
      (∀ g ∈ B.erase 0, g ∉ diffSupport (A.erase 0 : Set G)) ∧
      (∀ g ∈ A.erase 0, g ∉ diffSupport (B.erase 0 : Set G)) := by
  rw [exact_iff_disjoint A B card,← cross_iff_count,crossUnique_iff_supportDisjoint]
  simp only [supportDisjoint,split_support A a sa,split_support B b sb,mem_erase]
  have hh (g : G) (ha : g ∈ A) (hb : g ∈ B) : g = 0 := by
    by_contra ne
    exact disjoint_left.mp dis (mem_erase.mpr ⟨ne,ha⟩) (mem_erase.mpr ⟨ne,hb⟩)
  grind
end EPDF
