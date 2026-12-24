import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Abel
namespace EPDF

variable {G : Type*} [AddCommGroup G]

/-- The set of represented internal differences (including zero if nonempty). -/
def diffSupport (T : Set G) : Set G :=
  {g | ∃ x ∈ T, ∃ y ∈ T, y - x = g}

/-- Deletion of the origin, as a set. -/
def puncture (T : Set G) : Set G := {x | x ∈ T ∧ x ≠ 0}

def symmetric (T : Set G) : Prop := ∀ x ∈ T, -x ∈ T

/-- Every ambient element has a unique ordered cross-difference representation. -/
def exactDifference (A B : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 - p.1 = g

def crossUnique (A B : Set G) : Prop :=
  ∀ x x' y y' : G, x ∈ A → x' ∈ A → y ∈ B → y' ∈ B →
    y - x = y' - x' → x = x' ∧ y = y'

def supportDisjoint (A B : Set G) : Prop :=
  ∀ g : G, g ∈ diffSupport A → g ∈ diffSupport B → g = 0

def diffClosed (T : Set G) : Prop := ∀ x ∈ T, ∀ y ∈ T, x - y ∈ T

section Finite
variable [Fintype G] [DecidableEq G]

/-- Finite, equal-sized, symmetric, pairwise exact factors. -/
structure ExactFamily (n m : ℕ) where
  factors : Fin m → Finset G
  size : ∀ i, (factors i).card = n
  zero_mem : ∀ i, 0 ∈ factors i
  symm : ∀ i, symmetric (factors i : Set G)
  pair_exact : ∀ i j, i ≠ j → exactDifference (factors i : Set G) (factors j : Set G)
  group_size : Fintype.card G = n * n
  nontrivial_n : 2 ≤ n
  nontrivial_m : 2 ≤ m

def blocks {n m : ℕ} (F : ExactFamily (G := G) n m) (i : Fin m) : Finset G :=
  (F.factors i).erase 0

def support {n m : ℕ} (F : ExactFamily (G := G) n m) : Finset G :=
  Finset.univ.biUnion (blocks F)

def diffCount (A B : Finset G) (g : G) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.2 - p.1 = g)).card

def internalCount {n m : ℕ} (F : ExactFamily (G := G) n m) (g : G) : ℕ :=
  if g = 0 then 0 else ∑ i : Fin m, diffCount (blocks F i) (blocks F i) g

def externalCount {n m : ℕ} (F : ExactFamily (G := G) n m) (g : G) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else diffCount (blocks F i) (blocks F j) g

def IsDPDF {n m : ℕ} (F : ExactFamily (G := G) n m) : Prop :=
  ∃ α β : ℕ, ∀ g : G, g ≠ 0 →
    internalCount F g = if g ∈ support F then α else β

def IsEPDF {n m : ℕ} (F : ExactFamily (G := G) n m) (lam μe : ℕ) : Prop :=
  ∀ g : G, g ≠ 0 → externalCount F g = if g ∈ support F then lam else μe

end Finite
end EPDF
