import EPDF.Definitions

/-! Original specifications. See EPDF.puncturing and EPDF.rigidity for proofs. -/
namespace EPDF
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def PuncturingTarget (n m : ℕ) : Prop :=
  ∀ F : ExactFamily (G := G) n m, IsEPDF F ((m-1)*(m-2)) (m*(m-1))

def RigidityTarget (n m : ℕ) : Prop :=
  ∀ F : ExactFamily (G := G) n m,
    IsDPDF F ↔ ∀ i, diffClosed (F.factors i : Set G)

end EPDF
