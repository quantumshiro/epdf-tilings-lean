import EPDF.Graphs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace EPDF
variable {K : Type*} [Field K]

theorem anisotropic (ns : ¬IsSquare (-1:K)) (x y : K) (h : x^2+y^2=0) :
    x = 0 ∧ y = 0 := by
  by_cases e : y=0
  · simp [e] at h
    exact ⟨h,e⟩
  apply False.elim
  apply ns
  exact ⟨x/y,by field_simp; linear_combination -h⟩

variable [Fintype K] [CharP K 3]

/-- Direct permutation proof. The difference quotient in characteristic 3
is the anisotropic form (X-Y)²+Y², with X=t²+u² and Y=tu+a². -/
theorem quintic_permutation (ns : ¬IsSquare (-1:K)) (a : K) :
    Function.Bijective (fun x : K => (x+a)^5+x^5) := by
  have three : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  have two : (2:K) ≠ 0 := by
    intro h
    exact one_ne_zero (α := K) (by linear_combination three-h)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro x y he
  let t := x-a
  let u := y-a
  let X := t^2+u^2
  let Y := t*u+a^2
  have center (z : K) : (z+a)^5+z^5 = ((z-a)-a)^5+((z-a)+a)^5 := by
    rw [show z+a=z-a-a by linear_combination a*three,sub_add_cancel]
  dsimp only at he
  rw [center x,center y] at he
  have fact : 2*(t-u)*(X^2+X*Y-Y^2) = 0 := by
    change (t-a)^5+(t+a)^5=(u-a)^5+(u+a)^5 at he
    unfold X Y
    linear_combination he - 2*(t-u)*(3*a^2*(t^2+u^2)+4*a^2*t*u+2*a^4)*three
  rcases mul_eq_zero.mp fact with e|e
  · exact sub_left_inj.mp (sub_eq_zero.mp (mul_eq_zero.mp e |>.resolve_left two) : x-a=y-a)
  have h := anisotropic ns (X-Y) Y (by linear_combination e + (Y^2-X*Y)*three)
  have p := anisotropic ns t u (show X=0 by rw [sub_eq_zero.mp h.1,h.2])
  exact sub_left_inj.mp (p.1.trans p.2.symm : x-a=y-a)

omit [CharP K 3] in
theorem pcn_nonsquare (k : ℕ) (card : Fintype.card K = 3^(2*k+1)) : ¬IsSquare (-1:K) := by
    rw [FiniteField.isSquare_neg_one_iff,card]
    have mod : 3^(2*k+1) % 4 = 3 := by
      clear card
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add,Nat.mul_mod,ih]
        decide
    exact not_not.mpr mod

variable [DecidableEq K]
theorem pcn_family (k : ℕ) (card : Fintype.card K = 3^(2*k+1)) :
    ∃ F : ExactFamily (G := K × K) (Fintype.card K) 2,
      F.factors 0 = graph (fun x => x^5) ∧ F.factors 1 = graph (fun x => -(x^5)) ∧
      IsEPDF F 0 2 := by
  have ns := pcn_nonsquare k card
  let f : Fin 2 → K → K := fun i x => if i=0 then x^5 else -(x^5)
  have p : ∀ i j, i ≠ j → ∀ a, Function.Bijective (fun x => f j (a+x)-f i x) := by
    intro i j ne
    rw [← graph_exact]
    have h := (pcn_exact (fun x : K => x^5)).mpr (quintic_permutation ns)
    have d := exact_implies_supportDisjoint h
    by_cases hi : i=0
    · simpa [f,hi,show j ≠ 0 by omega] using h
    · have hj : j=0 := by omega
      apply (exact_iff_disjoint _ _ (by simp)).mpr
      simp only [f,hi,hj,if_true,if_false]
      exact fun g hb ha => d g ha hb
  obtain ⟨F,hF⟩ := graph_family f (by simp [f]) (by
    intro i x; simp [f]; split <;> ring) p (Fintype.one_lt_card) (by decide)
  exact ⟨F,by simp [hF,f], by simp [hF,f],puncturing F⟩
end EPDF
