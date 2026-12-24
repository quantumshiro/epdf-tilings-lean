import EPDF.Defect
import EPDF.MarginRepair
namespace EPDF.Critical
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)
variable {a b : ℝ}
noncomputable def hat (f : G → ℝ) (χ : AddChar G ℂ) := ∑ x, (f x : ℂ)*χ x

omit [DecidableEq G] in
theorem pl (f : G → ℝ) :
    ∑ χ, ‖hat f χ‖^2 = (Fintype.card G:ℝ)*∑ g, (f g)^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← General.parseval (fun g => (f g : ℂ))]
  apply sum_congr rfl
  intro χ _
  rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp [hat,AddChar.map_neg_eq_conj]

noncomputable def missingDual := (dual G).filter fun χ =>
  ∀ i, ∑ x ∈ F.factors i, χ x = 0

def holes := univ.filter fun g => g ≠ 0 ∧ total F g = 0

theorem dual_value (fit : Fit F a b) {χ : AddChar G ℂ} (h : χ ∈ missingDual F) :
    hat (R F a b) χ = -(b:ℂ)*n := by
  obtain ⟨hne,h⟩ := mem_filter.mp h
  have nz : χ ≠ 0 := (mem_erase.mp hne).1
  have t : ∑ g, (total F g:ℂ)*χ g = 0 := by
    simp only [total,Nat.cast_sum,sum_mul]
    rw [sum_comm]
    simp [D,fourier_pair,h]
  have u : ∑ g, (∑ i, (hit (F.factors i) g:ℂ))*χ g = 0 := by
    simp only [sum_mul]
    rw [sum_comm]; simp [sum_hit,h]
  have e (g) : (R F a b g:ℂ) = (total F g:ℂ) - (b:ℂ) -
      ((a:ℂ)-b)*(∑ i, (hit (F.factors i) g:ℂ)) - (if g=0 then (b:ℂ)*n else 0) := by
    by_cases z : g=0
    · subst g
      have c : (m:ℂ)*(n-(a:ℂ)) = (n+1-(m:ℂ))*b := by
        exact_mod_cast centered F a b fit.center
      simp [R,total,D,count_sum,F.zero_mem,F.size,hit]
      linear_combination -c
    rw [← Nat.cast_sum,hits F z]
    by_cases hg : g ∈ support F <;> simp [R,hit,hg,z]
  have z : ∑ g, χ g = 0 := by rw [AddChar.sum_eq_ite,if_neg nz]
  simp only [hat,e,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,t,u,z,ite_mul,zero_mul]
  simp

theorem dual_gap (fit : Fit F a b) :
    b^2*max ((holes F).card:ℝ) ((missingDual F).card:ℝ) ≤ cost F a b := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _),max_le_iff]
  constructor
  · have z (g) (hg : g ∈ holes F) : R F a b g ^2 = b^2 := by
      obtain ⟨nz,e⟩ := (mem_filter.mp hg).2
      have out : g ∉ support F := by
        intro h
        rw [total_nonzero F nz] at e
        simp [hit,h] at e
      simp [R,nz,out,e]
    rw [mul_comm,← nsmul_eq_mul,← sum_const,← sum_congr rfl z]
    exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  · have z (χ) (h : χ ∈ missingDual F) : ‖hat (R F a b) χ‖^2 = b^2*(n:ℝ)^2 := by
      rw [dual_value F fit h,norm_mul,mul_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simp
    have w := sum_le_univ_sum_of_nonneg (s:=missingDual F)
      (fun χ => sq_nonneg ‖hat (R F a b) χ‖)
    rw [sum_congr rfl z,sum_const,nsmul_eq_mul,pl,F.group_size,Nat.cast_mul] at w
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := F.nontrivial_n;omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(n:ℝ)^2 by positivity)
    unfold cost
    linear_combination w
end EPDF.Critical
