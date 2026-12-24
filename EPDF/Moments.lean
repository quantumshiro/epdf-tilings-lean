import EPDF.Energy
import EPDF.LeastSquares

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

theorem moment :
    (∑ g, ((total F g:ℝ) - if g=0 then (m:ℝ)*n else 0)^2) =
    ∑ i, ((energy (F.factors i):ℝ) - n^2) := by
  have p (g : G) : ((total F g:ℝ) - if g=0 then (m:ℝ)*n else 0)^2 =
      ∑ i, ((D F i g:ℝ)^2 - if g=0 then (n:ℝ)^2 else 0) := by
    by_cases hg : g=0
    · subst g; simp [D,total,count_sum,F.size]
    simp only [if_neg hg,sub_zero,sq]
    nth_rw 2 [total]
    rw [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : D F i g=0
    · simp [hi]
    rw [(isolated F hg (Nat.pos_of_ne_zero hi)).1]
  simp_rw [p]
  rw [sum_comm]
  simp [energy,D,sum_sub_distrib]

theorem cost_eq (a b : ℝ) :
    cost F a b = (∑ i, ((energy (F.factors i):ℝ) - n^2)) -
      2*b*((m:ℝ)*n*(n-1)) - 2*(a-b)*(∑ g ∈ support F, (total F g:ℝ)) +
      b^2*((n:ℝ)^2-1) + (a^2-b^2)*(m*(n-1:ℝ)) := by
  have h (g : G) : R F a b g ^ 2 =
      ((total F g:ℝ) - if g=0 then (m:ℝ)*n else 0)^2 -
      2*b*((total F g:ℝ) - if g=0 then (m:ℝ)*n else 0) -
      2*(a-b)*(if g ∈ support F then (total F g:ℝ) else 0) +
      (b^2 - if g=0 then b^2 else 0) +
      (if g ∈ support F then a^2-b^2 else 0) := by
    by_cases hg : g=0
    · subst g; simp [R,no_zero,D,total,count_sum,F.size]
    by_cases hs : g ∈ support F <;> simp [R,hg,hs] <;> ring
  have t : ∑ g, (total F g:ℝ) = (m:ℝ)*(n*n) := by
    simp only [total,Nat.cast_sum]
    rw [sum_comm]
    simp [D,← Nat.cast_sum,mass_diff,F.size]
  have hn : 1 ≤ n := by have := F.nontrivial_n; omega
  unfold cost
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,moment,
    ← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,t,sum_sub_distrib]
  simp [sum_ite_mem,F.group_size,support_size,Nat.cast_sub hn]
  ring

theorem formula (w : ℝ) (hm : (m:ℝ)<n+1)
    (s : ∑ g ∈ support F, (total F g:ℝ) = m*(n-1:ℝ)*w)
    (e : ∀ i, (energy (F.factors i):ℝ) = (n:ℝ)^2+n*(n-1:ℝ)*w) :
    level F (support F) + 2 = w ∧
    level F (AMD.outside F) = m*(n-w)/(n+1-(m:ℝ)) ∧
    leak F = (n-1:ℝ)*(n-w)/n^2 ∧
    critical F = (n-1:ℝ)*(n-w)*((n+1:ℝ)*w-m*n)/(n^2*(n+1-(m:ℝ))) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  have np : (0:ℝ)<n := by linarith
  have den : 0 < (n:ℝ)+1-m := by linarith
  have f := means F
  have ha := f.support_zero
  have r (g : G) (hg : g ∈ support F) : R F (level F (support F)+2) (level F (AMD.outside F)) g =
      (total F g:ℝ)-(level F (support F)+2) := by
    rw [R,if_neg (show g ≠ 0 from fun h => no_zero F (h ▸ hg)),if_pos hg]
  rw [sum_congr rfl r,sum_sub_distrib,s,sum_const,nsmul_eq_mul,support_size,Nat.cast_mul,
    Nat.cast_sub (show 1≤n by have := F.nontrivial_n; omega),Nat.cast_one] at ha
  have a := (mul_left_cancel₀ (mul_pos mp (show 0<(n:ℝ)-1 by linarith)).ne' (sub_eq_zero.mp ha)).symm
  have b := centered F _ _ f.center
  rw [a] at b
  have b' := (eq_div_iff den.ne').mpr ((mul_comm _ _).trans b.symm)
  refine ⟨a,b',by rw [leakage_formula F f.support_zero,a],?_⟩
  rw [critical,error,a,b',cost_eq,s]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring
end EPDF.Critical
