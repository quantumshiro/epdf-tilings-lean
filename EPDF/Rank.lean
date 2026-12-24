import EPDF.Rows
namespace EPDF.Critical
open Finset
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {m : ℕ} (F : ExactFamily (G := V × V) (Fintype.card V) m)
local notation "n" => Fintype.card V

theorem constant_rows (w : ℕ) (hm : (m:ℝ)<n+1)
    (rows : ∀ i, ∃ f : V → V, F.factors i = graph f ∧ f 0 = 0 ∧
      ∀ a, a ≠ 0 → freq f a 0 = w ∧ ∑ x, freq f a x = n*w) :
    level F (support F) + 2 = w ∧
    level F (AMD.outside F) = m*(n-(w:ℝ))/(n+1-(m:ℝ)) ∧
    leak F = (n-1:ℝ)*(n-w)/n^2 ∧
    critical F = (n-1:ℝ)*(n-w)*((n+1:ℝ)*w-m*n)/(n^2*(n+1-(m:ℝ))) := by
  apply graph_formula F w hm
  intro i
  obtain ⟨f,h,z,t⟩ := rows i
  refine ⟨f,h,z,?_,fun a ha => by rw [(t a ha).2,(t a ha).1]⟩
  rw [sum_congr rfl (fun a ha => congrArg Nat.cast (t a (mem_erase.mp ha).1).1)]
  have p : 1 ≤ n := by have := F.nontrivial_n; omega
  simp [Nat.cast_sub p]

variable {K : Type*} [Field K] [Module K V]
noncomputable def kernelMean (f : V → V) :=
  (∑ a ∈ univ.erase (0:V), ((univ.filter fun y => polar f a y=0).card:ℝ))/(n-1:ℝ)

theorem rank_formula (f : V → V) (z : f 0 = 0)
    (add : ∀ a x y, polar f a (x+y) = polar f a x + polar f a y)
    (hm : (m:ℝ) < n+1)
    (slopes : ∀ i, ∃ s : K, F.factors i = graph (fun x => f x + s • x)) :
    let w := kernelMean f
    level F (support F) + 2 = w ∧
    level F (AMD.outside F) = m*(n-w)/(n+1-(m:ℝ)) ∧
    leak F = (n-1:ℝ)*(n-w)/n^2 ∧
    critical F = (n-1:ℝ)*(n-w)*((n+1:ℝ)*w-m*n)/(n^2*(n+1-(m:ℝ))) := by
  apply graph_formula F _ hm
  intro i
  obtain ⟨s,e⟩ := slopes i
  let g : V → V := fun x => f x+s • x
  have p : polar g = polar f := by
    funext a x
    simp only [polar,g,smul_add]
    abel
  have d (a x : V) : freq g a x = (univ.filter fun y => polar f a y = 0).card := by
    rw [shift_freq g a (by rw [p]; exact add a),p]
  refine ⟨g,e,by simp [g,z],?_,fun a _ => by simp [d]⟩
  have h : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  simp_rw [d,kernelMean,mul_div_cancel₀ _ (show (n:ℝ)-1 ≠ 0 by linarith)]
end EPDF.Critical
