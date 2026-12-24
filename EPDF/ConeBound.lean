import EPDF.Cone
namespace EPDF.Cone
open Finset
open scoped Classical
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {K : Type*} [Field K] [Fintype K] [Module K V]
local notation "q" => Fintype.card K
noncomputable def P (r : ℕ) (z : ℂ) := (-z^3+2*r*z^2+(r:ℂ)^2*z).re

lemma upper (r k : ℕ) : P r (r*((k:ℂ)-1)) ≤ 2*(r:ℝ)^3 := by
  have t : 0 ≤ (k:ℝ)*(k-2:ℝ)*(k-3:ℝ) := by
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ 3≤k by omega with e|e|e|e
    · norm_num [e]
    · norm_num [e]
    · norm_num [e]
    have : (3:ℝ)≤k := by exact_mod_cast e
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  unfold P
  have h : ∀ x : ℝ, P r x = -x^3+2*r*x^2+(r:ℝ)^2*x := by
    intro x
    unfold P
    exact (congrArg Complex.re (show -(x:ℂ)^3+2*r*x^2+(r:ℂ)^2*x =
      ((-x^3+2*r*x^2+(r:ℝ)^2*x:ℝ):ℂ) by push_cast; rfl)).trans (Complex.ofReal_re _)
  have a := h (r*((k:ℝ)-1))
  push_cast at a
  change P r _ ≤ _
  rw [a]
  linear_combination mul_nonneg (show 0 ≤ (r:ℝ)^3 by positivity) t

theorem sumP {T : Finset V} (D : Data K T) (card : Fintype.card V=q^4) :
    ∑ χ ∈ univ.erase (0:AddChar V ℂ), P q (W T χ) =
      -(q:ℝ)^4*triples T + 2*(q:ℝ)^7 + 2*(q:ℝ)^6 - 2*(q:ℝ)^5 - (q:ℝ)^4 := by
  obtain ⟨a,b,c⟩ := moments D
  have z : W T 0=(q:ℂ)^2 := by simp [W,D.size]
  rw [sum_erase_eq_sub (mem_univ _),z]
  unfold P
  rw [← Complex.re_sum,sum_add_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,← mul_sum,
    a,b,c,card,D.size,← Complex.sub_re]
  apply Eq.trans _ (Complex.ofReal_re _)
  congr 1
  push_cast
  ring

/-- Triple count includes the zero and collinear diagonal contributions. -/
theorem bound {A B : Finset V} (L : Data K A) (R : Data K B) (card : Fintype.card V=q^4)
    (ex : exactDifference (A : Set V) B) :
    2*((q:ℝ)-1)*(q^2-1:ℝ) ≤ (q:ℝ)*
      (triples A+triples B-2*((q:ℝ)^2+(q^2-1:ℝ)*q)) := by
  have p (χ : AddChar V ℂ) (h : χ ∈ univ.erase 0) :
      P q (W A χ)+P q (W B χ) ≤ 2*(q:ℝ)^3 := by
    have t := (exact_iff_fourier A B (by rw [card,L.size,R.size]; ring)).mp ex χ (mem_erase.mp h).1
    rw [negsum L] at t
    change W A χ*W B χ=0 at t
    have z : P q 0=0 := by simp [P]
    rcases mul_eq_zero.mp t with e|e
    · obtain ⟨k,hk⟩ := quantized R χ
      rw [e,hk,z,zero_add]; exact upper _ _
    obtain ⟨k,hk⟩ := quantized L χ
    rw [e,hk,z,add_zero]; exact upper _ _
  have h := sum_le_sum p
  have hn : 1 ≤ q^4 := Nat.pow_pos Fintype.card_pos
  rw [sum_add_distrib,sumP L card,sumP R card,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,card,Nat.cast_sub hn] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(q:ℝ)^3 by positivity)
  linear_combination h
end EPDF.Cone
