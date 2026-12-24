import EPDF.Circle
namespace EPDF.Quintic
open Finset Critical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [DecidableEq K]
local notation "n" => Fintype.card K

theorem row (ns : ¬IsSquare (-1:K)) {a : K} (ha : a ≠ 0) (t : K) :
    freq (fun x => x^5) a (t+a) + (if t=0 then 1 else 0) =
      2 + (univ.filter fun u : K => t^2+u^2=a^2).card := by
  let S := univ.filter fun u : K => t^2+u^2=a^2
  have e : freq (fun x => x^5) a (t+a) = (insert t (insert (-t) S)).card := by
    rw [freq,graph_counts]
    symm
    refine card_bij' (fun u _ => u+a) (fun y _ => y-a) ?_ ?_ (by simp) (by simp)
    · simp [collision ha,S]
    intro y hy
    have h := (collision ha t (y-a)).mp (by simpa using (mem_filter.mp hy).2)
    simpa [S]
  have h : t^2+t^2 ≠ a^2 := by
    intro h
    exact ha (anisotropic ns a t (by linear_combination -h+t^2*(three (K:=K)))).1
  have s : -t ∉ S := by simp [S,h]
  rw [e]
  by_cases ht : t=0
  · subst t
    simp only [neg_zero,insert_idem,if_true] at *
    rw [card_insert_of_notMem s]
    unfold S; omega
  have u : t ≠ -t := fun e => mul_ne_zero two ht (by linear_combination e)
  rw [card_insert_of_notMem (by simp [S,u,h]),card_insert_of_notMem s,if_neg ht]
  unfold S; omega

theorem rows (ns : ¬IsSquare (-1:K)) {a : K} (ha : a ≠ 0) :
    freq (fun x => x^5) a 0 = 3 ∧ ∑ x, freq (fun x => x^5) a x = n*3 := by
  constructor
  · have h := row ns ha (-a)
    simp [ha,show ∀ u : K, a^2+u^2=a^2 ↔ u=0 from fun u => by simp] at h
    rw [show (univ.filter fun x : K => x=0) = {0} by ext; simp,card_singleton] at h
    exact h
  have h := sum_congr (s₁ := univ) rfl (fun t _ => row ns ha t)
  rw [sum_add_distrib,sum_add_distrib,circle ns ha] at h
  have e : ∑ t, freq (fun x => x^5) a (t+a) = ∑ x, freq (fun x => x^5) a x :=
    Equiv.sum_comp (Equiv.addRight a) (freq (fun x => x^5) a)
  rw [e] at h
  simp at h
  omega

theorem statistics (ns : ¬IsSquare (-1:K))
    (F : ExactFamily (G := K × K) (Fintype.card K) 2)
    (h0 : F.factors 0 = graph (fun x => x^5)) (h1 : F.factors 1 = graph (fun x => -(x^5))) :
    level F (support F) = 1 ∧
    level F (AMD.outside F) = 2*(n-3:ℝ)/(n-1:ℝ) ∧
    critical F = 1-9/(n:ℝ)^2 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  have p : (0:ℝ)<n := by linarith
  have d : (n:ℝ)-1 ≠ 0 := by linarith
  have b : ((2:ℕ):ℝ)<n+1 := by push_cast; linarith
  have t := constant_rows F 3 b (by
    intro i
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact ⟨_,h0,by simp,fun _ ha => rows ns ha⟩
    refine ⟨_,h1,by simp,fun a ha => ?_⟩
    have e (x : K) : freq (fun z => -(z^5)) a x = freq (fun z => z^5) a x := by
      simp only [freq,graph_counts,show ∀ y z : K, -y - -z = -(y-z) by intros; abel,neg_inj]
    simp_rw [e]
    exact rows ns ha)
  push_cast at t
  rw [show (n:ℝ)+1-2=n-1 by ring] at t
  refine ⟨by linarith [t.1],t.2.1,?_⟩
  rw [t.2.2.2]
  field_simp
  ring
end EPDF.Quintic
