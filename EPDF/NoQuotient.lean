import EPDF.Constructions

namespace EPDF
open Finset Critical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

/-- Each occupied coset of the kernel H has k points of each factor
occupying it. For a subgroup this is the common uniform fibre condition. -/
def uniformFibres (H : Finset G) (k : ℕ) :=
  ∀ i, ∀ x ∈ F.factors i, ((F.factors i).filter fun y => y-x ∈ H).card=k

theorem quotient_cap {k c : ℕ} (hk : 2 ≤ k) (H : Finset G) (zero : 0 ∈ H)
    (size : H.card=k^2) (fib : uniformFibres F H k)
    (cap : ∀ i, ∀ g : G, g ≠ 0 → D F i g ≤ c) :
    m*n ≤ c*(k+1) := by
  have h (i) : ∑ g ∈ H, D F i g=n*k := by
    have e := weighted (F.factors i) (F.factors i) (fun g => (hit H g:ℤ))
    simp only [hit,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero] at e
    rw [sum_ite_mem,univ_inter] at e
    have r : ∑ g ∈ H, D F i g = ∑ x ∈ F.factors i, ∑ y ∈ F.factors i,
        if y-x ∈ H then 1 else 0 := by unfold D; exact_mod_cast e
    rw [r]
    have t (x) (hx : x ∈ F.factors i) :
        (∑ y ∈ F.factors i, if y-x ∈ H then 1 else 0 : ℕ)=k := by
      rw [← card_filter]; exact fib i x hx
    rw [sum_congr rfl t,sum_const,F.size,smul_eq_mul]
  have t : ∑ g ∈ H, total F g=m*(n*k) := by
    unfold total; rw [sum_comm]; simp [h]
  have u (g) (hg : g ∈ H.erase 0) : total F g ≤ c := by
    by_cases p : ∃ i, 0<D F i g
    · obtain ⟨i,hi⟩ := p
      rw [(isolated F (mem_erase.mp hg).1 hi).1]
      exact cap _ _ (mem_erase.mp hg).1
    push Not at p
    exact le_trans (sum_le_sum (fun i _ => p i)) (by simp)
  have a := sum_le_sum u
  rw [sum_const,smul_eq_mul,card_erase_of_mem zero,size] at a
  rw [← sum_erase_add _ _ zero,show total F 0=m*n by simp [total,D,count_sum,F.size]] at t
  apply le_of_mul_le_mul_right _ (show 0<k-1 by omega)
  have e : (k+1)*(k-1)=k^2-1 := by
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,← sq]; omega
  rw [mul_assoc c,e,mul_comm c,Nat.mul_sub,mul_one,mul_assoc]
  omega

namespace Gold
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E] [CharP E 2]
    [DecidableEq E]
local notation "q" => Fintype.card K
local notation "N" => Fintype.card E

theorem no_quotient (F : ExactFamily (G:=E × E) (Fintype.card E) (Fintype.card K-1))
    (slopes : ∀ i, ∃ s : K, s ≠ 0 ∧ F.factors i = graph (power s))
    (hq : 4 ≤ q) (large : 5 ≤ N)
    {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (sz : N=s*k)
    (H : Finset (E × E)) (zero : 0 ∈ H) (size : H.card=k^2) :
    ¬ uniformFibres F H k := by
  intro fib
  have t := quotient_cap F hk H zero size fib (c:=q) (by
    intro i g hg
    obtain ⟨r,hr,e⟩ := slopes i
    rw [D,e]
    exact graph_bound _ _ (fun _ ha x => (frequency hr ha x).le) _ hg)
  have a : 2*k ≤ N := sz.symm ▸ Nat.mul_le_mul_right k hs
  have b : (q-1)*N+N=q*N := by
    simpa [add_mul] using congrArg (fun x => x*N) (Nat.sub_add_cancel (show 1≤q by omega))
  nlinarith [Nat.mul_le_mul_left q a,mul_nonneg (show (0:ℤ)≤q-4 by omega) (show (0:ℤ)≤N-2 by omega)]
end Gold
end EPDF
