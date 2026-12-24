import EPDF.Graphs
import EPDF.Moments

namespace EPDF.Critical
open Finset
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
local notation "n" => Fintype.card V

def freq (f : V → V) (a x : V) :=
  diffCount (graph f) (graph f) (a,f (a+x)-f x)

theorem row_energy (f : V → V) :
    energy (graph f) = n^2 + ∑ a ∈ univ.erase (0:V), ∑ x, freq f a x := by
  have h : energy (graph f) = ∑ p ∈ graph f, ∑ r ∈ graph f, diffCount (graph f) (graph f) (r-p) := by
    have t := weighted (graph f) (graph f) (fun g => (diffCount (graph f) (graph f) g:ℤ))
    unfold energy
    simp_rw [sq]
    exact_mod_cast t
  have z : ∑ x, freq f 0 x = n^2 := by
    simp [freq,graph_counts,sq]
  rw [h,← z,add_comm,sum_erase_add _ _ (mem_univ _),sum_comm (s := univ) (t := univ)]
  unfold graph
  simp_rw [sum_image (show Set.InjOn (fun x => (x,f x)) (↑(univ : Finset V) : Set V) from
    fun _ _ _ _ h => congrArg Prod.fst h)]
  refine sum_congr rfl fun x _ => ?_
  symm
  apply sum_bij' (fun a _ => a+x) (fun y _ => y-x) (by simp) (by simp) (by simp) (by simp)
  intro a _
  simp [freq,graph]

theorem block_row (f : V → V) (z : f 0=0) :
    ∑ g ∈ (graph f).erase 0, (diffCount (graph f) (graph f) g:ℝ) =
      ∑ a ∈ univ.erase (0:V), (freq f a 0:ℝ) := by
  have h : (graph f).erase 0 = (univ.erase (0:V)).image fun a => (a,f a) := by
    ext ⟨x,y⟩
    simp [Prod.ext_iff]
    by_cases hx : x=0 <;> simp [hx,z]
    tauto
  rw [h,sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  simp [freq,z]

variable {m : ℕ} (F : ExactFamily (G := V × V) (Fintype.card V) m)

theorem graph_formula (w : ℝ) (hm : (m:ℝ)<n+1)
    (rows : ∀ i, ∃ f : V → V, F.factors i = graph f ∧ f 0 = 0 ∧
      (∑ a ∈ univ.erase (0:V), (freq f a 0:ℝ)) = (n-1:ℝ)*w ∧
      ∀ a, a ≠ 0 → ∑ x, freq f a x = n*freq f a 0) :
    level F (support F) + 2 = w ∧
    level F (AMD.outside F) = m*(n-w)/(n+1-(m:ℝ)) ∧
    leak F = (n-1:ℝ)*(n-w)/n^2 ∧
    critical F = (n-1:ℝ)*(n-w)*((n+1:ℝ)*w-m*n)/(n^2*(n+1-(m:ℝ))) := by
  apply formula F w hm
  · rw [support,sum_biUnion (block_disjoint F)]
    have h (i : Fin m) : ∑ g ∈ blocks F i, (total F g:ℝ) = (n-1:ℝ)*w := by
      obtain ⟨f,e,z,t,_⟩ := rows i
      have r (g) (hg : g ∈ blocks F i) : (total F g:ℝ) = (D F i g:ℝ) := by
        obtain ⟨ne,hg⟩ := mem_erase.mp hg
        rw [(isolated F ne (i := i) (count_pos.mpr ⟨0,F.zero_mem i,g,hg,sub_zero _⟩)).1]
      rw [sum_congr rfl r,blocks,D,e,block_row f z,t]
    simp [h,mul_assoc]
  intro i
  obtain ⟨f,e,_,t,u⟩ := rows i
  rw [e,row_energy,sum_congr rfl (fun a ha => u a (mem_erase.mp ha).1),← mul_sum]
  push_cast
  rw [t,mul_assoc]

theorem shift_freq (f : V → V) (a : V)
    (h : ∀ x y, polar f a (x+y)=polar f a x+polar f a y) (x : V) :
    freq f a x = (univ.filter fun y => polar f a y = 0).card := by
  rw [freq,graph_counts]
  symm
  refine card_bij' (fun y _ => x+y) (fun z _ => z-x) ?_ ?_ (by simp) (by simp)
  · intro y hy
    have e := h x y
    rw [(mem_filter.mp hy).2,add_zero] at e
    simp only [mem_filter,mem_univ,true_and]
    unfold polar at e
    rw [show f (a+(x+y))-f (x+y)= f a + (f (a+(x+y))-f a-f (x+y)) by abel,e]; abel
  intro z hz
  have e := h x (z-x)
  rw [add_sub_cancel] at e
  simp only [mem_filter,mem_univ,true_and] at hz ⊢
  unfold polar at *
  have h : f (a+z)-f a-f z = f (a+x)-f a-f x := by
    rw [show f (a+z)-f a-f z=f (a+z)-f z-f a by abel,hz]; abel
  rw [h] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)
end EPDF.Critical
