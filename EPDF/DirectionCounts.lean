import EPDF.DirectionOverlap
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

def Small (f : K → K) := ∀ a, 4*width f a ≤ q+3

lemma count_by (f : K → K) (t : K) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun x => p (line f t x).card).card =
      ∑ r ∈ vals f t, if p (fibre f t r).card then (fibre f t r).card else 0 := by
  let S := univ.filter fun x => p (line f t x).card
  have e := sum_card_fiberwise_eq_card_filter S (vals f t) (proj f t)
  rw [filter_true_of_mem (fun x _ => in_vals f t x)] at e
  refine e.symm.trans (sum_congr rfl fun r hr => ?_)
  by_cases h : p (fibre f t r).card
  · rw [if_pos h]
    congr 1
    ext x
    rw [mem_filter,mem_fibre];simp only [S,mem_filter,mem_univ,true_and];unfold line
    exact and_iff_right_of_imp (fun a => by rw [a];exact h)
  rw [if_neg h,card_eq_zero,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨u,e⟩ := mem_filter.mp hx
  have := (mem_filter.mp u).2
  unfold line at this
  rw [e] at this
  contradiction

lemma axis {u x : K} (h : Center f t u) (hx : x ∈ singles f t) (n : x≠0) :
    u≠0 ∧ (∀ y ∈ singles f t, f y=(t-u⁻¹)*y) := by
  have un : u≠0 := fun e => n (by rw [centered h hx,e,zero_mul])
  refine ⟨un,fun y hy => ?_⟩
  have r := centered h hy
  unfold proj at r
  field_simp
  linear_combination r

lemma singleton_bound (b : Boundary f m) (s : Small f) {u : K} (h : Center f t u) :
    4*(singles f t).card ≤ q+3 := by
  by_cases e : ∃ x ∈ singles f t, x ≠ 0
  · obtain ⟨x,hx,n⟩ := e
    have g := (axis h hx n).2
    have sub : singles f t ⊆ line f (t-u⁻¹) 0 := by
      intro y hy
      rw [mem_line];simp [proj,b.zero,g y hy]
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (s _)
  push Not at e
  have v := card_le_card (show singles f t ⊆ {0} from fun x hx => mem_singleton.mpr (e x hx))
  rw [card_singleton] at v
  have := Fintype.card_pos (α:=K)
  omega

lemma count_two (b : Boundary f m) (s : Small f) (ht : t ∈ bad f) (a : TypeAt f t 2)
    {u : K} (h : Center f t u) : Preserves f t u := by
  refine extend_flip b u (univ.filter fun x => (line f t x).card ≤ 2) ?_
    (fun x hx => small_flip h (mem_filter.mp hx).2)
  have bound := singleton_bound b s h
  have w : (∑ r ∈ vals f t, 3*(fibre f t r).card) + 10*m ≤
      3*(univ.filter fun x => (line f t x).card ≤ 2).card + 5*(singles f t).card + 5*q := by
    rw [singles,count_by f t (fun n => n ≤ 2),count_by f t (fun n => n=1),
      ← total f t,← count_vals b ht a,show 10*(vals f t).card = ∑ _ ∈ vals f t, 10 by simp [mul_comm]]
    simp only [mul_sum]
    rw [
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have := fibre_pos hr
    have l : (fibre f t r).card>2 → (fibre f t r).card ≥ 5 := by
      intro v
      have e := residue a hr (by omega)
      by_contra! n
      rcases (show (fibre f t r).card=3 ∨ (fibre f t r).card=4 by omega) with j|j
      · rw [j] at e;norm_num at e
        exact (one_ne_zero : (1:K) ≠ 0) (by linear_combination e)
      rw [j] at e;norm_num at e
      exact b.two (by linear_combination e)
    split_ifs <;> omega
  rw [← mul_sum,total] at w
  have := b.mq
  have := b.hm
  omega


lemma count_other (b : Boundary f m) (s : Small f) (ht : t ∈ bad f)
    {c : K} (a : TypeAt f t c) (n : c ≠ 2) :
    4*(singles f t).card=q+3 ∧ c=3 ∧ ∀ r ∈ vals f t, (fibre f t r).card=1 ∨ (fibre f t r).card=3 := by
  obtain ⟨u,h⟩ := centroid b ht a
  have v := singleton_bound b s (u:=u) h
  let g (r : K) := (fibre f t r).card
  let w (r : K) := if g r=1 then g r else 0
  have l (r : K) (hr : r ∈ vals f t) : 3 ≤ g r+2*w r := by
    have j : g r≠2 := by
      intro e
      have d : (g r:K)=c := residue a hr (show g r≠1 by omega)
      exact n (by rw [← d,e,Nat.cast_ofNat])
    have := fibre_pos hr
    unfold w g
    unfold g at j
    split <;> omega
  have y : ∑ r ∈ vals f t, w r = (singles f t).card := (count_by f t (fun n => n=1)).symm
  have j := sum_le_sum l
  have E : ∑ r ∈ vals f t, g r=q := total _ _
  have m1 := b.mq
  have m2 := b.hm
  have w1 : (∑ _ ∈ vals f t, 3) = m*3 := by simp [count_vals b ht a]
  have w2 : (∑ r ∈ vals f t, (g r+2*w r)) = q+2*(singles f t).card := by
    rw [sum_add_distrib,← mul_sum,y,E]
  have eq := (sum_eq_sum_iff_of_le l).mp (by rw [w1,w2] at j ⊢;omega)
  have sizes' (r : K) (hr : r ∈ vals f t) : g r=1 ∨ g r=3 := by
    have d := eq r hr
    unfold w at d
    split at d <;> omega
  refine ⟨by rw [w1,w2] at j;omega,?_,sizes'⟩
  obtain ⟨r,hr,d⟩ : ∃ r ∈ vals f t, g r=3 := by
    by_contra! no
    have t1 := sum_congr (s₁:=vals f t) (f:=g) (g:=fun _ => 1) rfl
      (fun r hr => (sizes' r hr).resolve_right (no r hr))
    rw [E,sum_const,count_vals b ht a,smul_eq_mul,mul_one] at t1
    omega
  have r1 : (g r:K)=c := residue a hr (show g r≠1 by omega)
  rw [← r1,d,Nat.cast_ofNat]

end
end EPDF.Directions
