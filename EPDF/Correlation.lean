import EPDF.Distribution

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def loss (T : Finset G) := ∑ x ∈ T, (T.card - diffCount T T x)

theorem count_le (A B : Finset G) (g : G) : diffCount A B g ≤ A.card := by
  rw [count_sum,← card_filter]
  exact card_filter_le _ _

omit [AddCommGroup G] [DecidableEq G] in
private theorem card_filter_neg_eq_card_sub_card_filter (s : Finset G) (p : G → Prop) [DecidablePred p] :
    (s.filter fun x => ¬p x).card = s.card - (s.filter p).card := by
  have := card_filter_add_card_filter_not (s := s) p
  omega

theorem loss_eq (T : Finset G) :
    loss T = ((T ×ˢ T).filter (fun p => p.2-p.1 ∉ T)).card := by
  have h (x : G) : T.card - diffCount T T x =
      ∑ y ∈ T, if x+y ∉ T then 1 else 0 := by
    rw [count_sum,← card_filter,← card_filter,card_filter_neg_eq_card_sub_card_filter]
  simp only [loss,h,card_filter,sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have aux : (∑ y ∈ T, if y+x ∈ T then 1 else 0 : ℕ) =
      ∑ y ∈ T, if y-x ∈ T then 1 else 0 := by
    rw [← card_filter,← card_filter]
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ (by simp) (by simp)
    · intro y hy
      simp at hy
      simp [hy]
    · intro y hy
      simp at hy
      simp [hy]
  simp only [← card_filter,card_filter_neg_eq_card_sub_card_filter] at aux ⊢
  rw [aux]

theorem triangle (T : Finset G) (x y : G) :
    diffCount T T x + diffCount T T y ≤ T.card + diffCount T T (x-y) := by
  let S := T.filter fun z => y+z ∈ T
  have h : ∑ z ∈ S, hit T (x+z) ≤ diffCount T T (x-y) := by
    rw [count_sum]
    have sub : S.image (y+·) ⊆ T := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hz).2
    have e := sum_le_sum_of_subset (f := fun z => hit T (x-y+z)) sub
    rw [sum_image (fun _ _ _ _ he => add_left_cancel he)] at e
    simpa [hit,← add_assoc] using e
  apply le_trans _ (Nat.add_le_add_left h T.card)
  rw [count_sum,count_sum,show T.card = ∑ _z ∈ T, 1 by simp, show S = _ from rfl,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  unfold hit
  split_ifs <;> omega

theorem endpoint_bound (T : Finset G) (g : G) (f : G → ℕ) (c : ℕ)
    (h : ∀ x ∈ T, g+x ∈ T → c ≤ f x + f (g+x)) :
    diffCount T T g * c ≤ 2 * ∑ x ∈ T, f x := by
  let S := T.filter fun x => g+x ∈ T
  have h1 : S ⊆ T := filter_subset _ _
  have h2 : S.image (g+·) ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have eq : diffCount T T g = S.card := by rw [count_sum,← card_filter]
  rw [eq, two_mul]
  have b := sum_le_sum_of_subset (f := f) h2
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he)] at b
  apply le_trans _ (Nat.add_le_add (sum_le_sum_of_subset h1) b)
  rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => h x (h1 hx) (mem_filter.mp hx).2

/-- Each endpoint contributes at most the whole leakage. -/
theorem correlation_loss (T : Finset G) (g : G) :
    diffCount T T g * (T.card - diffCount T T g) ≤ 2 * loss T := by
  apply endpoint_bound
  intro x _ _
  have h := triangle T (g+x) x
  rw [add_sub_cancel_right] at h
  omega

/-- A gap at 1/3 and 2/3 follows already from loss < |T|²/9. -/
theorem gap (T : Finset G) (small : 9*loss T < T.card^2) (g : G) :
    3*diffCount T T g < T.card ∨ 2*T.card < 3*diffCount T T g := by
  by_contra! h
  have b := correlation_loss T g
  have e := Nat.sub_add_cancel (count_le T T g)
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (T.card:ℤ) ≤ 3*diffCount T T g by omega))
    (sub_nonneg.mpr (show (3:ℤ)*diffCount T T g ≤ 2*T.card by omega))]

def high (T : Finset G) [Fintype G] := univ.filter fun g => T.card ≤ 2*diffCount T T g

variable [Fintype G]

theorem high_zero (T : Finset G) : 0 ∈ high T := by simp [high,count_sum]; omega

theorem high_closed (T : Finset G) (small : 9*loss T < T.card^2) :
    diffClosed (high T : Set G) := by
  intro x hx y hy
  simp [high] at hx hy ⊢
  have := triangle T x y
  have := gap T small x
  have := gap T small y
  have := gap T small (x-y)
  omega

theorem few_outside (T : Finset G) (small : 9*loss T < T.card^2) :
    6*(T \ high T).card < T.card := by
  have b : (T \ high T).card * (2*T.card) ≤ 3*loss T := by
    apply le_trans _ (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset (sdiff_subset (s := T) (t := high T))))
    rw [mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    simp [high] at hx
    have := gap T small x
    omega
  by_contra! h
  nlinarith [Nat.mul_le_mul_right T.card h]
end EPDF
