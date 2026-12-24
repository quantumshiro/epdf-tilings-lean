import EPDF.Correlation

namespace EPDF
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem shifted (A B : Finset G) (g : G) :
    ∑ x ∈ A, hit B (g+x) = (A.image (g+·) ∩ B).card := by
  rw [← sum_image (f := hit B) (g := (g+·)) (fun _ _ _ _ h => add_left_cancel h)]
  simp [hit,sum_ite_mem]

theorem compare_count (T H : Finset G) (g : G) :
    diffCount T T g ≤ diffCount H H g + 2*(T \ H).card := by
  have h : ∑ x ∈ T \ H, hit T (g+x) ≤ (T \ H).card := by
    rw [shifted]
    exact le_trans (card_le_card inter_subset_left) card_image_le
  have k : ∑ x ∈ T ∩ H, hit (T \ H) (g+x) ≤ (T \ H).card := by
    rw [shifted]; exact card_le_card inter_subset_right
  have j : ∑ x ∈ T ∩ H, hit H (g+x) ≤ diffCount H H g := by
    rw [count_sum]
    exact sum_le_sum_of_subset inter_subset_right
  rw [count_sum]
  change (∑ x ∈ T, hit T (g+x)) ≤ _
  rw [← sum_inter_add_sum_sdiff T H]
  have b : ∑ x ∈ T ∩ H, hit T (g+x) ≤
      (∑ x ∈ T ∩ H, hit H (g+x)) + ∑ x ∈ T ∩ H, hit (T \ H) (g+x) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simp only [hit,mem_sdiff]
    split_ifs <;> grind
  omega

private theorem group_count (H : Finset G) (hc : diffClosed (H : Set G)) (g : G) :
    diffCount H H g = if g ∈ H then H.card else 0 := by
  split_ifs with h
  · rw [count_sum]
    have hh (x : G) (hx : x ∈ H) : g+x ∈ H := by
      have z : (0:G) ∈ H := by simpa using hc x hx x hx
      simpa using hc g h _ (hc 0 z x hx)
    simpa using (sum_const_nat (s := H) (m := 1) (f := fun x => if g+x ∈ H then 1 else 0)
      (fun x hx => if_pos (hh x hx)))
  · apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨x,hx,y,hy,rfl⟩ := count_pos.mp p
    exact h (hc _ hy _ hx)

theorem nearest [Fintype G] (T K : Finset G) (hc : diffClosed (K : Set G))
    (size : K.card = (high T).card) (small : 9*loss T < T.card^2)
    (h : (T \ K).card ≤ (T \ high T).card) : high T = K := by
  refine eq_of_subset_of_card_le ?_ size.le
  intro g hg
  by_contra e
  have p := compare_count T K g
  rw [group_count K hc g,if_neg e] at p
  simp [high] at hg
  have := few_outside T small
  omega

theorem mass (T H : Finset G) (hc : diffClosed (H : Set G)) :
    (T ∩ H).card^2 ≤ ∑ g ∈ H, diffCount T T g ∧
    ∑ g ∈ H, diffCount T T g ≤ (T ∩ H).card^2 + (T \ H).card^2 := by
  let f := fun x => ∑ g ∈ H, hit T (x+g)
  have eq : ∑ g ∈ H, diffCount T T g = ∑ x ∈ T, f x := by
    simp only [count_sum,f,hit]
    rw [sum_comm]
    simp only [add_comm]
  have a : ∑ x ∈ T ∩ H, f x = (T ∩ H).card^2 := by
    rw [sq]
    apply sum_const_nat
    intro x hx
    have xH := (mem_inter.mp hx).2
    have he : H.image (x+·) = H := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        have h0 : (0:G) ∈ H := by simpa using hc x xH x xH
        simpa using hc x xH _ (hc 0 h0 z hz)
      · rw [card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    rw [show f x = _ from shifted H T x,he,inter_comm]
  have b : ∑ x ∈ T \ H, f x ≤ (T \ H).card^2 := by
    rw [sq,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [show f x = _ from shifted H T x]
    apply card_le_card
    intro y hy
    obtain ⟨hy,ht⟩ := mem_inter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨ht,fun hh => (mem_sdiff.mp hx).2 (by simpa using hc _ hh z hz)⟩
  rw [eq,← sum_inter_add_sum_sdiff T H,a]
  omega

/-- Denominator-free two-sided estimate, t = |T ∖ H|. -/
theorem sharp (T H : Finset G) (hc : diffClosed (H : Set G)) (size : H.card=T.card)
    (t : ℕ) (ht : (T \ H).card = t) :
    3*t*T.card ≤ loss T + 6*t^2 ∧ loss T + 2*t^2 ≤ 3*t*T.card := by
  let f := diffCount T T
  have eq : loss T + ∑ g ∈ T, f g = T.card^2 := by
    rw [loss,← sum_add_distrib,sq]
    exact sum_const_nat fun g _ => Nat.sub_add_cancel (count_le T T g)
  have p := card_sdiff_add_card_inter T H
  have t' : (H \ T).card = t := by
    have q := card_sdiff_add_card_inter H T
    rw [inter_comm] at q
    omega
  obtain ⟨lo,up⟩ := mass T H hc
  have a : ∑ g ∈ T \ H, f g ≤ t*(2*t) := by
    conv_rhs => lhs; rw [← ht]
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro g hg
    have h := compare_count T H g
    rw [group_count H hc g, if_neg (mem_sdiff.mp hg).2,ht,zero_add] at h
    exact h
  have lower : (T ∩ H).card^2 ≤ (∑ g ∈ T ∩ H, f g) + t*(T ∩ H).card := by
    have m := (mass (T ∩ H) H hc).1
    rw [inter_assoc,inter_self,← sum_inter_add_sum_sdiff H T,inter_comm H T] at m
    refine m.trans (Nat.add_le_add (sum_le_sum fun g _ => card_le_card ?_) ?_)
    · intro p hp
      simp only [mem_filter,mem_product,mem_inter] at hp ⊢
      exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.2⟩
    · rw [← t',← smul_eq_mul,← sum_const]
      exact sum_le_sum fun g _ => count_le _ _ g
  have c : t*T.card ≤ (∑ g ∈ H \ T, f g) + t*(2*t) := by
    have e : (∑ _g ∈ H \ T, T.card) ≤ ∑ g ∈ H \ T, (f g + 2*t) := by
      apply sum_le_sum
      intro g hg
      have h := compare_count H T g
      rw [group_count H hc g,if_pos (mem_sdiff.mp hg).1,t',size] at h
      exact h
    simpa [sum_add_distrib,t'] using e
  rw [ht] at p up
  rw [← sum_inter_add_sum_sdiff H T,inter_comm] at up
  rw [← sum_inter_add_sum_sdiff T H] at eq
  unfold f at *
  have nonneg : 0 ≤ ∑ g ∈ T \ H, diffCount T T g := Nat.zero_le _
  constructor <;> nlinarith [congrArg (fun x : ℕ => x^2) p,congrArg (fun x : ℕ => t*x) p]
end EPDF
