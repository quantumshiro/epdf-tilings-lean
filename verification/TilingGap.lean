import EPDF.Stability
import Mathlib.Data.ZMod.Basic

/-! A tiling complement pairs the two endpoints even for failed translations. -/
namespace EPDF.TilingGap
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem paired_loss (T B : Finset G) (ex : exactDifference (T : Set G) B)
    (z : 0 ∈ B) (g : G) :
    diffCount T T g * (T.card - diffCount T T g) ≤ loss T := by
  choose p hp using fun x : G => (ex (-(g+x))).exists
  let y := fun x : G => (p x).1
  let b := fun x : G => (p x).2
  have hy (x) : y x ∈ T := (hp x).1
  have hb (x) : b x ∈ B := (hp x).2.1
  have eq (x) : y x - b x = g+x := by
    have e : b x - y x = -(g+x) := (hp x).2.2
    rw [← neg_sub,e,neg_neg]
  have inj : Set.InjOn y (T : Set G) := by
    intro x hx u hu he
    have e : b x - u = b u - x := by
      calc
        _ = y x - (y x - b x) - u := by abel
        _ = y u - (y u - b u) - x := by rw [eq,eq,he]; abel
        _ = _ := by abel
    exact (exact_implies_crossUnique ex u x (b x) (b u) hu hx (hb x) (hb u) e).1.symm
  have perm : T.image y = T :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ => hy x)
      (card_image_of_injOn inj).ge
  let f := fun x => T.card - diffCount T T x
  let d := diffCount T T g
  have point (x : G) : (if g+x ∈ T then T.card-d else d) ≤ f x + f (y x) := by
    have h := triangle T (y x) x
    have e : y x - x = g + b x := by
      calc
        _ = y x - b x - x + b x := by abel
        _ = _ := by rw [eq]; abel
    rw [e] at h
    unfold f d
    split
    next hx =>
      have v := (exact_implies_crossUnique ex (y x) (g+x) (b x) 0 (hy x) hx (hb x) z
        (by rw [← neg_sub,eq,zero_sub])).2
      rw [v,add_zero] at h
      omega
    next hx =>
      have neg : b x ≠ 0 := by
        intro v
        have u := eq x
        rw [v,sub_zero] at u
        exact hx (u ▸ hy x)
      have no : diffCount T T (b x) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro a
        exact neg (exact_implies_supportDisjoint ex _ (count_pos.mp a)
          ⟨0,z,b x,hb x,sub_zero _⟩)
      have t := triangle T (g+b x) g
      rw [add_sub_cancel_left,no] at t
      omega
  have p1 : (∑ x ∈ T, f (y x)) = loss T := by
    rw [← sum_image inj,perm]; rfl
  have p2 : (T.filter fun x => g+x ∈ T).card = d := by
    unfold d; rw [count_sum,← card_filter]
  have p3 := card_filter_add_card_filter_not (s := T) (fun x => g+x ∈ T)
  rw [p2] at p3
  have p4 : (T.filter fun x => ¬g+x ∈ T).card = T.card-d := by omega
  have s := sum_le_sum (s := T) (fun x _ => point x)
  rw [sum_add_distrib,p1,show (∑ x ∈ T, f x) = loss T from rfl] at s
  have split (x : G) : (if g+x ∈ T then T.card-d else d) =
      (if g+x ∈ T then T.card-d else 0) + (if ¬g+x ∈ T then d else 0) := by split_ifs <;> omega
  simp only [split,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,p2,p4,Nat.cast_id] at s
  rw [mul_comm (T.card-d)] at s
  change d * (T.card - d) ≤ loss T
  omega

variable [Fintype G] {n m : ℕ} (F : ExactFamily (G := G) n m)

omit [DecidableEq G] in
private lemma other (F : ExactFamily (G := G) n m) (i : Fin m) : ∃ j : Fin m, i ≠ j := by
  have := F.nontrivial_m
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp_all⟩
  · exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he)⟩

theorem gap (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) (g : G) :
    3*diffCount (F.factors i) (F.factors i) g < n ∨
    2*n < 3*diffCount (F.factors i) (F.factors i) g := by
  obtain ⟨j,h⟩ := other F i
  have b := paired_loss _ _ (F.pair_exact i j h) (F.zero_mem j) g
  have e := Nat.sub_add_cancel (count_le (F.factors i) (F.factors i) g)
  rw [F.size] at b e
  generalize diffCount (F.factors i) (F.factors i) g = d at *
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (n:ℤ) ≤ 3*d by omega))
    (sub_nonneg.mpr (show (3:ℤ)*d ≤ 2*n by omega))]

theorem closed (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) :
    diffClosed (high (F.factors i) : Set G) := by
  intro x hx y hy
  simp [high,F.size] at hx hy ⊢
  have t := triangle (F.factors i) x y
  rw [F.size] at t
  have := gap F i sm x
  have := gap F i sm y
  have := gap F i sm (x-y)
  omega

private lemma support_high (i : Fin m) :
    (high (F.factors i) : Set G) ⊆ diffSupport (F.factors i) := by
  intro g hg
  have := F.nontrivial_n
  simp [high,F.size] at hg
  exact count_pos.mp (by omega)

theorem size (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) :
    (high (F.factors i)).card = n ∧ 3*(F.factors i \ high (F.factors i)).card < n := by
  obtain ⟨j,h⟩ := other F i
  let T := F.factors i
  have b : (T \ high T).card * (2*n) ≤ 3*loss T := by
    apply le_trans _ (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset (sdiff_subset (s := T) (t := high T))))
    rw [mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    simp [T,high,F.size] at hx
    have := gap F i sm x
    dsimp [T]
    rw [F.size]
    omega
  have few : 3*(T \ high T).card < n := by
    by_contra! u
    change 9*loss T < 2*n^2 at sm
    nlinarith [Nat.mul_le_mul_right n u]
  have maj : (T \ high T).card < (high T).card := by
    have c := card_sdiff_add_card_inter T (high T)
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := high T))
    have sz : T.card = n := F.size i
    omega
  have e := size_exact _ _ (replace_factor _ _ _ (F.pair_exact i j h)
    (closed F i sm) (support_high F i) maj)
  rw [F.size,F.group_size] at e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by have := F.nontrivial_n; omega) e,few⟩

private theorem normalize_bound (t n l : ℝ) (hn : 0 < n) (ht : 6*t < n)
    (h : 3*t*n ≤ l+6*t^2) :
    2*t/n ≤ (1-Real.sqrt (1-8*(l/n^2)/3))/2 := by
  have he : 1-8*(l/n^2)/3 ≤ (1-4*t/n)^2 := by
    field_simp
    nlinarith
  have hs : Real.sqrt (1-8*(l/n^2)/3) ≤ 1-4*t/n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by field_simp; linarith,he⟩
  rw [mul_div_assoc 4 t n] at hs
  rw [mul_div_assoc 2 t n]
  linarith

/-- A unique nearest subgroup, with its exact order and sharp bounds.
For any K of order n, |T △ K| = 2 |T ∖ K|. -/
theorem repair (i : Fin m) (small : 9*loss (F.factors i) < 2*n^2) :
    let T := F.factors i
    let H := high T
    let t := (T \ H).card
    0 ∈ H ∧ diffClosed (H : Set G) ∧ H.card = n ∧
    (∀ K : Finset G, diffClosed (K : Set G) → K.card = n → (T \ K).card ≤ t → H = K) ∧
    3*t*n ≤ loss T + 6*t^2 ∧ loss T + 2*t^2 ≤ 3*t*n ∧
    2*(t:ℝ)/n ≤ (1-Real.sqrt (1-8*((loss T:ℝ)/n^2)/3))/2 := by
  obtain ⟨sz,few⟩ := size F i small
  have hc := closed F i small
  have h := sharp _ _ hc (sz.trans (F.size i).symm) _ rfl
  rw [F.size] at h
  have six : 6*(F.factors i \ high (F.factors i)).card < n := by
    generalize (F.factors i \ high (F.factors i)).card = t at *
    by_contra! bad
    have a : (6*(t:ℤ)-n)*(n-3*(t:ℤ)) ≥ 0 :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  refine ⟨high_zero _,hc,sz,fun K hk sk hK => ?_,h.1,h.2,normalize_bound _ _ _ ?_ ?_ ?_⟩
  · refine eq_of_subset_of_card_le ?_ (sk.trans sz.symm).le
    intro g hg
    by_contra e
    have c := compare_count (F.factors i) K g
    have zero : diffCount K K g = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro a
      obtain ⟨x,hx,y,hy,rfl⟩ := count_pos.mp a
      exact e (hk _ hy _ hx)
    rw [zero] at c
    simp [high,F.size] at hg
    omega
  · exact_mod_cast (show 0 < n by have := F.nontrivial_n; omega)
  · exact_mod_cast six
  · exact_mod_cast h.1

theorem preserve (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2)
    (B : Finset G) (ex : exactDifference (F.factors i : Set G) B) :
    exactDifference (high (F.factors i) : Set G) B := by
  apply replace_factor _ _ _ ex (closed F i sm) (support_high F i)
  obtain ⟨sz,few⟩ := size F i sm
  omega

theorem pair {i j : Fin m} (hij : i ≠ j)
    (hi : 9*loss (F.factors i) < 2*n^2) (hj : 9*loss (F.factors j) < 2*n^2) :
    exactDifference (high (F.factors i) : Set G) (high (F.factors j)) := by
  apply (exact_iff_disjoint _ _ (by rw [(size F i hi).1,(size F j hj).1,F.group_size])).mpr
  rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,he⟩
  apply exact_implies_supportDisjoint (F.pair_exact i j hij) _ (support_high F i (closed F i hi y hy x hx))
  rw [← he]
  exact support_high F j (closed F j hj b hb a ha)

private def A : Finset (ZMod 9) := {0,1,8}
private def C : Finset (ZMod 9) := {0,3,6}

set_option maxRecDepth 4096 in
theorem endpoint :
    ∃ T B : Finset (ZMod 9), T.card = 3 ∧ B.card = 3 ∧ 0 ∈ T ∧ 0 ∈ B ∧
      symmetric (T : Set (ZMod 9)) ∧ symmetric (B : Set (ZMod 9)) ∧
      exactDifference (T : Set (ZMod 9)) B ∧ 9*loss T = 2*T.card^2 ∧
      high T = T ∧ ¬ diffClosed (high T : Set (ZMod 9)) := by
  have v : high A = A := by decide
  refine ⟨A,C,by decide,by decide,by decide,by decide,?_,?_,?_,by decide,v,?_⟩
  · exact (by decide : ∀ i ∈ A, -i ∈ A)
  · exact (by decide : ∀ i ∈ C, -i ∈ C)
  · apply (exact_iff_disjoint _ _ (by rw [ZMod.card]; decide)).mpr
    rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,he⟩
    exact (by decide : ∀ i ∈ A, ∀ j ∈ A, ∀ u ∈ C, ∀ w ∈ C, w-u=j-i → j-i=0)
      x hx y hy a ha b hb he
  · rw [v]
    intro h
    exact (by decide : (1:ZMod 9)-8 ∉ A) (h 1 (by change (1:ZMod 9) ∈ A; decide)
      8 (by change (8:ZMod 9) ∈ A; decide))

#print axioms paired_loss
#print axioms gap
#print axioms repair
#print axioms preserve
#print axioms pair
#print axioms endpoint
end EPDF.TilingGap
