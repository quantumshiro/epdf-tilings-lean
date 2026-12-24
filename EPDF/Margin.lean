import EPDF.Bounds
namespace EPDF.Critical
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)
variable {a b t : ℝ}

noncomputable def bad (a b t : ℝ) (i : Fin m) :=
  (used F i).filter fun g => t ≤ |R F a b g|

theorem bad_cost (ht : 0 < t) :
    (∑ i, ((bad F a b t i).card:ℝ))*t^2 ≤ cost F a b := by
  have d : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (bad F a b t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨nz,p⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    exact nz (exact_implies_supportDisjoint (F.pair_exact _ _ hij) _
      (count_pos.mp p) (count_pos.mp (mem_filter.mp (mem_filter.mp hy).1).2.2))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=univ.biUnion (bad F a b t))
    (fun x => sq_nonneg (R F a b x)))
  rw [sum_biUnion d]
  apply sum_le_sum
  intro i _
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => (pow_le_pow_left₀ ht.le (mem_filter.mp hx).2 2).trans_eq (sq_abs _)

theorem clean (i : Fin m) (_ht : 0<t) (gap : 3*t ≤ 2*a-n-b) :
    ∀ x ∈ F.factors i \ bad F a b t i, ∀ y ∈ F.factors i \ bad F a b t i,
      x-y ∈ F.factors i ∪ bad F a b t i := by
  have low (x) (hx : x ∈ F.factors i \ bad F a b t i) (ne : x ≠ 0) :
      a-t < (D F i x:ℝ) := by
    obtain ⟨h,e⟩ := mem_sdiff.mp hx
    have p : 0<D F i x := count_pos.mpr ⟨0,F.zero_mem i,x,h,sub_zero _⟩
    obtain ⟨d,s⟩ := isolated F ne p
    have h' : |R F a b x| < t := lt_of_not_ge (fun r =>
      e (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,p⟩,r⟩))
    rw [R,if_neg ne,if_pos (s.mpr h),d,abs_lt] at h'
    linarith
  intro x hx y hy
  by_cases ex : x=0
  · exact mem_union_left _ (by simpa [ex] using F.symm i _ (mem_sdiff.mp hy).1)
  by_cases ey : y=0
  · exact mem_union_left _ (by simpa [ey] using (mem_sdiff.mp hx).1)
  rw [mem_union]
  by_cases hz : x-y ∈ F.factors i
  · exact .inl hz
  have ne : x-y ≠ 0 := fun e => hz (e.symm ▸ F.zero_mem i)
  have p : 0<D F i (x-y) := count_pos.mpr ⟨_,(mem_sdiff.mp hy).1,_,(mem_sdiff.mp hx).1,rfl⟩
  obtain ⟨d,s⟩ := isolated F ne p
  refine .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,p⟩,?_⟩)
  rw [R,if_neg ne,d,if_neg (mt s.mp hz)]
  have u : (D F i x:ℝ)+D F i y ≤ n+(D F i (x-y):ℝ) := by
    have r := triangle (F.factors i) x y
    rw [F.size] at r
    exact_mod_cast r
  apply le_trans _ (le_abs_self _)
  linarith [low x hx ex,low y hy ey]

theorem gap_bound (pos : 0 < 2*a-n-b) :
    ((univ.filter fun i => ¬diffClosed (F.factors i : Set G)).card:ℝ) * (2*a-n-b)^2 ≤
      9 * cost F a b := by
  let t := (2*a-n-b)/3
  have ht : 0<t := by unfold t;linarith
  have h (i : Fin m) : (if ¬diffClosed (F.factors i : Set G) then (1:ℝ) else 0)
      ≤ (bad F a b t i).card := by
    by_cases no : diffClosed (F.factors i : Set G)
    · simp [no]
    rw [if_pos no]
    · have ne : (bad F a b t i).Nonempty := by
        by_contra e
        have r := clean F (a:=a) (b:=b) i ht (by unfold t;linarith)
        apply no
        simpa [not_nonempty_iff_eq_empty.mp e,diffClosed] using r
      exact_mod_cast card_pos.mpr ne
  have u := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_boole] at u
  have w := (mul_le_mul_of_nonneg_right u (sq_nonneg t)).trans (bad_cost F ht)
  unfold t at w
  linear_combination 9*w

omit [Fintype G] in
theorem small_difference (P H : Finset G) (rep : ∀ g, g ∈ H ↔ g ∈ diffSupport P)
    (small : 2*H.card < 3*P.card) : diffClosed (H : Set G) := by
  have dense' (g) (hg : g ∈ H) : P.card < 2*diffCount P P g := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (rep g).mp hg
    let f (a : G) := P.image (·-a)
    have sub (a) (ha : a ∈ P) : f a ⊆ H := by
      intro z hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      exact (rep _).mpr ⟨a,ha,b,hb,rfl⟩
    have size (a) : (f a).card = P.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have c := card_union_add_card_inter (f x) (f y)
    rw [size,size] at c
    have w := card_le_card (union_subset (sub _ hx) (sub _ hy))
    have k : (f x ∩ f y).card ≤ diffCount P P (y-x) := by
      rw [count_sum,← card_filter]
      apply card_le_card_of_injOn (·+x) _ (fun _ _ _ _ e => add_right_cancel e)
      intro z hz
      obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hz).1
      obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_filter.mpr ⟨by simpa [← ea],by rw [show y-x+(z+x)=b by rw [← eb];abel];exact hb⟩
    omega
  intro x hx y hy
  exact (rep _).mpr (count_pos.mp (by
    have := triangle P x y
    have := dense' _ hx
    have := dense' _ hy
    omega : 0 < diffCount P P (x-y)))

theorem reconstruct (i : Fin m) (ht : 0<t) (gap : 3*t ≤ 2*a-n-b)
    (small : 5*(bad F a b t i).card < n) :
    ∃ H : Finset G, H.card=n ∧ diffClosed (H : Set G) ∧ (H : Set G) ⊆ diffSupport (F.factors i) ∧
      n ≤ ((F.factors i) ∩ H).card + (bad F a b t i).card := by
  let B := bad F a b t i
  let T := F.factors i
  let P := T \ B
  let H := univ.filter fun g => 0 < diffCount P P g
  have rep (g) : g ∈ H ↔ g ∈ diffSupport P := by simp [H,count_pos,diffSupport]
  have z : (0:G) ∈ P := by simp [P,B,T,bad,used,F.zero_mem]
  have l : P ⊆ T := sdiff_subset
  have u : P ⊆ H := fun x hx => (rep _).mpr ⟨0,z,x,hx,sub_zero _⟩
  have v : H ⊆ T ∪ B := by
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := (rep _).mp hg
    exact clean F i ht gap y hy x hx
  have p : n ≤ P.card + B.card := by
    have c := card_sdiff_add_card_inter T B
    have k := card_le_card (inter_subset_right (s₁:=T) (s₂:=B))
    rw [show T.card=n from F.size i] at c
    unfold P;omega
  have h := (card_le_card v).trans (card_union_le _ _)
  rw [show T.card=n from F.size i] at h
  change 5*B.card<n at small
  have cl := small_difference P H rep (by omega)
  have sub : (H : Set G) ⊆ diffSupport T := by
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := (rep _).mp hg
    exact ⟨x,l hx,y,l hy,rfl⟩
  have j := card_le_card (subset_inter l u)
  refine ⟨H,?_,cl,sub,p.trans (Nat.add_le_add_right j _)⟩
  have hm := F.nontrivial_m
  obtain ⟨r,ne⟩ : ∃ r : Fin m, i ≠ r := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro a; have := congrArg Fin.val a; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  have maj : (T \ H).card < H.card := by
    have e := card_sdiff_add_card_inter T H
    rw [show T.card=n from F.size i] at e
    have := card_le_card u
    omega
  have e := size_exact _ _ (replace_factor T _ H (F.pair_exact i r ne) cl sub maj)
  rw [F.size,F.group_size] at e
  exact Nat.eq_of_mul_eq_mul_right (by omega) e
end EPDF.Critical
