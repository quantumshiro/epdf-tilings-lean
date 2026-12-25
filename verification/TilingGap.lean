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

/-- Only the complement is translated. The defect of T is unchanged. -/
theorem tile_loss (T B : Finset G) (ex : exactDifference (T : Set G) B) (g : G) :
    diffCount T T g * (T.card - diffCount T T g) ≤ loss T := by
  obtain ⟨p,hp,_⟩ := ex 0
  let C := B.image (fun x => x - p.2)
  have z : 0 ∈ C := mem_image.mpr ⟨p.2,hp.2.1,sub_self _⟩
  have sz : C.card = B.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  apply paired_loss T C _ z
  apply (exact_iff_disjoint T C (by rw [sz]; exact size_exact T B ex)).mpr
  rintro u hu ⟨x,hx,y,hy,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact exact_implies_supportDisjoint ex _ hu ⟨a,ha,b,hb,by abel⟩

theorem tile_gap (T B : Finset G) (ex : exactDifference (T : Set G) B) (sz : T.card = n) (sm : 9*loss T < 2*n^2) (g : G) :
    3*diffCount T T g < n ∨
    2*n < 3*diffCount T T g := by
  have b := tile_loss T B ex g
  have e := Nat.sub_add_cancel (count_le T T g)
  rw [sz] at b e
  generalize diffCount T T g = d at *
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (n:ℤ) ≤ 3*d by omega))
    (sub_nonneg.mpr (show (3:ℤ)*d ≤ 2*n by omega))]

theorem tile_closed (T B : Finset G) (ex : exactDifference (T : Set G) B) (sz : T.card = n) (sm : 9*loss T < 2*n^2) :
    diffClosed (high T : Set G) := by
  intro x hx y hy
  simp [high,sz] at hx hy ⊢
  have t := triangle T x y
  rw [sz] at t
  have := tile_gap T B ex sz sm x
  have := tile_gap T B ex sz sm y
  have := tile_gap T B ex sz sm (x-y)
  omega

private lemma tile_support (T : Finset G) (sz : T.card = n) (hn : 0 < n) :
    (high T : Set G) ⊆ diffSupport T := by
  intro g hg
  simp [high,sz] at hg
  exact count_pos.mp (by omega)

theorem tile_size (T B : Finset G) (ex : exactDifference (T : Set G) B) (sz : T.card = n) (sm : 9*loss T < 2*n^2) :
    (high T).card = n ∧ 3*(T \ high T).card < n := by
  have b : (T \ high T).card * (2*n) ≤ 3*loss T := by
    apply le_trans _ (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset (sdiff_subset (s := T) (t := high T))))
    rw [mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    simp [high,sz] at hx
    have := tile_gap T B ex sz sm x
    omega
  have few : 3*(T \ high T).card < n := by
    by_contra! u
    change 9*loss T < 2*n^2 at sm
    nlinarith [Nat.mul_le_mul_right n u]
  have maj : (T \ high T).card < (high T).card := by
    have c := card_sdiff_add_card_inter T (high T)
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := high T))
    omega
  have e := size_exact _ _ (replace_factor _ _ _ ex
    (tile_closed T B ex sz sm) (tile_support T sz (by omega)) maj)
  rw [← size_exact T B ex, sz] at e
  obtain ⟨p,hp,_⟩ := ex 0
  exact ⟨Nat.eq_of_mul_eq_mul_right (card_pos.mpr ⟨p.2,hp.2.1⟩) e,few⟩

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
theorem tile_repair (T B : Finset G) (ex : exactDifference (T : Set G) B) (st : T.card = n) (small : 9*loss T < 2*n^2) :
    let H := high T
    let t := (T \ H).card
    0 ∈ H ∧ diffClosed (H : Set G) ∧ H.card = n ∧
    (∀ K : Finset G, diffClosed (K : Set G) → K.card = n → (T \ K).card ≤ t → H = K) ∧
    3*t*n ≤ loss T + 6*t^2 ∧ loss T + 2*t^2 ≤ 3*t*n ∧
    2*(t:ℝ)/n ≤ (1-Real.sqrt (1-8*((loss T:ℝ)/n^2)/3))/2 := by
  obtain ⟨sz,few⟩ := tile_size T B ex st small
  have hc := tile_closed T B ex st small
  have h := sharp _ _ hc (sz.trans st.symm) _ rfl
  rw [st] at h
  have six : 6*(T \ high T).card < n := by
    generalize (T \ high T).card = t at *
    by_contra! bad
    have a : (6*(t:ℤ)-n)*(n-3*(t:ℤ)) ≥ 0 :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  refine ⟨high_zero _,hc,sz,fun K hk sk hK => ?_,h.1,h.2,normalize_bound _ _ _ ?_ ?_ ?_⟩
  · refine eq_of_subset_of_card_le ?_ (sk.trans sz.symm).le
    intro g hg
    by_contra e
    have c := compare_count T K g
    have zero : diffCount K K g = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro a
      obtain ⟨x,hx,y,hy,rfl⟩ := count_pos.mp a
      exact e (hk _ hy _ hx)
    rw [zero] at c
    simp [high,st] at hg
    omega
  · exact_mod_cast (show 0 < n by omega)
  · exact_mod_cast six
  · exact_mod_cast h.1

theorem tile_preserve (T B : Finset G) (ex : exactDifference (T : Set G) B)
    (sm : 9*loss T < 2*T.card^2) : exactDifference (high T : Set G) B := by
  obtain ⟨sz,few⟩ := tile_size T B ex rfl sm
  exact replace_factor _ _ _ ex (tile_closed T B ex rfl sm)
    (tile_support T rfl (by omega)) (by omega)

/-- Tiling by sums and by differences agree without symmetry.
For fixed g, surplus or missing representations are detected by injectivity. -/
def Tiles (T B : Finset G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ T ∧ p.2 ∈ B ∧ p.1 + p.2 = g

omit [DecidableEq G] in
theorem tiles_iff (T B : Finset G) : Tiles T B ↔ exactDifference (T : Set G) B := by
  let f : T × B → G := fun p => p.1.val + p.2.val
  constructor
  · intro ex
    have bij : Function.Bijective f := by
      constructor
      · intro p q e
        obtain ⟨_,_,u⟩ := ex (f q)
        have z := (u (p.1.val,p.2.val) ⟨p.1.property,p.2.property,e⟩).trans
          (u (q.1.val,q.2.val) ⟨q.1.property,q.2.property,rfl⟩).symm
        exact Prod.ext (Subtype.ext (congrArg Prod.fst z)) (Subtype.ext (congrArg Prod.snd z))
      · intro g
        obtain ⟨p,⟨a,b,e⟩,_⟩ := ex g
        exact ⟨(⟨_,a⟩,⟨_,b⟩),e⟩
    apply (exact_iff_disjoint T B (by
      simpa using (Fintype.bijective_iff_injective_and_card f).mp bij |>.2)).mpr
    rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,e⟩
    have h : x + b = y + a := by
      calc
        _ = x + (b-a) + a := by abel
        _ = y + a := by rw [e]; abel
    have k := bij.1 (a₁ := (⟨x,hx⟩,⟨b,hb⟩)) (a₂ := (⟨y,hy⟩,⟨a,ha⟩)) h
    exact sub_eq_zero.mpr (congrArg (fun p : T × B => p.1.val) k.symm)
  · intro ex g
    have inj : Function.Injective f := by
      intro p q e
      change p.1.val + p.2.val = q.1.val + q.2.val at e
      have a := exact_implies_crossUnique ex _ _ _ _ p.1.property q.1.property
        q.2.property p.2.property (by
          calc
            _ = q.1.val + q.2.val - p.1.val - q.1.val := by abel
            _ = _ := by rw [← e]; abel)
      exact Prod.ext (Subtype.ext a.1) (Subtype.ext a.2.symm)
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simpa using size_exact T B ex⟩
    obtain ⟨p,e⟩ := bij.2 g
    refine ⟨(p.1.val,p.2.val),⟨p.1.property,p.2.property,e⟩,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy,eq⟩
    have k := inj (a₁ := (⟨x,hx⟩,⟨y,hy⟩)) (a₂ := p) (eq.trans e.symm)
    exact congrArg (fun z : T × B => (z.1.val,z.2.val)) k

/-- The local theorem for a single arbitrary tile, in sum notation. -/
theorem arbitrary_tile (T B : Finset G) (ex : Tiles T B) (sm : 9*loss T < 2*T.card^2) :
    let H := high T
    let t := (T \ H).card
    0 ∈ H ∧ diffClosed (H : Set G) ∧ H.card = T.card ∧
    (∀ K : Finset G, diffClosed (K : Set G) → K.card = T.card → (T \ K).card ≤ t → H = K) ∧
    2*(t:ℝ)/T.card ≤ (1-Real.sqrt (1-8*((loss T:ℝ)/T.card^2)/3))/2 ∧
    ∀ C : Finset G, Tiles T C → Tiles H C := by
  obtain ⟨z,c,s,u,_,_,d⟩ := tile_repair T B ((tiles_iff T B).mp ex) rfl sm
  exact ⟨z,c,s,u,d,fun C e => (tiles_iff _ _).mpr (tile_preserve _ _ ((tiles_iff _ _).mp e) sm)⟩

omit [DecidableEq G] [Fintype G] in
theorem Tiles.swap {A B : Finset G} (h : Tiles A B) : Tiles B A := by
  intro g
  obtain ⟨⟨x,y⟩, ⟨hx,hy,e⟩,u⟩ := h g
  refine ⟨(y,x), ⟨hy,hx, by simpa only [add_comm] using e⟩,?_⟩
  rintro ⟨b,a⟩ ⟨hb,ha,eq⟩
  exact congrArg Prod.swap (u (a,b) ⟨ha,hb,by simpa only [add_comm] using eq⟩)

/-- Replace precisely the selected factors. Sizes may differ, and neither
symmetry nor membership of zero in the factors is assumed. -/
theorem simultaneous {ι : Type*} (T : ι → Finset G) (select : ι → Prop)
    [DecidablePred select] (pairs : ∀ i j, i ≠ j → Tiles (T i) (T j))
    (small : ∀ i, select i → 9*loss (T i) < 2*(T i).card^2) :
    let R := fun i => if select i then high (T i) else T i
    ∀ i j, i ≠ j → Tiles (R i) (R j) := by
  intro R i j ne
  have step (k : ι) (B : Finset G) (h : Tiles (T k) B) : Tiles (R k) B := by
    dsimp [R]
    split
    · rename_i hk
      obtain ⟨_,_,_,_,_,pres⟩ := arbitrary_tile _ _ h (small k hk)
      exact pres B h
    · exact h
  exact (step j _ (step i _ (pairs i j ne)).swap).swap

theorem gap (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) (g : G) :
    3*diffCount (F.factors i) (F.factors i) g < n ∨
    2*n < 3*diffCount (F.factors i) (F.factors i) g := by
  obtain ⟨j,h⟩ := other F i
  exact tile_gap _ _ (F.pair_exact i j h) (F.size i) sm g

theorem closed (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) :
    diffClosed (high (F.factors i) : Set G) := by
  obtain ⟨j,h⟩ := other F i
  exact tile_closed _ _ (F.pair_exact i j h) (F.size i) sm

theorem size (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2) :
    (high (F.factors i)).card = n ∧ 3*(F.factors i \ high (F.factors i)).card < n := by
  obtain ⟨j,h⟩ := other F i
  exact tile_size _ _ (F.pair_exact i j h) (F.size i) sm

theorem repair (i : Fin m) (small : 9*loss (F.factors i) < 2*n^2) :
    let T := F.factors i
    let H := high T
    let t := (T \ H).card
    0 ∈ H ∧ diffClosed (H : Set G) ∧ H.card = n ∧
    (∀ K : Finset G, diffClosed (K : Set G) → K.card = n → (T \ K).card ≤ t → H = K) ∧
    3*t*n ≤ loss T + 6*t^2 ∧ loss T + 2*t^2 ≤ 3*t*n ∧
    2*(t:ℝ)/n ≤ (1-Real.sqrt (1-8*((loss T:ℝ)/n^2)/3))/2 := by
  obtain ⟨j,h⟩ := other F i
  exact tile_repair _ _ (F.pair_exact i j h) (F.size i) small

theorem preserve (i : Fin m) (sm : 9*loss (F.factors i) < 2*n^2)
    (B : Finset G) (ex : exactDifference (F.factors i : Set G) B) :
    exactDifference (high (F.factors i) : Set G) B := by
  exact tile_preserve _ _ ex (by rwa [F.size])

theorem pair {i j : Fin m} (hij : i ≠ j)
    (hi : 9*loss (F.factors i) < 2*n^2) (hj : 9*loss (F.factors j) < 2*n^2) :
    exactDifference (high (F.factors i) : Set G) (high (F.factors j)) := by
  apply (exact_iff_disjoint _ _ (by rw [(size F i hi).1,(size F j hj).1,F.group_size])).mpr
  rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,he⟩
  apply exact_implies_supportDisjoint (F.pair_exact i j hij) _ (tile_support _ (F.size i) (by have := F.nontrivial_n; omega) (closed F i hi y hy x hx))
  rw [← he]
  exact tile_support _ (F.size j) (by have := F.nontrivial_n; omega) (closed F j hj b hb a ha)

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
#print axioms tile_repair
#print axioms tile_preserve
#print axioms arbitrary_tile
#print axioms simultaneous
#print axioms gap
#print axioms repair
#print axioms preserve
#print axioms pair
#print axioms endpoint
end EPDF.TilingGap
