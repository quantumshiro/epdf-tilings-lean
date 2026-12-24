import EPDF.Atom
namespace EPDF.Pack
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {T H : Finset G}

theorem period_dvd (z : 0 ∈ H) (cl : diffClosed (H:Set G))
    (per : ∀ x ∈ T, ∀ h ∈ H, x+h ∈ T) : H.card ∣ T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T.Nonempty
    · obtain ⟨x,hx⟩ := e
      have a : move H x ⊆ T := by
        intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        exact per x hx u hu
      have m : x ∈ move H x := mem_image.mpr ⟨_,z,add_zero x⟩
      have c := ih (T \ move H x) ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 m⟩
      have k : H.card ∣ (T \ move H x).card := by
        apply c
        intro y hy h hh
        refine mem_sdiff.mpr ⟨per y (mem_sdiff.mp hy).1 h hh,fun t => (mem_sdiff.mp hy).2 ?_⟩
        obtain ⟨u,hu,eq⟩ := mem_image.mp t
        exact mem_image.mpr ⟨u-h,cl u hu h hh,by rw [← add_sub_assoc,eq,add_sub_cancel_right]⟩
      have d := dvd_add k (show H.card ∣ (move H x).card by rw [move_size])
      rwa [card_sdiff_add_card_eq_card a] at d
    simp [not_nonempty_iff_eq_empty.mp e]

theorem saturated (zt : 0 ∈ T) (z : 0 ∈ H) (cl : diffClosed (H:Set G))
    (proper : ¬T ⊆ H) (small : (addSet H T).card < T.card + H.card) :
    diffSupport (addSet H T : Set G) ⊆ diffSupport T := by
  have sub (x) (hx : x ∈ T) : move H x ⊆ addSet H T := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_add.mpr ⟨a,ha,x,hx,add_comm _ _⟩
  have dis (x y) (ne : y-x ∉ H) : Disjoint (move H x) (move H y) := by
    apply disjoint_left.mpr
    intro _ ha hb
    obtain ⟨a,ha1,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb1,e⟩ := mem_image.mp hb
    exact ne (by rw [show y-x=a-b by rw [show y=x+a-b by rw [← e,add_sub_cancel_right]];abel];exact cl _ ha1 _ hb1)
  have hs : H.card < T.card := by
    obtain ⟨x,hx,nx⟩ := not_subset.mp proper
    have u := card_le_card (union_subset (sub _ zt) (sub _ hx))
    rw [card_union_of_disjoint (dis 0 x (by simpa using nx)),move_size,move_size] at u
    omega
  have inc : T ⊆ addSet H T := fun x hx => mem_add.mpr ⟨0,z,x,hx,zero_add _⟩
  rintro g ⟨a,ha,b,hb,rfl⟩
  obtain ⟨u,hu,x,hx,rfl⟩ := mem_add.mp ha
  obtain ⟨v,hv,y,hy,rfl⟩ := mem_add.mp hb
  let g := v+y-(u+x)
  by_contra no
  have forbid (a) (ha : a ∈ T) : g+a ∉ T := fun h => no ⟨a,ha,g+a,h,add_sub_cancel_right g a⟩
  let S := subgroupOfDiffClosed (H:Set G) z cl
  by_cases k : y-x ∈ H
  · have gh : g ∈ H := by
      rw [show g=v-u+(y-x) by unfold g;abel]
      exact S.add_mem (cl _ hv _ hu) k
    have b : move T g ⊆ addSet H T := by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      exact mem_add.mpr ⟨_,gh,_,hw,rfl⟩
    have e : Disjoint (move T g) T := by
      apply disjoint_left.mpr
      intro _ ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      exact forbid w hw
    have w := card_le_card (union_subset b inc)
    rw [card_union_of_disjoint e,move_size] at w
    omega
  let U := move H x ∩ T
  have bound : (move H x \ T) ∪ move U g ⊆ addSet H T \ T := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_sdiff.mpr ⟨sub x hx (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨sub y hy ?_,forbid w (mem_inter.mp hw).2⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hw).1
    exact mem_image.mpr ⟨_,S.add_mem (cl _ hv _ hu) ht,by unfold g;abel⟩
  have d : Disjoint (move H x \ T) (move U g) := by
    apply disjoint_left.mpr
    intro _ ha hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mp (dis x y k) (mem_sdiff.mp ha).1
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hw).1
    exact mem_image.mpr ⟨_,S.add_mem (cl _ hv _ hu) ht,by unfold g;abel⟩
  have w := card_le_card bound
  rw [card_union_of_disjoint d,move_size U,card_sdiff_of_subset inc] at w
  have e := card_sdiff_add_card_inter (move H x) T
  rw [move_size] at e
  unfold U at w
  have := card_le_card inc
  omega
end EPDF.Pack
