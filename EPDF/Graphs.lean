import EPDF.Structure

namespace EPDF
open Finset
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

def graph (f : V → V) := univ.image fun x => (x,f x)
omit [AddCommGroup V] in
@[simp] theorem mem_graph {f : V → V} {p : V × V} : p ∈ graph f ↔ f p.1 = p.2 := by
  cases p; simp [graph]

omit [AddCommGroup V] in
@[simp] theorem graph_card (f : V → V) : (graph f).card = Fintype.card V := by
  rw [graph,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

theorem graph_exact (f g : V → V) :
    exactDifference (graph f : Set (V × V)) (graph g) ↔
      ∀ a, Function.Bijective (fun x => g (a+x) - f x) := by
  rw [exact_iff_disjoint _ _ (by simp),← crossUnique_iff_supportDisjoint]
  constructor
  · intro h a
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro x y he
    have e := h (x,f x) (y,f y) (a+x,g (a+x)) (a+y,g (a+y))
      (by simp) (by simp) (by simp) (by simp) (Prod.ext (by simp) he)
    exact congrArg Prod.fst e.1
  rintro h ⟨x,b⟩ ⟨y,c⟩ ⟨z,d⟩ ⟨w,e⟩ hx hy hz hw he
  simp only [mem_coe,mem_graph,Prod.mk_sub_mk,Prod.mk.injEq] at *
  subst b c d e
  have eq := (h (z-x)).1 (a₁ := x) (a₂ := y) (by
    change g (z-x+x)-f x = g (z-x+y)-f y
    rw [sub_add_cancel,he.1,sub_add_cancel,he.2])
  subst y
  have : z=w := sub_left_inj.mp he.1
  simp [this]

theorem graph_counts (f : V → V) (a b : V) :
    diffCount (graph f) (graph f) (a,b) =
      (univ.filter fun x => f (a+x)-f x=b).card := by
  rw [count_sum,graph,sum_image (fun _ _ _ _ h => congrArg Prod.fst h),card_filter]
  refine sum_congr rfl fun x _ => ?_
  change (if (a,b)+(x,f x) ∈ graph f then 1 else 0 : ℕ) = _
  simp [sub_eq_iff_eq_add]

/-- The PcN criterion, including its converse. -/
theorem pcn_exact (f : V → V) :
    exactDifference (graph f : Set (V × V)) (graph fun x => -f x) ↔
      ∀ a, Function.Bijective (fun x => f (x+a) + f x) := by
  rw [graph_exact]
  apply forall_congr'
  intro a
  rw [Fintype.bijective_iff_injective_and_card,Fintype.bijective_iff_injective_and_card]
  simp only [Function.Injective,sub_eq_add_neg,← neg_add,neg_inj,add_comm a]

theorem graph_family {m : ℕ} (f : Fin m → V → V)
    (zero : ∀ i, f i 0 = 0) (odd : ∀ i x, f i (-x) = -f i x)
    (pairs : ∀ i j, i ≠ j → ∀ a, Function.Bijective (fun x => f j (a+x) - f i x))
    (hn : 2 ≤ Fintype.card V) (hm : 2 ≤ m) :
    ∃ F : ExactFamily (G := V × V) (Fintype.card V) m, ∀ i, F.factors i = graph (f i) := by
  refine ⟨{ factors := fun i => graph (f i)
            size := fun i => graph_card _
            zero_mem := fun i => mem_graph.mpr (zero i)
            symm := ?_
            pair_exact := fun i j h => (graph_exact _ _).mpr (pairs i j h)
            group_size := Fintype.card_prod _ _
            nontrivial_n := hn
            nontrivial_m := hm }, fun i => rfl⟩
  intro i p hp
  simp [odd] at hp ⊢
  exact hp

section Rank
variable {K : Type*} [Field K] [Module K V]

def polar (f : V → V) (a x : V) := f (a+x) - f a - f x

/-- Appendix A.1. The derivative test needs no bilinearity assumption. -/
theorem rank_criterion (f : V → V) :
    (∀ s t : K, s ≠ t → exactDifference (graph (fun x => f x + s • x) : Set (V × V))
      (graph (fun x => f x + t • x))) ↔
    (∀ a : V, ∀ u : K, u ≠ 0 → Function.Bijective (fun x => polar f a x + u • x)) := by
  have e (s t : K) (a : V) :
      Function.Bijective (fun x => f (a+x)+t • (a+x)-(f x+s • x)) ↔
      Function.Bijective (fun x => polar f a x + (t-s) • x) := by
    have he : (fun x => f (a+x)+t • (a+x)-(f x+s • x)) =
        (Equiv.addLeft (f a + t • a)) ∘ (fun x => polar f a x + (t-s) • x) := by
      funext x
      simp only [Function.comp_apply,Equiv.coe_addLeft,polar,smul_add,sub_smul]
      abel
    rw [he,Fintype.bijective_iff_injective_and_card,Fintype.bijective_iff_injective_and_card]
    simp [Function.Injective]
  simp_rw [graph_exact,e]
  exact ⟨fun h a u hu => by simpa using h 0 u hu.symm a,
    fun h s t hst a => h a _ (sub_ne_zero.mpr hst.symm)⟩
end Rank
end EPDF
