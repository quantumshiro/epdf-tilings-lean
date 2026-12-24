import EPDF.Stability
import Mathlib.Data.ZMod.Basic

namespace EPDF
open Finset

/-- A graph and the vertical subgroup are exact factors. -/
theorem graph_factor {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → G) (hf : ∀ x, f (-x) = -f x) (hz : f 0 = 0)
    (n : ℕ) (hn : 2 ≤ n) (h : Fintype.card G = n) :
    ∃ F : ExactFamily (G := G × G) n 2, F.factors 0 = univ.image (fun x => (x,f x)) := by
  let A := univ.image (fun x => (x,f x))
  let B := univ.image (fun y : G => ((0:G),y))
  have a (p : G × G) : p ∈ A ↔ f p.1 = p.2 := by cases p; simp [A]
  have b (p : G × G) : p ∈ B ↔ p.1 = 0 := by cases p; simp [B,eq_comm]
  have sa : A.card=n := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,h]
  have sb : B.card=n := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,h]
  have dis : supportDisjoint (A : Set (G × G)) B := by
    rintro g ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,he⟩
    have eq : y.1=x.1 := by
      have hh := congrArg Prod.fst he
      apply sub_eq_zero.mp
      simpa [(b u).mp hu,(b v).mp hv] using hh.symm
    apply sub_eq_zero.mpr
    exact Prod.ext eq (by rw [← (a x).mp hx,← (a y).mp hy,eq])
  have card : Fintype.card (G × G) = n*n := by simp [h]
  refine ⟨{ factors := fun i => if i=0 then A else B
            size := fun i => by split <;> assumption
            zero_mem := fun i => by split <;> simp [a,b,hz]
            symm := ?_
            pair_exact := ?_
            group_size := card
            nontrivial_n := hn
            nontrivial_m := by decide },by simp [A]⟩
  · intro i p hp
    split_ifs at * <;> simp [a,b,hf] at * <;> assumption
  · intro i j hij
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact (exact_iff_disjoint A B (by rw [sa,sb,card])).mpr dis
    · exact (exact_iff_disjoint B A (by rw [sa,sb,card])).mpr fun g hb ha => dis g ha hb
    · exact (hij (Fin.ext (by omega))).elim

private theorem ratio (n t l : ℝ) (hn : 55 ≤ n) (ht : 1 ≤ t) (h2 : t ≤ 2)
    (lo : 3*t*n ≤ l+6*t^2) (up : l+2*t^2 ≤ 3*t*n) :
    0 < l/n^2 ∧ l/n^2 ≤ 6/n ∧
    2/3 < (2*t/n)/(l/n^2) ∧ (2*t/n)/(l/n^2) ≤ 2/3+4/n := by
  have np : 0 < n := by linarith
  have a : t^2 ≤ 2*t := by nlinarith
  have lp : 0 < l := by nlinarith
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp; nlinarith
  · field_simp; nlinarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right lo np.le,
      mul_le_mul_of_nonneg_right a np.le]

/-- Quantitative sharpness for every n ≥ 55, including composite and even n.
The two bounds on the ratio imply convergence to 2/3. -/
theorem sharpness (n : ℕ) [NeZero n] (hn : 55 ≤ n) :
    ∃ F : ExactFamily (G := ZMod n × ZMod n) n 2,
      let T := F.factors 0
      let δ := (loss T : ℝ)/n^2
      let d := 2*((T \ high T).card:ℝ)/n
      9*loss T < n^2 ∧ 0 < δ ∧ δ ≤ 6/n ∧ 2/3 < d/δ ∧ d/δ ≤ 2/3+4/n := by
  let f : ZMod n → ZMod n := fun x => if x=1 ∨ x= -1 then x else 0
  have odd (x : ZMod n) : f (-x) = -f x := by
    simp [f,neg_eq_iff_eq_neg,or_comm]
    split <;> simp
  have : Fact (1 < n) := ⟨by omega⟩
  have hz : f 0 = 0 := by simp [f]
  obtain ⟨F,e⟩ := graph_factor f odd hz n (by omega) (ZMod.card _)
  let T := F.factors 0
  let H := univ.image (fun x : ZMod n => (x,(0:ZMod n)))
  have st : T.card=n := F.size _
  have sh : H.card=n := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,ZMod.card]
  have hh (p : ZMod n × ZMod n) : p ∈ H ↔ p.2=0 := by cases p; simp [H,eq_comm]
  have hc : diffClosed (H : Set (ZMod n × ZMod n)) := by
    intro x hx y hy
    exact (hh _).mpr (by simp [(hh x).mp hx,(hh y).mp hy])
  have ss : T \ H ⊆ {(1,1),(-1,-1)} := by
    intro p hp
    obtain ⟨ht,h⟩ := mem_sdiff.mp hp
    change p ∈ F.factors 0 at ht
    rw [e] at ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    simp [hh,f] at h ⊢
    split_ifs at * <;> grind
  have tl : 1 ≤ (T \ H).card := by
    apply card_pos.mpr
    refine ⟨(1,1),mem_sdiff.mpr ⟨?_,by simp [hh]⟩⟩
    unfold T
    rw [e]
    exact mem_image.mpr ⟨1,mem_univ _,by simp [f]⟩
  have tu : (T \ H).card ≤ 2 :=
    (card_le_card ss).trans ((card_insert_le _ _).trans (by simp))
  have b := sharp T H hc (sh.trans st.symm) _ rfl
  rw [st] at b
  have small : 9*loss T < n^2 := by nlinarith
  have eq : high T = H := by
    apply eq_of_subset_of_card_le _ (by rw [sh]; exact (repair_size F 0 small).ge)
    intro g hg
    by_contra he
    have p := compare_count T H g
    have z : diffCount H H g = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro d
      obtain ⟨x,hx,y,hy,rfl⟩ := count_pos.mp d
      exact he (hc _ hy _ hx)
    simp [high] at hg
    omega
  refine ⟨F,small,?_⟩
  change 0 < (loss T:ℝ)/n^2 ∧ _
  have he := ratio n (↑(T \ H).card) (loss T)
    (by exact_mod_cast hn) (by exact_mod_cast tl) (by exact_mod_cast tu)
    (by exact_mod_cast b.1) (by exact_mod_cast b.2)
  rw [← eq] at he
  exact he

open Filter Topology

theorem sharpness_limit :
    ∃ F : (k : ℕ) → ExactFamily (G := ZMod (k+55) × ZMod (k+55)) (k+55) 2,
      let T := fun k => (F k).factors 0
      let δ := fun k => (loss (T k):ℝ)/((k+55:ℕ):ℝ)^2
      let d := fun k => 2*((T k \ high (T k)).card:ℝ)/((k+55:ℕ):ℝ)
      (∀ k, 9*loss (T k) < (k+55)^2 ∧ 0 < δ k) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun k => d k / δ k) atTop (𝓝 (2/3)) := by
  choose F h using fun k : ℕ => sharpness (k+55) (by omega)
  have lim : Tendsto (fun k : ℕ => ((k+55:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => Nat.le_add_right k 55) tendsto_id
  have hi := tendsto_const_nhds (x := (2/3:ℝ)) |>.add (lim.const_div_atTop 4)
  rw [add_zero] at hi
  exact ⟨F,fun k => ⟨(h k).1,(h k).2.1⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim.const_div_atTop 6)
      (fun k => (h k).2.1.le) (fun k => (h k).2.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun k => (h k).2.2.2.1.le) (fun k => (h k).2.2.2.2)⟩
end EPDF
