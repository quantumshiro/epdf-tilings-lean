import EPDF.General
import EPDF.Cyclic
namespace EPDF.General
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def V (i : Fin 3) : Finset (ZMod 9) :=
  if i=0 then {0,1,8} else if i=1 then {0,2,7} else {0,4,5}

def row {H : Type*} [AddCommGroup H] [DecidableEq H] (T : Fin 3 → Finset H) (i : Fin 3) (g : H) :=
  ∑ j, if i=j then 0 else diffCount (T i) (T j) g

theorem table : (∀ g, ext V g = 6) ∧ (∀ i g, row V i g ≤ 3) ∧ row V 0 1 = 3 ∧
    diffCount (V 0) (V 1) 1 = 2 ∧ diffCount (V 0) (V 0) 1 = 2 ∧
    diffCount (V 1) (V 1) 1 = 0 ∧ diffCount (V 2) (V 2) 1 = 1 := by decide +kernel

variable (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]

def L (i : Fin 3) := univ.image fun x : G =>
  if i=0 then (x,0) else if i=1 then (0,x) else (x,x)

theorem lines (i : Fin 3) :
    (L G i).card = Fintype.card G ∧ (0:G × G) ∈ L G i ∧ diffClosed (L G i : Set (G × G)) := by
  refine ⟨(card_image_of_injective _ ?_).trans (card_univ),?_,?_⟩
  · intro a b h; split_ifs at h <;> simp_all
  · exact mem_image.mpr ⟨0,mem_univ _,by split_ifs <;> rfl⟩
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x-y,mem_univ _,by split_ifs <;> simp⟩

theorem linear (i j : Fin 3) (h : i ≠ j) :
    exactDifference (L G i : Set (G × G)) (L G j) := by
  apply (exact_iff_disjoint _ _ (by rw [(lines G i).1,(lines G j).1,Fintype.card_prod])).mpr
  rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,e⟩
  have u := (lines G i).2.2 y hy x hx
  have v := (lines G j).2.2 b hb a ha
  rw [e] at v
  obtain ⟨s,_,hs⟩ := mem_image.mp u
  obtain ⟨t,_,ht⟩ := mem_image.mp v
  rw [← hs] at ht ⊢
  fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff] <;> grind

def productFamily : Family (ZMod 9 × G × G) (3*Fintype.card G) 3 where
  T i := V i ×ˢ L G i
  size i := by rw [card_product,(lines G i).1,show (V i).card=3 from (by decide : ∀ j, (V j).card=3) i]
  zero i := mem_product.mpr ⟨(by decide : ∀ j, 0 ∈ V j) i,(lines G i).2.1⟩
  sym i x hx := by
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨(by decide : ∀ j, ∀ z ∈ V j, -z ∈ V j) i _ a,
      by simpa using (lines G i).2.2 0 (lines G i).2.1 _ b⟩
  dis i j h x hx hy := by
    obtain ⟨a,b⟩ := mem_product.mp hx
    obtain ⟨c,d⟩ := mem_product.mp hy
    exact Prod.ext ((by decide : ∀ i j, i ≠ j → ∀ x ∈ V i, x ∈ V j → x = 0) i j h _ a c)
      (exact_inter_only_zero (lines G i).2.1 (lines G j).2.1 (linear G i j h) b d)
  group_size := by simp [ZMod.card];ring
  hm := by decide

theorem times (i j : Fin 3) (g : ZMod 9 × G × G) :
    diffCount ((productFamily G).T i) ((productFamily G).T j) g =
    diffCount (V i) (V j) g.1 * diffCount (L G i) (L G j) g.2 := by
  simp only [productFamily,count_sum,sum_product]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp [mul_ite,ite_and]; split_ifs <;> rfl

theorem rows (i : Fin 3) (g : ZMod 9 × G × G) :
    row (productFamily G).T i g = row V i g.1 := by
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h]
  rw [if_neg h,if_neg h,times,exact_count (linear G i j h),mul_one]

theorem product_epdf : epdf (productFamily G) ∧
    ¬exactDifference ((productFamily G).T 0 : Set (ZMod 9 × G × G)) ((productFamily G).T 1) := by
  constructor
  · apply (completion _).mpr
    intro g
    change ∑ i, row (productFamily G).T i g = 6
    simp_rw [rows]
    exact table.1 g.1
  · intro h
    have := exact_count h (1,0)
    rw [times,exact_count (linear G 0 1 (by decide)),mul_one] at this
    exact (show (2:ℕ) ≠ 1 by decide) (table.2.2.2.1.symm.trans this)

theorem nonregular [Nontrivial G] :
    ∃ g ∈ S (productFamily G), ∃ h ∈ S (productFamily G),
    (∑ i, diffCount (A (productFamily G) i) (A (productFamily G) i) g) + 2 =
      3 * Fintype.card G ∧
    (∑ i, diffCount (A (productFamily G) i) (A (productFamily G) i) h) + 2 =
      2 * Fintype.card G := by
  obtain ⟨x,hx⟩ := exists_ne (0:G)
  let F := productFamily G
  have mem (a : G) : (1,a,0) ∈ S F := by
    exact mem_biUnion.mpr ⟨0,mem_univ _,mem_erase.mpr
      ⟨by simp [show (1:ZMod 9) ≠ 0 by decide],mem_product.mpr ⟨(by decide : (1:ZMod 9) ∈ V 0),mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩⟩⟩
  have c (a : G) : (∑ i, diffCount (A F i) (A F i) (1,a,0)) + 2 =
      2 * Fintype.card G + (if a=0 then Fintype.card G else 0) := by
    have ne : (1,a,0) ≠ (0:ZMod 9 × G × G) := by simp [show (1:ZMod 9) ≠ 0 by decide]
    have k : (∑ i, diffCount (F.T i) (F.T i) (1,a,0)) =
        (∑ i, diffCount (A F i) (A F i) (1,a,0)) + 2 := by
      simp only [remove F _ _ ne,sum_add_distrib,hits F ne]
      simp [hit,mem a,add_assoc]
    rw [← k]
    obtain ⟨_,_,_,_,e0,e1,e2⟩ := table
    have b (i : Fin 3) : diffCount (L G i) (L G i) (a,0) =
        if (a,0) ∈ L G i then Fintype.card G else 0 := by
      rw [count_sum]
      have t (y : G × G) (hy : y ∈ L G i) :
          (a,0)+y ∈ L G i ↔ (a,0) ∈ L G i := by
        have hh := (lines G i).2.2
        exact ⟨fun h => by simpa using hh _ h _ hy,fun h =>
          by simpa using hh _ h _ (hh _ (lines G i).2.1 _ hy)⟩
      split_ifs with h
      · rw [sum_congr rfl (g:=fun _ => 1) (fun y hy => if_pos ((t y hy).mpr h))]
        simp [(lines G i).1]
      exact sum_eq_zero fun y hy => if_neg (mt (t y hy).mp h)
    simp only [F,Fin.sum_univ_succ,times,Fin.succ_zero_eq_one]
    change diffCount (V 0) (V 0) 1 * diffCount (L G 0) (L G 0) (a,0) +
      (diffCount (V 1) (V 1) 1 * diffCount (L G 1) (L G 1) (a,0) +
      (diffCount (V 2) (V 2) 1 * diffCount (L G 2) (L G 2) (a,0) + 0)) = _
    simp only [e0,e1,e2,b]; simp [L]
  refine ⟨_,mem 0,_,mem x,?_,?_⟩
  · rw [c]; simp; omega
  · simpa [hx] using c x

theorem maxima [Nontrivial G] :
    IsGreatest {v | ∃ i g, g ≠ 0 ∧ row (A (productFamily G)) i g = v} 3 ∧
    IsGreatest {v | ∃ g, g ≠ 0 ∧ ext (A (productFamily G)) g = v} 6 := by
  obtain ⟨x,hx⟩ := exists_ne (0:G)
  let F := productFamily G
  let g : ZMod 9 × G × G := (1,0,x)
  have ne : g ≠ 0 := by simp [g,hx]
  have out (i) : g ∉ F.T i := by
    fin_cases i <;> simp [F,productFamily,g,L,V,hx.symm]; decide
  have os : g ∉ S F := by simp [S,A,out]
  constructor
  · constructor
    · refine ⟨0,g,ne,?_⟩
      have he : row (A F) 0 g = row F.T 0 g := by
        simp [row,remove F _ _ ne,hit,out]
      rw [he,rows]; exact table.2.2.1
    · rintro _ ⟨i,h,nh,rfl⟩
      refine le_trans (b:=row F.T i h) ?_ ((rows G i h).trans_le (table.2.1 i h.1))
      apply sum_le_sum
      intro j _
      split_ifs <;> simp [remove F _ _ nh,F]; omega
  · constructor
    · exact ⟨g,ne,by rw [product_epdf G |>.1 g ne,if_neg os]⟩
    · rintro _ ⟨g,h,rfl⟩
      rw [(product_epdf G).1 g h]
      split <;> decide
end EPDF.General
