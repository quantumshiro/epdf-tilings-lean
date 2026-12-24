import EPDF.Graphs
import Mathlib.FieldTheory.Finite.Basic

namespace EPDF.Gold
open Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E] [CharP E 2]
local notation "φ" => FiniteField.frobeniusAlgHom K E
local notation "ι" => algebraMap K E

/-- Translation by a ground-field element cannot be Frobenius on
one element of an odd degree extension, unless the translation is zero. -/
theorem no_shift {d : ℕ} (odd : Odd d) (card : Fintype.card E = Fintype.card K ^ d)
    (z : E) (c : K) (h : φ z = z+ι c) : c=0 := by
  have h2 : φ (φ z) = z := by
    rw [h,map_add,h,AlgHom.commutes,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hfix : z ^ (Fintype.card K ^ d) = φ z := by
    obtain ⟨k,rfl⟩ := odd
    clear card
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,pow_succ,pow_mul,pow_succ,pow_mul,ih]
      change φ (φ (φ z)) = φ z
      rw [h2]
  rw [← card,FiniteField.pow_card,h] at hfix
  exact (algebraMap K E).injective (by rw [map_zero]; exact (add_left_cancel (show z+ι c=z+0 by rw [← hfix,add_zero])))

def power (s : K) (x : E) := ι s * x^(Fintype.card K+1)

omit [Fintype E] in
theorem derivative (s : K) (a x : E) (ha : a ≠ 0) :
    power s (a+x) - power s x =
      φ a * a * (ι s + φ (ι s*(x/a)) - ι s*(x/a)) := by
  unfold power
  have eq (y : E) : y ^ Fintype.card K = φ y := rfl
  rw [pow_succ,pow_succ,eq (a+x),eq x,map_add,map_mul,AlgHom.commutes,map_div₀,CharTwo.sub_eq_add (ι s + _)]
  have hφ : φ a ≠ 0 := (map_ne_zero φ).mpr ha
  field_simp
  ring

variable [DecidableEq E]
theorem gold_pair {d : ℕ} (odd : Odd d) (card : Fintype.card E = Fintype.card K ^ d)
    {s t : K} (ne : s ≠ t) :
    exactDifference (graph (power (E := E) s) : Set (E × E)) (graph (power (E := E) t)) := by
  apply (exact_iff_disjoint _ _ (by simp)).mpr
  rintro ⟨a,b⟩ ⟨⟨x,u⟩,hx,⟨y,v⟩,hy,e⟩ ⟨⟨z,w⟩,hz,⟨r,l⟩,hr,h⟩
  simp only [mem_coe,mem_graph,Prod.mk_sub_mk,Prod.mk.injEq] at *
  subst u v w l
  have ey := sub_eq_iff_eq_add.mp e.1
  have er := sub_eq_iff_eq_add.mp h.1
  by_cases ha : a=0
  · have eb := e.2
    rw [ey,ha,zero_add,sub_self] at eb
    rw [ha,← eb]; rfl
  have he := e.2.trans h.2.symm
  rw [ey,er,derivative s _ _ ha,derivative t _ _ ha] at he
  have he' := mul_left_cancel₀ (mul_ne_zero ((map_ne_zero φ).mpr ha) ha) he
  apply False.elim
  apply sub_ne_zero.mpr ne.symm
  apply no_shift odd card (ι s*(x/a)-ι t*(z/a))
  rw [map_sub, map_sub]
  linear_combination he'

theorem family_full [DecidableEq K] {d : ℕ} (odd : Odd d)
    (card : Fintype.card E = Fintype.card K ^ d) (q : 4 ≤ Fintype.card K) :
    ∃ F : ExactFamily (G := E × E) (Fintype.card E) (Fintype.card K-1),
      (∀ s : Kˣ, ∃ i, F.factors i = graph (power (s:K))) ∧
      (∀ i, ∃ s : K, s ≠ 0 ∧ F.factors i = graph (power s)) ∧
      IsEPDF F ((Fintype.card K-2)*(Fintype.card K-3)) ((Fintype.card K-1)*(Fintype.card K-2)) := by
  let a := Fintype.equivFinOfCardEq (Fintype.card_units K)
  let f := fun i => (power ((a.symm i : Kˣ):K) : E → E)
  have p : ∀ i j, i ≠ j → ∀ x, Function.Bijective (fun y => f j (x+y)-f i y) := by
    intro i j h
    exact (graph_exact _ _).mp (gold_pair odd card
      (show (a.symm i : K) ≠ (a.symm j : K) from fun e => h (a.symm.injective (Units.ext e))))
  obtain ⟨F,h⟩ := graph_family f (by simp [f,power]) (by simp [CharTwo.neg_eq]) p
    Fintype.one_lt_card (by omega)
  exact ⟨F,fun s => ⟨a s,by simp [h,f]⟩,
    fun i => ⟨_,(a.symm i).ne_zero,h i⟩,by simpa [Nat.sub_sub] using puncturing F⟩

theorem family [DecidableEq K] {d : ℕ} (odd : Odd d)
    (card : Fintype.card E = Fintype.card K ^ d) (q : 4 ≤ Fintype.card K) :
    ∃ F : ExactFamily (G := E × E) (Fintype.card E) (Fintype.card K-1),
      (∀ s : Kˣ, ∃ i, F.factors i = graph (power (s:K))) ∧
      IsEPDF F ((Fintype.card K-2)*(Fintype.card K-3)) ((Fintype.card K-1)*(Fintype.card K-2)) := by
  obtain ⟨F,t,_,e⟩ := family_full odd card q
  exact ⟨F,t,e⟩
end EPDF.Gold
