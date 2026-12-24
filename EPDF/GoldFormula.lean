import EPDF.Gold
import EPDF.Rank
namespace EPDF.Gold
open Finset Critical Polynomial
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E] [CharP E 2]
  [DecidableEq E]
local notation "φ" => FiniteField.frobeniusAlgHom K E
local notation "ι" => algebraMap K E
local notation "q" => Fintype.card K
local notation "n" => Fintype.card E

omit [CharP E 2] in
theorem fixed_count : (univ.filter fun x => φ x=x).card = q := by
  apply le_antisymm
  · let p : Polynomial E := Polynomial.X ^ (Fintype.card K) - Polynomial.X
    have s : (univ.filter fun x => φ x=x) ⊆ p.roots.toFinset := by
      intro x h
      rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card)]
      simp only [IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact (mem_filter.mp h).2
    refine (card_le_card s).trans (p.roots.toFinset_card_le.trans ((card_roots' _).trans ?_))
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card).le
  have h : univ.image ι ⊆ (univ.filter fun x => φ x=x) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,AlgHom.commutes φ y⟩
  simpa only [card_image_of_injective _ (algebraMap K E).injective,card_univ] using card_le_card h

omit [CharP E 2] [Fintype E] [DecidableEq E] in
theorem polar_power (s : K) (a x : E) :
    polar (power s) a x = ι s * (φ a*x + φ x*a) := by
  simp only [polar,power,pow_succ,show ∀ y : E, y^q=φ y from fun _ => rfl,map_add]
  ring

theorem frequency {s : K} (hs : s ≠ 0) {a : E} (ha : a ≠ 0) (x : E) :
    freq (power s) a x = q := by
  rw [shift_freq _ _ (by intro y z; simp only [polar_power,map_add]; ring),← fixed_count (K:=K) (E:=E)]
  have e (y : E) : polar (power s) a (y*a) = 0 ↔ φ y=y := by
    rw [polar_power,map_mul,show φ a*(y*a)+φ y*φ a*a=φ a*a*(φ y-y) by rw [CharTwo.sub_eq_add]; ring]
    simp [ha,hs,sub_eq_zero]
  symm
  refine card_bij' (fun y _ => y*a) (fun z _ => z/a) ?_ ?_ (by simp [ha]) (by simp [ha])
  · simp [e]
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(e (z/a)).mp (by simpa [ha] using (mem_filter.mp hz).2)⟩

theorem statistics (F : ExactFamily (G := E × E) (Fintype.card E) (Fintype.card K-1))
    (slopes : ∀ i, ∃ s : K, s ≠ 0 ∧ F.factors i = graph (power s)) :
    level F (support F) + 2 = q ∧
    level F (AMD.outside F) = (q-1:ℝ)*(n-q)/(n-q+2:ℝ) ∧
    leak F = (n-1:ℝ)*(n-q)/n^2 ∧
    critical F = (n-1:ℝ)*((n:ℝ)^2-(q:ℝ)^2)/(n^2*(n-q+2:ℝ)) := by
  have l : (q:ℝ) ≤ n := by exact_mod_cast Fintype.card_le_of_injective ι (algebraMap K E).injective
  have p : 1 ≤ q := Fintype.card_pos
  have b : ((q-1:ℕ):ℝ)<n+1 := by rw [Nat.cast_sub p,Nat.cast_one]; linarith
  have t := constant_rows F q b (by
    intro i
    obtain ⟨s,hs,e⟩ := slopes i
    refine ⟨power s,e,by simp [power],fun a ha => ?_⟩
    simp [frequency hs ha])
  rw [Nat.cast_sub p,Nat.cast_one,show (n:ℝ)+1-(q-1:ℝ)=n-q+2 by ring] at t
  refine ⟨t.1,t.2.1,t.2.2.1,?_⟩
  rw [t.2.2.2]
  ring
end EPDF.Gold
