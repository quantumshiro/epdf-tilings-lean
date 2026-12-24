import EPDF.GoldFormula
namespace EPDF.Gold
open Finset
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E] [CharP E 2]
local notation "φ" => FiniteField.frobeniusAlgHom K E
local notation "ι" => algebraMap K E
local notation "q" => Fintype.card K

theorem permutation {d : ℕ} (odd : Odd d) (card : Fintype.card E = q ^ d) :
    Function.Bijective (fun a : E => φ a*a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro x y h
  dsimp at h
  by_cases hy : y=0
  · simp [hy] at h; exact h.trans hy.symm
  let z := x/y
  have f : φ z*z=1 := by
    rw [show z=x/y by rfl,map_div₀,div_mul_div_comm,h,div_self (by simp [hy])]
  have g : φ (φ z) = z := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one f)
    rw [mul_comm z,f,← map_mul,f,map_one]
  have t : z ^ (q ^ d) = φ z := by
    obtain ⟨k,rfl⟩ := odd
    clear card
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,pow_succ,pow_mul,pow_succ,pow_mul,ih]
      change φ (φ (φ z)) = φ z
      rw [g]
  rw [← card,FiniteField.pow_card] at t
  rw [← t] at f
  have e := sq_eq_one_iff.mp (show z^2=1 by rw [sq,f])
  rw [CharTwo.neg_eq,or_self] at e
  exact (div_eq_one_iff_eq hy).mp e

theorem generates [DecidableEq E] {d : ℕ} (odd : Odd d) (card : Fintype.card E = q ^ d)
    (large : q < Fintype.card E) {s : K} (hs : s ≠ 0) :
    AddSubgroup.closure (graph (power (E:=E) s) : Set (E × E)) = ⊤ := by
  let H := AddSubgroup.closure (graph (power (E:=E) s) : Set (E × E))
  have pt (x : E) : (x,power s x) ∈ H := AddSubgroup.subset_closure (by simp)
  obtain ⟨u,hu⟩ : ∃ u : E, φ u ≠ u := by
    by_contra! h
    have e := fixed_count (K:=K) (E:=E)
    simp only [h,filter_true,card_univ] at e
    exact large.ne e.symm
  have v (y : E) : ((0:E),y) ∈ H := by
    have c : ι s*(φ u+u) ≠ 0 := mul_ne_zero (by simp [hs]) (by
      rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hu)
    obtain ⟨a,ha⟩ := (permutation odd card).2 (y/(ι s*(φ u+u)))
    dsimp only at ha
    have h := sub_mem (sub_mem (pt (a+u*a)) (pt a)) (pt (u*a))
    change (a+u*a-a-u*a,polar (power s) a (u*a)) ∈ H at h
    rw [show a+u*a-a-u*a=0 by abel,polar_power,map_mul,
      show ι s*(φ a*(u*a)+φ u*φ a*a)=φ a*a*(ι s*(φ u+u)) by ring,ha,div_mul_cancel₀ _ c] at h
    exact h
  apply top_unique
  rintro ⟨x,y⟩ _
  simpa using add_mem (pt x) (v (y-power s x))
end EPDF.Gold
