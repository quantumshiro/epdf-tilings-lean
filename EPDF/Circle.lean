import EPDF.PcN
import EPDF.Rank

namespace EPDF.Quintic
open Finset Critical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [DecidableEq K]
local notation "n" => Fintype.card K
omit [Fintype K] [DecidableEq K] in
theorem three : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3

omit [Fintype K] [DecidableEq K] in
theorem two : (2:K) ≠ 0 := by
  intro h
  exact one_ne_zero (α := K) (by linear_combination (three (K:=K))-h)

theorem circle (ns : ¬IsSquare (-1:K)) {a : K} (ha : a ≠ 0) :
    (∑ t : K, (univ.filter fun u : K => t^2+u^2=a^2).card) = n+1 := by
  let S := univ.filter fun p : K × K => p.1^2+p.2^2=a^2
  have e : S.card = ∑ t : K, (univ.filter fun u : K => t^2+u^2=a^2).card := by
    simp only [S,card_filter,Fintype.sum_prod_type]
  rw [← e,← card_erase_add_one (show (-a,0) ∈ S by simp [S])]
  congr 1
  let f (z : K) := (a*(1-z^2)/(1+z^2),2*a*z/(1+z^2))
  have d (z : K) : 1+z^2 ≠ 0 := fun h =>
    ns ⟨z,by linear_combination -h⟩
  have r (p : K × K) (hp : p ∈ S.erase (-a,0)) : p.1+a ≠ 0 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hp
    simp only [S,mem_filter] at h
    intro he
    have eq := eq_neg_of_add_eq_zero_left he
    exact ne (Prod.ext eq (sq_eq_zero_iff.mp (by simpa [eq] using h.2)))
  symm
  rw [← card_univ]
  refine card_bij' (fun z _ => f z) (fun p _ => p.2/(p.1+a)) ?_ (by simp) ?_ ?_
  · intro z _
    have dz := d z
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · intro he
      have h : a*(1-z^2)/(1+z^2) = -a := congrArg Prod.fst he
      field_simp at h
      exact two (K:=K) (by linear_combination h)
    · dsimp [f]
      field_simp
      ring
  · intro z _
    have dz := d z
    have eq : (f z).1+a=2*a/(1+z^2) := by dsimp [f]; field_simp; ring
    rw [eq]
    change 2*a*z/(1+z^2)/(2*a/(1+z^2))=z
    have t := two (K:=K)
    field_simp
  intro p hp
  have h := (mem_filter.mp (mem_erase.mp hp).2).2
  have hr := r p hp
  have hz := d (p.2/(p.1+a))
  apply Prod.ext <;> dsimp only [f] <;> rw [div_eq_iff hz] <;> field_simp
  · linear_combination -(p.1+a)*h
  · linear_combination -p.2*h

omit [Fintype K] [DecidableEq K] in
theorem collision {a : K} (ha : a ≠ 0) (t u : K) :
    (a+(u+a))^5-(u+a)^5=(a+(t+a))^5-(t+a)^5 ↔
    u=t ∨ u= -t ∨ t^2+u^2=a^2 := by
  have h (z : K) : a+(z+a)=z-a := by linear_combination a*(three (K:=K))
  rw [h,h,← sub_eq_zero,show (u-a)^5-(u+a)^5-((t-a)^5-(t+a)^5) =
      -a*(u-t)*(u+t)*(t^2+u^2-a^2) by
    linear_combination -a*(u-t)*(u+t)*(3*t^2+3*u^2+7*a^2)*(three (K:=K))]
  simp [mul_eq_zero,ha,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
end EPDF.Quintic
