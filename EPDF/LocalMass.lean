import EPDF.NoQuotient
namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m) (H : Finset G)

def occ (i : Fin m) (x : G) := ((F.factors i).filter fun y => y-x ∈ H).card

theorem local_mass (i : Fin m) :
    ∑ g ∈ H, (D F i g:ℝ) = ∑ x ∈ F.factors i, (occ F H i x:ℝ) := by
  have e := weighted (F.factors i) (F.factors i) (fun g => (hit H g:ℝ))
  simp only [hit,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero] at e
  rw [sum_ite_mem,univ_inter] at e
  simpa only [D,occ,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using e

theorem local_residual (zero : 0 ∈ H) (a b : ℝ) :
    ∑ g ∈ H, R F a b g =
      (∑ i, ((∑ x ∈ F.factors i, (occ F H i x:ℝ)) - n -
        (a-b)*((occ F H i 0:ℝ)-1))) - ((H.card:ℝ)-1)*b := by
  have row (g : G) : R F a b g =
      (∑ i, ((D F i g:ℝ) - (if g=0 then (n:ℝ) else 0) -
        (a-b)*((hit (F.factors i) g:ℝ) - if g=0 then 1 else 0))) -
      (b - if g=0 then b else 0) := by
    by_cases e : g=0
    · subst g; simp [R,D,count_sum,F.size,hit,F.zero_mem]
    simp only [if_neg e,sub_zero,sum_sub_distrib,← mul_sum,← Nat.cast_sum,hits F e]
    change R F a b g = (total F g:ℝ) - _ - _
    by_cases u : g ∈ support F <;> simp [R,e,u,hit];ring
  simp_rw [row]
  rw [sum_sub_distrib,sum_comm]
  congr 1
  · apply sum_congr rfl
    intro i _
    have h : ∑ g ∈ H, (hit (F.factors i) g:ℝ) = occ F H i 0 := by
      simp [hit,occ,filter_mem_eq_inter,inter_comm]
    rw [sum_sub_distrib,sum_sub_distrib,local_mass,← mul_sum,sum_sub_distrib,h]
    simp [zero]
  · simp [sum_sub_distrib,zero,sub_mul]

theorem local_square (zero : 0 ∈ H) (a b : ℝ) :
    (∑ g ∈ H, R F a b g)^2 ≤ ((H.card:ℝ)-1)*cost F a b := by
  have h := sum_mul_sq_le_sq_mul_sq (H.erase 0) (fun _ => (1:ℝ)) (R F a b)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [← sum_erase_add _ _ zero,show R F a b 0 = 0 by simp [R],add_zero]
  refine h.trans ?_
  have e : ((H.erase 0).card:ℝ) = H.card - (1:ℝ) := by
    rw [card_erase_of_mem zero,Nat.cast_sub (card_pos.mpr ⟨_,zero⟩),Nat.cast_one]
  rw [← e]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)

theorem fibres_sum (zero : 0 ∈ H) {a b : ℝ} (k : Fin m → ℕ)
    (fib : ∀ i, ∀ x ∈ F.factors i, occ F H i x=k i) :
    ∑ g ∈ H, R F a b g =
      (∑ i, ((k i:ℝ)-1)) * ((n:ℝ)-a+b) - ((H.card:ℝ)-1)*b := by
  rw [local_residual F H zero,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g:=fun _ => (k i:ℝ)) (fun x hx => congrArg Nat.cast (fib i x hx)),
    fib i 0 (F.zero_mem i),sum_const,nsmul_eq_mul,F.size]
  ring

theorem quotient_residual (zero : 0 ∈ H) {a b : ℝ} (fit : Fit F a b) {k : ℕ}
    (size : H.card=k^2) (fib : uniformFibres F H k) :
    (((k:ℝ)-1)*(n-k:ℝ)*b)^2 ≤ ((k:ℝ)^2-1)*cost F a b := by
  have e := local_square F H zero a b
  rw [fibres_sum F H zero (fun _ => k) fib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    size,Nat.cast_pow] at e
  have t : (m:ℝ)*(k-1:ℝ)*(n-a+b)-((k:ℝ)^2-1)*b = ((k:ℝ)-1)*(n-k:ℝ)*b := by
    linear_combination ((k:ℝ)-1) * centered F a b fit.center
  rwa [t] at e

theorem other_fibre (i : Fin m) (sub : F.factors i ⊆ H) (cl : diffClosed (H : Set G))
    (j : Fin m) (ne : i ≠ j) (x : G) : n * occ F H j x = H.card := by
  have e := weighted (F.factors i) (F.factors j) (fun g => (hit H (g-x):ℤ))
  simp only [exact_count (F.pair_exact i j ne),Nat.cast_one,one_mul] at e
  have t : ∑ g, (hit H (g-x):ℤ) = H.card := by
    change ∑ g, (fun z => (hit H z : ℤ)) ((Equiv.subRight x) g) = _
    refine ((Equiv.subRight x).sum_comp (fun z => (hit H z : ℤ))).trans ?_
    simp [hit]
  have u (y) (hy : y ∈ F.factors i) :
      ∑ z ∈ F.factors j, (hit H (z-y-x):ℤ) = occ F H j x := by
    unfold occ
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro z _
    have m : z-y-x ∈ H ↔ z-x ∈ H := by
      rw [show z-y-x=z-x-y by abel]
      exact ⟨fun h => by simpa using cl _ h _ (sub (F.symm i y hy)),fun h => cl _ h _ (sub hy)⟩
    simp [hit,m]
  rw [t,sum_congr rfl u,sum_const,F.size,nsmul_eq_mul] at e
  exact_mod_cast e.symm

theorem span_residual (i : Fin m) (sub : F.factors i ⊆ H) (cl : diffClosed (H : Set G))
    {a b : ℝ} (fit : Fit F a b) {k : ℕ} (size : H.card=n*k) :
    (((n:ℝ)-k)*(n-a))^2 ≤ ((n:ℝ)*k-1)*cost F a b := by
  have zero := sub (F.zero_mem i)
  have fib (j) (x) (hx : x ∈ F.factors j) : occ F H j x = if j=i then n else k := by
    split_ifs with h
    · subst j
      rw [occ,filter_true_of_mem (fun y hy => show y-x ∈ H from cl _ (sub hy) _ (sub hx)),F.size]
    have := F.nontrivial_n
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<n) ((other_fibre F H i sub cl j (Ne.symm h) x).trans size)
  have e := local_square F H zero a b
  rw [fibres_sum F H zero _ fib,size,Nat.cast_mul] at e
  have w : (∑ j : Fin m, (((if j=i then n else k:ℕ):ℝ)-1)) =
      (m:ℝ)*(k-1:ℝ)+(n-k:ℝ) := by
    simp_rw [apply_ite Nat.cast,show ∀ j : Fin m, ((if j=i then (n:ℝ) else k)-1) =
      ((k:ℝ)-1)+(if j=i then (n-k:ℝ) else 0) from fun j => by split_ifs <;> ring]
    simp [sum_add_distrib];ring
  rw [w] at e
  have l : ((m:ℝ)*(k-1:ℝ)+(n-k:ℝ))*(n-a+b)-(n*k-1:ℝ)*b = (n-k:ℝ)*(n-a) := by
    linear_combination ((k:ℝ)-1) * centered F a b fit.center
  rwa [l] at e
end EPDF.Critical
