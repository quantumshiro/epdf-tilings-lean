import EPDF.Cyclic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

namespace EPDF.Cyclic
open Finset Polynomial
variable {N : ℕ} [NeZero N]

noncomputable def mask (A : Finset (ZMod N)) : ℤ[X] := ∑ x ∈ A, Polynomial.X ^ x.val

theorem factor (A B : Finset (ZMod N)) (s : symmetric (A : Set (ZMod N)))
    (h : exactDifference (A : Set (ZMod N)) B) :
    ∃ R : ℤ[X], R.eval 1 = 1 ∧
      mask A * mask B = (∑ k ∈ range N, (Polynomial.X : ℤ[X])^k) * R := by
  let Y := (Polynomial.X : ℤ[X])
  let f (x y : ZMod N) := if N ≤ (-x).val + y.val then Y^(y-x).val else 0
  have t (x y : ZMod N) : Y^(-x).val * Y^y.val =
      Y^(y-x).val + (Y^N-1)*f x y := by
    rw [← pow_add,show y-x= -x+y by abel]
    unfold f
    rw [show y-x= -x+y by abel]
    split_ifs with a
    · rw [ZMod.val_add_of_le a]
      have k : Y^N * Y^((-x).val+y.val-N) = Y^((-x).val+y.val) := by
        rw [← pow_add,Nat.add_sub_of_le a]
      linear_combination -k
    · rw [ZMod.val_add_of_lt (lt_of_not_ge a)];ring
  have m : mask A = ∑ x ∈ A, Y^(-x).val :=
    (sum_bij' (fun x _ => -x) (fun x _ => -x) (fun x hx => s x hx)
      (fun x hx => s x hx) (by simp) (by simp) (by simp) :
      ∑ x ∈ A, Y^(-x).val = ∑ x ∈ A, Y^x.val).symm
  have z : ∑ x ∈ A, ∑ y ∈ B, Y^(y-x).val = ∑ k ∈ range N, Y^k := by
    rw [← weighted A B (fun g => Y^g.val)]
    simp only [exact_count h,Nat.cast_one,one_mul]
    exact sum_bij' (fun x _ => x.val) (fun k _ => (k:ZMod N))
      (fun x _ => mem_range.mpr x.val_lt) (fun _ _ => mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun _ hk => ZMod.val_natCast_of_lt (mem_range.mp hk)) (fun _ _ => rfl)
  refine ⟨1+(Y-1)*(∑ x ∈ A, ∑ y ∈ B, f x y),by simp [Y],?_⟩
  rw [m,mask,sum_mul]
  change ∑ x ∈ A, Y^(-x).val * (∑ y ∈ B, Y^y.val) = _
  have u (x : ZMod N) : Y^(-x).val * (∑ y ∈ B, Y^y.val) =
      (∑ y ∈ B, Y^(y-x).val) + (Y^N-1)*∑ y ∈ B, f x y := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun y _ => t x y
  simp_rw [u]
  rw [sum_add_distrib,← mul_sum]
  rw [z,← geom_sum_mul]
  unfold Y; ring

theorem split_prime {p k : ℕ} [hp : Fact p.Prime] (hd : p^(k+1) ∣ N)
    (A B : Finset (ZMod N)) (s : symmetric (A : Set (ZMod N)))
    (h : exactDifference (A : Set (ZMod N)) B) :
    (cyclotomic (p^(k+1)) ℤ ∣ mask A) ↔ ¬ cyclotomic (p^(k+1)) ℤ ∣ mask B := by
  obtain ⟨R,hr,e⟩ := factor A B s h
  let d := p^(k+1)
  let P := cyclotomic d ℤ
  let Y := (Polynomial.X : ℤ[X])
  have dp : 0 < d := pow_pos hp.out.pos _
  have pr : Prime P := (cyclotomic.irreducible dp).prime
  have g : P ∣ ∑ i ∈ range N, Y^i := by
    have t := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (show 1 ∈ d.properDivisors from Nat.mem_properDivisors.mpr
        ⟨one_dvd _,one_lt_pow₀ hp.out.one_lt (by omega)⟩)
    rw [pow_one] at t
    have a : Y^d-1 ∣ Y^N-1 := by
      obtain ⟨u,hu⟩ := (show d ∣ N from hd)
      rw [hu,pow_mul,← geom_sum_mul (Y^d) u]
      exact dvd_mul_left _ _
    apply (mul_dvd_mul_iff_left (show Y-1 ≠ 0 by intro he; have := congrArg (eval 0) he; simp [Y] at this)).mp
    rw [mul_geom_sum];exact dvd_trans t a
  have no : ¬ P ∣ R := by
    rintro ⟨Q,rfl⟩
    rw [eval_mul,show P.eval 1 = (p:ℤ) from eval_one_cyclotomic_prime_pow k] at hr
    exact hp.out.not_dvd_one (by exact_mod_cast (show (p:ℤ) ∣ 1 from ⟨_,hr.symm⟩))
  have one : P ∣ mask A ∨ P ∣ mask B := pr.dvd_or_dvd (e.symm ▸ dvd_mul_of_dvd_left g R)
  refine ⟨fun ha hb => ?_,fun hb => one.resolve_right hb⟩
  have l : P * P ∣ (∑ i ∈ range N, Y^i)*R := e ▸ mul_dvd_mul ha hb
  obtain ⟨Q,hq⟩ := g
  rw [hq,mul_assoc,mul_dvd_mul_iff_left pr.ne_zero] at l
  have b := (pr.dvd_or_dvd l).resolve_right no
  have bad : P*P ∣ Y^N-1 := by
    rw [← geom_sum_mul,hq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left P b) _
  have bad' := map_dvd (mapRingHom (Int.castRingHom ℚ)) bad
  change Polynomial.map (Int.castRingHom ℚ) (P*P) ∣ Polynomial.map (Int.castRingHom ℚ) (Y^N-1) at bad'
  simp only [Y,P,Polynomial.map_mul,map_cyclotomic_int,
    Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one] at bad'
  have sep := separable_X_pow_sub_C (n:=N) (1:ℚ) (by exact_mod_cast NeZero.ne N) one_ne_zero
  rw [map_one] at sep
  exact (cyclotomic.irreducible_rat dp).not_isUnit (sep.squarefree _ bad')

end EPDF.Cyclic
