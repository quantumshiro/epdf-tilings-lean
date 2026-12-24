import EPDF.LocalMass
namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)
variable {a b : ℝ}

theorem dist_bound : distance F ≤ 2 ∧ distance F ≤ 18*leak F := by
  unfold distance
  constructor
  · linarith [(ranges F (means F)).2.2.1]
  linarith [stable F]

theorem anchored (fit : Fit F a b) :
    distance F ≤ 18 * Real.sqrt ((cost F a b + (support F).card*((n:ℝ)-a)^2)/(m*n^3:ℝ)) := by
  refine (dist_bound F).2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
  have hn : (2:ℝ)≤n := by exact_mod_cast F.nontrivial_n
  have np : (0:ℝ)<n := by linarith
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m;omega)
  rw [leakage_formula F fit.support_zero,support_size,Nat.cast_mul,
    Nat.cast_sub (by have := F.nontrivial_n;omega),Nat.cast_one]
  have c : 0 ≤ cost F a b := by unfold cost; positivity
  field_simp
  have u := mul_nonneg (mul_nonneg mp.le (sq_nonneg ((n:ℝ)-a))) (show 0 ≤ (n:ℝ)-1 by linarith)
  linear_combination (n:ℝ)*c + u

theorem leak_le (fit : Fit F a b) (hb : 0 ≤ b) : (m:ℝ)*leak F ≤ b := by
  have hn : (2:ℝ)≤n := by exact_mod_cast F.nontrivial_n
  have hm : (2:ℝ)≤m := by exact_mod_cast F.nontrivial_m
  have np : (0:ℝ)<n := by linarith
  rw [leakage_formula F fit.support_zero]
  field_simp
  have u := mul_nonneg (show 0 ≤ 1+(m:ℝ)*(n-1:ℝ) by nlinarith) hb
  linear_combination ((n:ℝ)-1)*centered F a b fit.center + u

theorem quotient_bound (H : Finset G) (zero : 0 ∈ H) {k s : ℕ} (hk : 2≤k) (hs : 2≤s)
    (size : H.card=k^2) (fib : uniformFibres F H k) (sz : n=s*k) (fit : Fit F a b) :
    b^2/(12*m:ℝ) ≤ (k-1:ℝ)/(k+1:ℝ)*(1-1/(s:ℝ))^2*b^2/m ∧
    (k-1:ℝ)/(k+1:ℝ)*(1-1/(s:ℝ))^2*b^2/m ≤ error F a b := by
  have q := quotient_residual F H zero fit size fib
  have kp : (2:ℝ)≤k := by exact_mod_cast hk
  have sp : (2:ℝ)≤s := by exact_mod_cast hs
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m;omega)
  have dp : 0 < (k:ℝ)-1 := by linarith
  have sk : (n:ℝ)=s*(k:ℝ) := by exact_mod_cast sz
  constructor
  · have u : (1:ℝ)/3 ≤ (k-1:ℝ)/(k+1:ℝ) := by field_simp; linarith
    have v : (1:ℝ)/2 ≤ 1-1/(s:ℝ) := by field_simp; linarith
    have l := mul_le_mul u (pow_le_pow_left₀ (by norm_num) v 2) (by positivity)
      (by positivity)
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right l (sq_nonneg b)) mp.le)
    field_simp;ring_nf;exact le_rfl
  · rw [error,sk]
    rw [sk] at q
    field_simp
    apply le_of_mul_le_mul_left _ dp
    linear_combination q

theorem quotient_distance (H : Finset G) (zero : 0 ∈ H) {k s : ℕ} (hk : 2≤k) (hs : 2≤s)
    (size : H.card=k^2) (fib : uniformFibres F H k) (sz : n=s*k) :
    distance F ≤ 18*Real.sqrt (12*critical F / m) := by
  have q := quotient_bound F H zero hk hs size fib sz (means F)
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m;omega)
  have h := q.1.trans q.2
  have t := leak_le F (means F) (by unfold level;positivity)
  refine (dist_bound F).2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num))
  have e := pow_le_pow_left₀ (mul_nonneg mp.le (ranges F (means F)).1) t 2
  unfold critical
  field_simp at h ⊢
  apply le_of_mul_le_mul_left _ mp
  linear_combination h + e

theorem span_bound (H : Finset G) (i : Fin m) (sub : F.factors i ⊆ H)
    (cl : diffClosed (H : Set G)) {h : ℕ} (index : H.card*h=n*n) (hh : 2 ≤ h)
    (fit : Fit F a b) : (h-1:ℝ)^2/(m*h:ℝ)*leak F ^ 2 ≤ error F a b := by
  have h2 := F.nontrivial_m
  obtain ⟨j,hj⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro r; have := congrArg Fin.val r; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,by intro r; exact e (congrArg Fin.val r)⟩
  let k := occ F H j 0
  have size : H.card=n*k := (other_fibre F H i sub cl j hj 0).symm
  have h1 := F.nontrivial_n
  rw [size,mul_assoc] at index
  have sk : (n:ℝ) = (k:ℝ)*h := by exact_mod_cast (Nat.eq_of_mul_eq_mul_left (by omega) index).symm
  have q := span_residual F H i sub cl fit size
  have hn : (2:ℝ)≤n := by exact_mod_cast h1
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have np : (0:ℝ)<n := by linarith
  have hp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have c : 0 ≤ cost F a b := by unfold cost; positivity
  have w : (h-1:ℝ)^2*((n:ℝ)-a)^2 ≤ (h:ℝ)*cost F a b := by
    apply le_of_mul_le_mul_left _ (show 0<(n:ℝ)^2 by positivity)
    rw [sk] at q ⊢
    linear_combination (h:ℝ)^2*q + (h:ℝ)^2*c
  rw [leakage_formula F fit.support_zero,error]
  field_simp
  have u := mul_nonneg (mul_nonneg (sq_nonneg (h-1:ℝ)) (sq_nonneg ((n:ℝ)-a))) (show 0 ≤ 2*(n:ℝ)-1 by linarith)
  linear_combination (n:ℝ)^2*w + u
end EPDF.Critical
