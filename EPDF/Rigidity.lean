import EPDF.Spectrum
import EPDF.Divisibility

namespace EPDF
open Finset
open scoped Classical

private theorem trace_ne {m n b r : ℤ}
    (hm : 1 < m) (hn : 1 < n) (hb : 0 < b) (hr : 1 < r) (eq : m*r=n+1) :
    2*(n*n*m-m*n) ≠ (n*n-1)*(n-b*r) := by
  intro e
  have h : 2*n = r*(n-b*r) := by
    apply mul_left_cancel₀ (show m*(n-1) ≠ 0 by exact ne_of_gt (by nlinarith))
    linear_combination e - (n-1)*(n-b*r)*eq
  have d : r ∣ 2 := ⟨2*m-(n-b*r),by linear_combination -h - 2*eq⟩
  have : r = 2 := by have := Int.le_of_dvd (by decide) d; omega
  subst r
  omega

/-- The first moment separates the two roots, so Galois theory is unnecessary. -/
private theorem integral_root {ι : Type*} (A : Finset ι) (f : ι → ℂ) (c p t : ℤ)
    (hne : A.Nonempty) (hi : ∀ x, IsIntegral ℤ (f x))
    (hq : ∀ x ∈ A, f x ^ 2 = c * f x + p)
    (ht : ∑ x ∈ A, f x = (t:ℂ)) (hs : 2*t ≠ (A.card:ℤ)*c) :
    ∃ k : ℤ, k^2 = c*k+p := by
  obtain ⟨x,hx⟩ := hne
  let B := A.filter fun y => f y = f x
  have he : (t:ℂ) = A.card*((c:ℂ)-f x) + B.card*(2*f x-c) := by
    rw [← ht,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,show B = _ from rfl,
      sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    split_ifs with e
    · rw [e]; ring
    · have h : (f y-f x)*(f y+f x-c)=0 := by linear_combination hq y hy - hq x hx
      linear_combination (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr e)
  have eq : (((2*(B.card:ℤ)-A.card : ℤ):ℂ))*f x =
      ((t-((A.card:ℤ)-B.card)*c : ℤ):ℂ) := by push_cast; linear_combination -he
  have nz : 2*(B.card:ℤ)-A.card ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul] at eq
    have eq' : 0 = t-((A.card:ℤ)-B.card)*c := by exact_mod_cast eq
    apply hs
    linear_combination -2*eq' - c*h
  obtain ⟨k,hk⟩ := int_lift (hi x) nz eq
  have hh := hq x hx
  rw [← hk] at hh
  exact ⟨k, by exact_mod_cast hh⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

theorem inverse_divides {L s : ℤ} (hp : 0 < L+s)
    (roots : ∀ χ ∈ dual G, X F χ = L ∨ X F χ = -(s:ℂ)) (g : G) (hg : g ≠ 0) :
    L+s ∣ (n:ℤ)^2*hit (support F) g - ((m:ℤ)*n+s) := by
  let P := (dual G).filter (fun χ => X F χ = L)
  have he : (((L+s:ℤ):ℂ))*(∑ χ ∈ P, χ (-g)) =
      (((n:ℤ)^2*hit (support F) g - ((m:ℤ)*n+s):ℤ):ℂ) := by
    have h0 : ∑ χ ∈ dual G, χ (-g) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      simp [dual,AddChar.sum_apply_eq_ite,hg]
    have h1 : ∑ χ ∈ dual G, (X F χ+s)*χ (-g) =
        ((n:ℂ)^2*(hit (support F) g : ℂ)-((m:ℂ)*n+s)) := by
      simp only [add_mul,sum_add_distrib,← mul_sum,h0,invert,← Nat.cast_sum,hits F hg]
      ring
    push_cast
    rw [← h1]
    unfold P
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun χ hχ => ?_
    split_ifs with h
    · rw [h]
    · rw [(roots χ hχ).resolve_left h]; ring
  obtain ⟨k,hk⟩ := int_lift (IsIntegral.sum _ fun χ _ => integral_char χ (-g)) hp.ne' he
  rw [← hk] at he
  exact ⟨k,by exact_mod_cast he.symm⟩

theorem rigidity : RigidityTarget (G := G) n m := by
  intro F
  refine ⟨?_,closed_dpdf F⟩
  rintro ⟨α,b,hd⟩ i
  by_contra hnc
  obtain ⟨g,hg,gu,hb,r,hr,hm,hc⟩ := obstruction F hd hnc
  have hn := F.nontrivial_n
  have hm' := F.nontrivial_m
  have size : ((dual G).card:ℤ) = (n:ℤ)*n-1 := by
    rw [dual_size F,Nat.cast_sub (by nlinarith : 1 ≤ n*n)]
    simp
  have ne : (dual G).Nonempty := card_pos.mp (by rw [dual_size F]; apply Nat.sub_pos_of_lt; nlinarith)
  have q (χ : AddChar G ℂ) (hχ : χ ∈ dual G) :
      X F χ ^ 2 = (((n:ℤ)-b*r:ℤ):ℂ)*X F χ + (((b:ℤ)*n:ℤ):ℂ) := by
    rw [← hc]; push_cast
    exact quadratic F hd χ (mem_erase.mp hχ).1
  have tr : ∑ χ ∈ dual G, X F χ = (((n:ℤ)*n*m-m*n:ℤ):ℂ) := by
    simpa [hit,F.zero_mem] using invert F 0
  have sep : 2*((n:ℤ)*n*m-m*n) ≠ ((dual G).card:ℤ)*((n:ℤ)-b*r) := by
    rw [size]
    exact trace_ne (by omega) (by omega) (by omega) hr hm
  obtain ⟨k,hk⟩ := integral_root _ _ _ _ _ ne (integral_X F) q tr sep
  have pp : 0 < (b:ℤ)*n := mul_pos (by omega) (by omega)
  obtain ⟨L,s,hL,hs,diff,prod⟩ : ∃ L s : ℤ, 0 < L ∧ 0 < s ∧
      L-s=(n:ℤ)-b*r ∧ L*s=(b:ℤ)*n := by
    have h : 0 < k*(k-((n:ℤ)-b*r)) := by nlinarith
    rcases mul_pos_iff.mp h with ⟨a,c⟩|⟨a,c⟩
    · exact ⟨k,k-((n:ℤ)-b*r),a,c,by ring,by nlinarith⟩
    · exact ⟨(n:ℤ)-b*r-k,-k,by omega,by omega,by ring,by nlinarith⟩
  have roots (χ : AddChar G ℂ) (hχ : χ ∈ dual G) :
      X F χ = L ∨ X F χ = -(s:ℂ) := by
    have h := q χ hχ
    rw [← diff,← prod] at h
    push_cast at h
    have eq : (X F χ-L)*(X F χ- -(s:ℂ))=0 := by linear_combination h
    simpa only [sub_eq_zero] using mul_eq_zero.mp eq
  have divs := inverse_divides F (by omega : 0 < L+s) roots
  have d₂ : L+s ∣ (m:ℤ)*n+s := by simpa only [hit,if_neg gu,Nat.cast_zero,mul_zero,zero_sub,dvd_neg] using divs g hg
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((F.factors i).erase 0).card by
    rw [card_erase_of_mem (F.zero_mem i), F.size]; omega)
  have hxs : x ∈ support F := mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have d₁ : L+s ∣ (n:ℤ)^2 := by
    simpa [hit,hxs] using dvd_add (divs x (mem_erase.mp hx).1) d₂
  exact impossible n m b r L s (by omega) (by omega) hr hm hL hs diff prod d₁ d₂

end EPDF
