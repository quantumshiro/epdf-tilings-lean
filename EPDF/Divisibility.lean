import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EPDF

private theorem reduced (N u v r : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hlt : u < N)
    (hc : IsCoprime u v) (hn : IsCoprime N r) (hr : IsCoprime (u+v) r)
    (he : r*u*v=N*(N-u+v)) (hd : u+v ∣ N+r*v) : False := by
  have hN : 0 < N := by omega
  have hdiv : N ∣ u*v := hn.dvd_of_dvd_mul_left ⟨N-u+v,by rw [← mul_assoc,he]⟩
  have hx : IsCoprime (u+v) v := by simpa using hc.add_mul_left_left 1
  have hmod : u+v ∣ r-1 := by
    apply (hx.pow_right (n := 2)).dvd_of_dvd_mul_right
    apply hr.dvd_of_dvd_mul_left
    obtain ⟨w,hw⟩ := hd
    refine ⟨-w*(N-u+v-r*v),?_⟩
    linear_combination -he - (N-u+v-r*v)*hw
  have hdk : u+v ∣ N-u := by
    rw [show N-u=N+r*v-(r-1)*v-(u+v) by ring]
    exact dvd_sub (dvd_sub hd (dvd_mul_of_dvd_left hmod v)) (dvd_refl _)
  obtain ⟨k,hk⟩ := hdk
  have hp : 0 < k := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u+v by omega) h]
  have eq : N=(k+1)*u+k*v := by linarith
  have ku : k < u := by
    by_contra! h
    nlinarith [Int.le_of_dvd (mul_pos hu hv) hdiv, mul_le_mul_of_nonneg_right h hv.le]
  obtain ⟨t,ht⟩ := hdiv
  have dk : N ∣ k*(k+1) := by
    obtain ⟨a,b,hab⟩ := hc.pow (m := 2) (n := 2)
    refine ⟨a*k*(u-k*t)+b*(k+1)*(v-(k+1)*t),?_⟩
    linear_combination - (a*k*u+b*(k+1)*v)*eq - (a*k^2+b*(k+1)^2)*ht - k*(k+1)*hab
  nlinarith [Int.le_of_dvd (mul_pos hp (show 0 < k+1 by omega)) dk,mul_pos hp hv]

theorem impossible (n m b r L s : ℤ)
    (hn : 1 < n) (hb : 0 < b) (hr : 1 < r) (hm : m*r=n+1)
    (hL : 0 < L) (hs : 0 < s)
    (diff : L-s=n-b*r) (prod : L*s=b*n)
    (d1 : L+s ∣ n^2) (d2 : L+s ∣ m*n+s) : False := by
  have lt : L < n := by
    have eq : (n-L)*(n+s)=b*n*(r-1) := by linear_combination -n*diff - prod
    have p := mul_pos (mul_pos hb (show 0 < n by omega)) (show 0 < r-1 by omega)
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0 ≤ n+s by omega)]
  have cn : IsCoprime n r := ⟨-1,m,by linarith⟩
  have cr := (cn.pow_left (m := 2)).of_isCoprime_of_dvd_left d1
  have d3 : L+s ∣ n+r*s := by
    rw [show n+r*s=r*(m*n+s)-n^2 by linear_combination -n*hm]
    exact dvd_sub (dvd_mul_of_dvd_right d2 r) d1
  let e := GCDMonoid.gcd L s
  have el : e ∣ L := gcd_dvd_left _ _
  have es : e ∣ s := gcd_dvd_right _ _
  have en : e ∣ n := by
    simpa using dvd_sub (dvd_trans (dvd_add el es) d3) (dvd_mul_of_dvd_right es r)
  have ep : 0 < e := lt_of_le_of_ne (Int.gcd_nonneg L s)
    (fun h => by have : e = 0 := h.symm; rw [this,zero_dvd_iff] at es; omega)
  let u := L/e
  let v := s/e
  let N := n/e
  have eu : e*u=L := by rw [mul_comm]; exact Int.ediv_mul_cancel el
  have ev : e*v=s := by rw [mul_comm]; exact Int.ediv_mul_cancel es
  have eN : e*N=n := by rw [mul_comm]; exact Int.ediv_mul_cancel en
  have uv : IsCoprime u v := isCoprime_div_gcd_div_gcd (p := L) (q := s) hs.ne'
  have ed : e*(u+v) = L+s := by rw [mul_add,eu,ev]
  apply reduced N u v r
  · exact pos_of_mul_pos_right (eu.symm ▸ hL : 0 < e*u) ep.le
  · exact pos_of_mul_pos_right (ev.symm ▸ hs : 0 < e*v) ep.le
  · exact lt_of_mul_lt_mul_left (by rw [eu,eN]; exact lt) ep.le
  · exact uv
  · exact cn.of_isCoprime_of_dvd_left ⟨e,by rw [mul_comm,eN]⟩
  · exact cr.of_isCoprime_of_dvd_left ⟨e,by rw [mul_comm,ed]⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ep.ne')
    calc
      e^2*(r*u*v) = r*(e*u)*(e*v) := by ring
      _ = e*N*(e*N-e*u+e*v) := by rw [eu,ev,eN]; linear_combination r*prod + n*diff
      _ = _ := by ring
  · obtain ⟨w,hw⟩ := d3
    refine ⟨w,mul_left_cancel₀ ep.ne' ?_⟩
    rw [mul_add,← mul_assoc e (u+v), ed, eN, mul_left_comm e r,ev,hw]

end EPDF
