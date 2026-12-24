import EPDF.UniformDirections
import Mathlib.Algebra.Polynomial.Expand

namespace EPDF.Directions
open Polynomial
variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "Y" => Polynomial.X

def Power (p i : ℕ) := ∃ k : ℕ, i = p^k
def Sparse (p j : ℕ) (A : K[X]) := ∀ i : ℕ, j < i → ¬Power p i → A.coeff i = 0

include hp in
lemma shift {i a b : ℕ} (_ab : a < b) (A : K[X]) (nz : (A^(p^a)).coeff i ≠ 0) :
    ∃ k, i=k*p^a ∧ (A^(p^b)).coeff (k*p^b) ≠ 0 := by
  rw [← map_iterateFrobenius_expand,coeff_map,iterateFrobenius_def,
    coeff_expand (pow_pos hp.out.pos _)] at nz
  split at nz
  next d =>
    refine ⟨i/p^a,(Nat.div_mul_cancel d).symm,?_⟩
    rw [← map_iterateFrobenius_expand,coeff_map,iterateFrobenius_def,coeff_expand_mul (pow_pos hp.out.pos _)]
    exact pow_ne_zero _ (fun z => nz (by rw [z,zero_pow (pow_pos hp.out.pos a).ne']))
  next => exact (nz (zero_pow (pow_pos hp.out.pos a).ne')).elim

include hp in
lemma sparse_lower {j b : ℕ} (A : K[X]) (top : Sparse p j (A^(p^b)))
    {a : ℕ} (ab : a < b) (i : ℕ) (jp : 0 < j) (hi : j ≤ i) (nn : ¬ Power p i) :
    (A^(p^a)).coeff i = 0 := by
  by_contra h
  obtain ⟨k,rfl,nz⟩ := shift ab A h
  by_cases z : k = 0
  · subst k; simp at hi;omega
  have ne : ¬Power p (k*p^b) := by
    rintro ⟨d,e⟩
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp.out).mp (show k ∣ p^d from ⟨_,e.symm⟩)
    exact nn ⟨r+a,by rw [hr,pow_add]⟩
  exact nz (top _ (hi.trans_lt (Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr ab) (Nat.pos_of_ne_zero z))) ne)

include hp in
lemma deriv_small {j b : ℕ} (A : K[X]) (top : Sparse p j (A^(p^b)))
    (_hb : 0 < b) : (derivative A).natDegree * p^b ≤ j := by
  by_contra! l
  let k := (derivative A).natDegree
  have kn : 0<k := Nat.pos_of_ne_zero (fun z => by change k*p^b > j at l;rw [z,zero_mul] at l;omega)
  have v : (derivative A).coeff k ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun h => kn.ne' (by simp [k,h]))
  rw [coeff_derivative] at v
  have nt : ¬Power p (k+1) := by
    rintro ⟨a,e⟩
    cases a with
    | zero => simp at e;omega
    | succ r =>
      have c := (CharP.cast_eq_zero_iff K p (k+1)).mpr (by rw [e,pow_succ];exact dvd_mul_left _ _)
      rw [Nat.cast_add,Nat.cast_one] at c
      exact v (by rw [c,mul_zero])
  have ns : ¬Power p ((k+1)*p^b) := by
    rintro ⟨d,e⟩
    obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp.out).mp (show k+1 ∣ p^d from ⟨_,e.symm⟩)
    exact nt ⟨r,hr⟩
  have z := top _ (l.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ k))) ns
  rw [← map_iterateFrobenius_expand,coeff_map,iterateFrobenius_def,
    coeff_expand_mul (pow_pos hp.out.pos _)] at z
  exact (mul_ne_zero_iff.mp v).1 (eq_zero_of_pow_eq_zero z)


lemma cancel_monic (H B : K[X]) (e : B.natDegree = H.natDegree) (m : B.Monic)
    (h : 0 < H.natDegree) : (H-C H.leadingCoeff*B).natDegree < H.natDegree := by
  suffices (H-C H.leadingCoeff*B).natDegree ≤ H.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,coeff_C_mul]
  by_cases a : i = H.natDegree
  · rw [a,← e,m.coeff_natDegree,e,mul_one];exact sub_self _
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),
    mul_zero,sub_zero]

include hp in
theorem gap {j b d : ℕ} (A : K[X]) (mon : A.Monic) (deg : A.natDegree=p^d)
    (big : 3 ≤ p^b) (jp : 1<j) (nn : ¬Power p j)
    (size : j*(p^b-1) < A.natDegree*p^b)
    (top : Sparse p j (A^(p^b))) (H : K[X]) (dvd : A ∣ H)
    (dh : derivative H = 1) (sm : H.natDegree < A.natDegree*p^b)
    (s : Sparse p j H) (nz : H.coeff j ≠ 0) : False := by
  have ap : 0 < A.natDegree := deg.symm ▸ pow_pos hp.out.pos d
  have bp : 0 < b := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at big;omega
  induction k : H.natDegree using Nat.strong_induction_on generalizing H with
  | h k ih =>
    subst k
    by_cases l : max j A.natDegree < H.natDegree
    · have hl : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun z => by simp [z] at nz)
      have pw : Power p H.natDegree := by
        by_contra no
        exact hl (s _ (by omega) no)
      obtain ⟨e,he⟩ := pw
      obtain ⟨a,pa,ab,dg⟩ : ∃ a : ℕ, 0<a ∧ a<b ∧ A.natDegree*p^a=H.natDegree := by
        have de : d < e := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (by omega)
        have eb : e < d+b := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (by rw [pow_add];rw [deg,he] at sm;exact sm)
        exact ⟨e-d,by omega,by omega,by rw [deg,← pow_add,Nat.add_sub_of_le de.le,he]⟩
      let U := A^(p^a)
      have v : U.natDegree=H.natDegree := by rw [show U=A^(p^a) from rfl,natDegree_pow,mul_comm,dg]
      have dl := cancel_monic H U v (mon.pow _) (by omega)
      have c : derivative U=0 := by
        have z : ((p^a:ℕ):K) = 0 :=
          (CharP.cast_eq_zero_iff K p _).mpr (dvd_pow_self p pa.ne')
        rw [show U=A^(p^a) from rfl,derivative_pow,z,C_0,zero_mul,zero_mul]
      refine ih _ dl (H-C H.leadingCoeff*U) (dvd_sub dvd (dvd_mul_of_dvd_right
        (dvd_pow_self A (pow_pos hp.out.pos a).ne') _)) ?_ (dl.trans sm) ?_ ?_ rfl
      · simp [derivative_mul,dh,c]
      · intro i hi no
        rw [coeff_sub,coeff_C_mul,s _ hi no,sparse_lower A top ab i (by omega) hi.le no,mul_zero,sub_zero]
      rw [coeff_sub,coeff_C_mul,sparse_lower A top ab j (by omega) le_rfl nn,mul_zero,sub_zero]
      exact nz
    obtain ⟨B,hB⟩ := dvd
    have bn : B ≠ 0 := fun z => by simp [hB,z] at nz
    have kd : H.natDegree=A.natDegree+B.natDegree := by rw [hB,natDegree_mul mon.ne_zero bn]
    have u : 2*j < 3*A.natDegree := by
      have e : 2*j*(p^b-1) < 3*A.natDegree*(p^b-1) := by
        rw [mul_assoc]
        apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left size (by decide : 0<2))
        nlinarith only [Nat.mul_le_mul_left A.natDegree (show 2*p^b ≤ 3*(p^b-1) by omega)]
      exact lt_of_mul_lt_mul_right' e
    have v := deriv_small A top bp
    have da : (derivative A * B).natDegree < A.natDegree := by
      have t : 3*(derivative A).natDegree ≤ j := by nlinarith
      exact natDegree_mul_le.trans_lt (by omega)
    have div : A ∣ 1-derivative A*B := by
      rw [hB,derivative_mul] at dh
      exact ⟨derivative B,by linear_combination -dh⟩
    have eq : 1-derivative A*B = 0 := by
      by_contra h
      have := (natDegree_le_of_dvd div h).trans (natDegree_sub_le _ _)
      rw [natDegree_one] at this
      omega
    have mul := (sub_eq_zero.mp eq).symm
    have az : derivative A ≠ 0 := fun z => by simp [z] at mul
    have bd : B.natDegree=0 := by
      have a := natDegree_mul az bn
      rw [mul,natDegree_one] at a;omega
    have z := sparse_lower A top bp j (by omega) le_rfl nn
    rw [pow_zero,pow_one] at z
    apply nz
    rw [hB,eq_C_of_natDegree_eq_zero bd,coeff_mul_C,z,zero_mul]
end EPDF.Directions
