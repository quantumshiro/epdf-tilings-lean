import EPDF.Masks
namespace EPDF.Cyclic
open Finset
variable {n m : ℕ} [NeZero n] (F : ExactFamily (G:=ZMod (n*n)) n m)

include F in
theorem only_two : m = 2 := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by have := F.nontrivial_n;omega)
  have : Fact p.Prime := ⟨hp⟩
  have h (i j : Fin m) (ne : i ≠ j) :=
    split_prime (p:=p) (k:=0) (by simpa using dvd_mul_of_dvd_left d n : p^(0+1) ∣ n*n)
      _ _ (F.symm i) (F.pair_exact i j ne)
  have := F.nontrivial_m
  by_contra hm
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  have ab := h a b (by simp [a,b])
  have ac := h a c (by simp [a,c])
  have bc := h b c (by simp [b,c])
  tauto

include F in
theorem odd_size : Odd n := by
  by_contra hn
  have hx (i : Fin m) : ∃ x ∈ blocks F i, -x=x := by
    by_contra! no
    let w (x : ZMod (n*n)) := if x.val < (-x).val then 1 else 0
    have p (x) (h : x ∈ blocks F i) : w x + w (-x) = 1 := by
      have : (-x).val ≠ x.val := fun e => no x h (ZMod.val_injective _ e)
      simp only [w,neg_neg];split_ifs <;> omega
    have cl (x) (h : x ∈ blocks F i) : -x ∈ blocks F i :=
      mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp h).1,F.symm i x (mem_erase.mp h).2⟩
    have t : ∑ x ∈ blocks F i, w (-x) = ∑ x ∈ blocks F i, w x :=
      sum_bij' (fun x _ => -x) (fun x _ => -x) cl cl (by simp) (by simp) (by simp)
    have e := sum_congr rfl p
    rw [sum_add_distrib,t,sum_const,smul_eq_mul,mul_one,block_size] at e
    have := F.nontrivial_n
    exact hn ⟨∑ x ∈ blocks F i, w x,by omega⟩
  have fix (x : ZMod (n*n)) (h : x ≠ 0) (e : -x=x) : x.val+x.val=n*n := by
    have : NeZero x := ⟨h⟩
    have a := ZMod.val_neg_of_ne_zero x
    rw [e] at a
    have := x.val_lt
    omega
  have := F.nontrivial_m
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  obtain ⟨x,a,e⟩ := hx i
  obtain ⟨y,b,d⟩ := hx j
  have ex := fix x (mem_erase.mp a).1 e
  have ey := fix y (mem_erase.mp b).1 d
  have eq : x=y := ZMod.val_injective _ (by omega)
  exact disjoint_left.mp (block_disjoint F (mem_univ i) (mem_univ j) (by simp [i,j])) a (eq ▸ b)

theorem classification (hn : 2 ≤ n) :
    Nonempty (ExactFamily (G:=ZMod (n*n)) n m) ↔ Odd n ∧ m = 2 := by
  constructor
  · rintro ⟨U⟩
    exact ⟨odd_size U,only_two U⟩
  rintro ⟨odd,rfl⟩
  obtain ⟨U,_⟩ := cyclic n (by obtain ⟨t,e⟩ := odd; omega) odd
  exact ⟨U⟩
end EPDF.Cyclic
