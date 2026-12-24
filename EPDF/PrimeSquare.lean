import EPDF.Obstruction
namespace EPDF.Cyclic
open Finset Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
def red (p : ℕ) [Fact p.Prime] : ZMod (p*p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p p) _
def multiples (p : ℕ) [Fact p.Prime] := univ.filter fun x => red p x = 0

theorem red_zero (x : ZMod (p*p)) : red p x = 0 ↔ p ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

theorem mask_zero (A : Finset (ZMod (p*p))) (h : 0 ∈ A)
    (d : cyclotomic (p^(1+1)) ℤ ∣ mask A) : multiples p ⊆ A := by
  have c (x : ZMod (p*p)) : (mask A).coeff x.val = if x ∈ A then 1 else 0 := by
    simp [mask,coeff_X_pow,(ZMod.val_injective _).eq_iff]
  have z : (mask A).coeff 0 = 1 := by simpa [h] using c 0
  obtain ⟨Q,e⟩ := d
  have nq : Q ≠ 0 := by intro hq; simp [e,hq] at z
  have small : Q.natDegree < p := by
    have u : (mask A).natDegree ≤ p*p-1 :=
      natDegree_sum_le_of_forall_le _ _ fun x _ => by rw [natDegree_X_pow];have := x.val_lt;omega
    rw [e,natDegree_mul (cyclotomic.irreducible (pow_pos hp.out.pos _)).ne_zero nq,
        natDegree_cyclotomic,Nat.totient_prime_pow hp.out (by decide)] at u
    norm_num [Nat.mul_sub] at u
    have := hp.out.pos
    have := Nat.mul_pos this this
    omega
  have cc (k : ℕ) (hk : k < p) : (mask A).coeff (p*k) = Q.coeff 0 := by
    rw [e,cyclotomic_prime_pow_eq_geom_sum hp.out,sum_mul,finsetSum_coeff,
      sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp [← pow_mul,coeff_X_pow_mul']
    intro j _ hj
    rw [pow_one,← pow_mul,coeff_X_pow_mul']
    split_ifs with l
    · have a := (Nat.le_of_mul_le_mul_left l hp.out.pos)
      have := Nat.mul_le_mul_left p (show j+1 ≤ k by omega)
      rw [mul_add,mul_one] at this
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rfl
  have q : Q.coeff 0 = 1 := by simpa [z] using (cc 0 hp.out.pos).symm
  intro x hx
  obtain ⟨k,hk⟩ := (red_zero x).mp (mem_filter.mp hx).2
  have ly := x.val_lt
  rw [hk] at ly
  have t := cc k (lt_of_mul_lt_mul_left' ly)
  rw [← hk,c,q] at t
  split_ifs at t with ht
  · exact ht
  contradiction

theorem card_mult : (multiples p).card = p := by
  conv_rhs => rw [← card_range p]
  symm
  refine card_bij' (fun k _ => ((p*k:ℕ):ZMod (p*p))) (fun x _ => x.val/p) ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_natCast,Nat.cast_mul, ZMod.natCast_self,zero_mul]⟩
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.out.pos).mpr x.val_lt)
  · intro k hk
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp.out.pos),
      Nat.mul_div_cancel_left _ hp.out.pos]
  · intro x hx
    rw [Nat.mul_div_cancel' ((red_zero x).mp (mem_filter.mp hx).2),ZMod.natCast_zmod_val]

theorem transversal (B : Finset (ZMod (p*p))) (c : B.card=p) :
    exactDifference (multiples p : Set (ZMod (p*p))) B ↔
      Function.Bijective (fun x : B => red p x.val) := by
  rw [exact_iff_disjoint _ _ (by rw [card_mult,c,ZMod.card]),
    Fintype.bijective_iff_injective_and_card]
  simp only [Fintype.card_coe,c,ZMod.card,and_true]
  constructor
  · intro d x y e
    dsimp at e
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact d _ ⟨0,mem_filter.mpr ⟨mem_univ _,map_zero _⟩,x.val-y.val,
      mem_filter.mpr ⟨mem_univ _,by rw [map_sub,e,sub_self]⟩,sub_zero _⟩
      ⟨_,y.property,_,x.property,rfl⟩
  · rintro h _ ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,e⟩
    have t : red p b = red p a := sub_eq_zero.mp (by
      rw [← map_sub,e,map_sub,(mem_filter.mp hy).2,(mem_filter.mp hx).2,sub_self])
    rw [← e,show b=a from congrArg Subtype.val (h (a₁:=⟨b,hb⟩) (a₂:=⟨a,ha⟩) t),sub_self]

theorem prime_square (F : ExactFamily (G:=ZMod (p*p)) p 2) :
    ∃ i j, i ≠ j ∧ F.factors i = multiples p ∧
      Function.Bijective (fun x : F.factors j => red p x.val) := by
  have h := split_prime (p:=p) (k:=1) (by simp [sq] : p^(1+1) ∣ p*p)
    _ _ (F.symm 0) (F.pair_exact 0 1 (by decide))
  have a : ∃ i j : Fin 2, i ≠ j ∧ cyclotomic (p^(1+1)) ℤ ∣ mask (F.factors i) := by
    by_cases e : cyclotomic (p^(1+1)) ℤ ∣ mask (F.factors 1)
    · exact ⟨1,0,by decide,e⟩
    exact ⟨0,1,by decide,h.mpr e⟩
  obtain ⟨i,j,n,d⟩ := a
  have eq := (eq_of_subset_of_card_le (mask_zero _ (F.zero_mem i) d) (by rw [card_mult,F.size])).symm
  exact ⟨i,j,n,eq,(transversal _ (F.size j)).mp (eq ▸ F.pair_exact i j n)⟩
end EPDF.Cyclic
