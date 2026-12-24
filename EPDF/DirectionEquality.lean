import EPDF.DirectionObstruction
namespace EPDF.Directions
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
variable (f : K → K)

/-- Standard graphs are linear images of the power graph. -/
theorem linear_image (h : Standard f) :
    ∃ e : (K × K) ≃ₗ[K] (K × K), ∀ x : K, e (x,x^((q+1)/2)) = (x,f x) := by
  obtain ⟨a,b,hb,t⟩ := h
  refine ⟨{ toFun := fun z => (z.1,a*z.1+b*z.2)
            invFun := fun z => (z.1,(z.2-a*z.1)/b)
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_
            map_smul' := ?_ },?_⟩
  · intro x y
    ext <;> simp; ring
  · intro x y
    ext <;> simp; ring
  · intro z
    ext <;> simp; field_simp
  · intro z
    ext <;> simp; field_simp; ring
  intro x
  change (_,_) = _
  rw [t]

theorem standard_count (h : Standard f) (mod : q%4=1) :
    2*(bad f).card=q+3 := by
  obtain ⟨a,b,hb,t⟩ := h
  let g (x : K) := x^((q+1)/2)
  have base : 2*(bad g).card=q+3 := by
    obtain ⟨U,i,hg,_,n⟩ := sharp (K:=K) mod
    have na : ¬∀ x y, g (x+y)=g x+g y := by
      intro v
      apply n
      rw [hg.1]
      intro x hx y hy
      apply mem_graph.mpr
      rw [Prod.fst_sub,Prod.snd_sub,← mem_graph.mp hx,← mem_graph.mp hy]
      exact eq_sub_iff_add_eq.mpr ((v _ _).symm.trans (by rw [sub_add_cancel]))
    exact ((extremum U i g hg (Nat.odd_iff.mpr (by omega)) na).2 (by omega)).1
  have s (x y : K) (n : x≠y) : slope f x y = a+b*slope g x y := by
    rw [slope,slope,t,t]
    unfold g
    field_simp [sub_ne_zero.mpr n]
    ring
  have e : bad f = (bad g).image (fun r => a+b*r) := by
    ext d
    rw [slope_iff,mem_image]
    constructor
    · rintro ⟨x,y,n,rfl⟩
      exact ⟨_,(slope_iff _ _).mpr ⟨x,y,n,rfl⟩,(s _ _ n).symm⟩
    rintro ⟨r,h,rfl⟩
    obtain ⟨x,y,n,rfl⟩ := (slope_iff _ _).mp h
    exact ⟨x,y,n,(s _ _ n).symm⟩
  rw [e,card_image_of_injective _ (fun _ _ u => mul_left_cancel₀ hb (add_left_cancel u))]
  exact base

theorem prime_iff (prime : Nat.Prime q) (z : f 0=0) (sym : ∀ x, f (-x) = -f x) :
    2*(bad f).card=q+3 ↔ q%4=1 ∧ Standard f :=
  ⟨fun eq => ⟨parity f sym eq,prime_standard f prime z sym eq⟩,
    fun h => standard_count f h.2 h.1⟩

theorem nine_iff (nine : q=9) (z : f 0=0) (sym : ∀ x, f (-x) = -f x) :
    2*(bad f).card=q+3 ↔ Standard f := by
  refine ⟨fun eq => ?_,fun h => standard_count f h (by omega)⟩
  by_contra ne
  obtain ⟨l,h,o,d⟩ := obstruction f z sym eq ne
  rw [Nat.odd_iff] at o
  obtain ⟨n,p,e⟩ := FiniteField.card K (ringChar K)
  have r : ringChar K ∣ q := by
    rw [e];apply dvd_pow_self
    intro v;rw [v,pow_zero] at e;omega
  have d' : ringChar K ∣ 8 := by convert d using 1;omega
  rw [nine] at r
  exact p.not_dvd_one (by simpa using Nat.dvd_sub r d')

theorem necessary_exponent (z : f 0=0) (sym : ∀ x, f (-x) = -f x)
    (eq : 2*(bad f).card=q+3) (ne : ¬ Standard f) :
    let m := (q+1)/2
    let k := (layer f m 1).eraseLead.natDegree
    3 ≤ k ∧ k ≤ m-2 ∧ Odd k ∧ ringChar K ∣ 2*k+1 := by
  obtain ⟨l,h,o,d⟩ := obstruction f z sym eq ne
  have r : ringChar K ∣ q := (ringChar.spec K _).mp (Nat.cast_card_eq_zero K)
  have t := Nat.dvd_sub (dvd_mul_of_dvd_right d 2) r
  rw [Nat.odd_iff] at o
  dsimp only
  refine ⟨by omega,by omega,Nat.odd_iff.mpr o,?_⟩
  convert t using 1
  omega

variable [DecidableEq K]
theorem prime_family {m : ℕ} (F : ExactFamily (G:=K × K) (Fintype.card K) m)
    (i : Fin m) (g : withLines F i f) (odd : Odd q) (prime : Nat.Prime q)
    (na : ¬∀ x y, f (x+y)=f x+f y) :
    2*m=q+1 ↔ q%4=1 ∧ Standard f ∧ m=(good f).card+2 := by
  have z : f 0=0 := mem_graph.mp (g.1 ▸ F.zero_mem i)
  have sym (x) : f (-x) = -f x := by
    have t := F.symm i (x,f x) (by rw [g.1];simp)
    rw [g.1] at t
    exact mem_graph.mp t
  constructor
  · intro v
    obtain ⟨b,u,mx⟩ := (extremum F i f g odd na).2 v
    exact ⟨u,prime_standard f prime z sym b,mx⟩
  rintro ⟨u,s,c⟩
  have := standard_count f s u
  have := partition f
  omega

end EPDF.Directions
