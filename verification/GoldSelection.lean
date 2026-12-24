import EPDF.Constructions
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Gold graphs selected by any injection into the nonzero base-field elements. -/
namespace EPDF.Gold
open Critical Filter Topology

noncomputable def residual (q m n : ℝ) : ℝ :=
  (n-1)*(n-q)*((q-m)*n+q)/(n^2*(n+1-m))

noncomputable def lower (q n : ℝ) : ℝ :=
  2-(1+Real.sqrt (1+4*q*(n-1)))/n

section
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E]
    [CharP E 2] [DecidableEq E]
local notation "q" => Fintype.card K
local notation "n" => Fintype.card E

theorem selection {r m : ℕ} (odd : Odd r) (card : n = q ^ r)
    (hm : 2 ≤ m) (σ : Fin m ↪ Kˣ) :
    ∃ F : ExactFamily (G := E × E) n m,
      (∀ i, F.factors i = graph (power (σ i : K))) ∧
      level F (support F)+2 = q ∧ level F (AMD.outside F) = m*(n-(q:ℝ))/(n+1-(m:ℝ)) ∧
      critical F = residual q m n ∧
      ∀ i, lower q n ≤ 2*(1-(best (F.factors i):ℝ)/n) := by
  let f := fun i => (power (σ i : K) : E → E)
  have p : ∀ i j, i ≠ j → ∀ x, Function.Bijective (fun y => f j (x+y)-f i y) := by
    intro i j h
    exact (graph_exact _ _).mp (gold_pair odd card
      (show (σ i : K) ≠ (σ j : K) from fun e => h (σ.injective (Units.ext e))))
  obtain ⟨F,h⟩ := graph_family f (by simp [f,power]) (by simp [CharTwo.neg_eq]) p
    Fintype.one_lt_card hm
  have small : (m:ℝ) < n+1 := by
    have a : m ≤ q := by
      simpa using Fintype.card_le_of_injective (fun i => (σ i : K))
        (fun i j e => σ.injective (Units.ext e))
    have b : (m:ℝ) ≤ n := by
      exact_mod_cast a.trans (Fintype.card_le_of_injective (algebraMap K E) (algebraMap K E).injective)
    linarith
  obtain ⟨a,b,_,c⟩ := constant_rows F q small (by
    intro i
    refine ⟨f i,h i,by simp [f,power],fun x hx => ?_⟩
    simp [f,frequency (σ i).ne_zero hx])
  refine ⟨F,h,a,b,?_,fun i => ?_⟩
  · rw [c,residual]
    ring
  rw [h]
  simpa [lower,f] using distance_bound (graph (power (E:=E) (σ i : K)))
    (by rw [graph_card]; exact Fintype.card_pos) q
    (graph_bound _ _ (fun _ ha x => (frequency (σ i).ne_zero ha x).le))
end
/-- The formulas are realized by an actual finite group at every odd degree. -/
theorem realize {k m r : ℕ} (hm : 2 ≤ m) (hq : m < 2^k) (hr : Odd r) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (_ : DecidableEq V)
      (F : ExactFamily (G := V) ((2^k)^r) m),
      critical F = residual (2^k) m ((2^k)^r) ∧
      ∀ i, lower (2^k) ((2^k)^r) ≤ 2*(1-(best (F.factors i):ℝ)/((2^k)^r)) := by
  classical
  have hk : k ≠ 0 := by intro e; rw [e,pow_zero] at hq; omega
  have : NeZero r := ⟨hr.pos.ne'⟩
  let K := GaloisField 2 k
  let E := FiniteField.Extension K 2 r
  let : Fintype K := Fintype.ofFinite K
  let : Fintype E := Fintype.ofFinite E
  have : CharP E 2 := charP_of_injective_algebraMap' K 2
  have a : Fintype.card K = 2^k := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 k hk
  have b : Fintype.card E = Fintype.card K ^ r := by
    simp only [Fintype.card_eq_nat_card]
    exact FiniteField.natCard_extension K 2 r
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=Kˣ)
    (by rw [Fintype.card_fin,Fintype.card_units,a]; omega)
  obtain ⟨F,_,_,_,c,d⟩ := selection hr b hm σ
  refine ⟨E × E, inferInstance, inferInstance, inferInstance, ?_⟩
  have e : (2^k)^r = Fintype.card E := by rw [b,a]
  have v : (2:ℝ)^k = Fintype.card K := by rw [a]; norm_cast
  have w : ((2:ℝ)^k)^r = Fintype.card E := by rw [b,a]; norm_cast
  rw [e,w,v]
  exact ⟨F,c,d⟩

/-- Scaling all three factors by n exhibits the finite limit. -/
theorem residual_limit (q m : ℝ) :
    Tendsto (residual q m) atTop (𝓝 (q-m)) := by
  let f := fun t : ℝ => (1-t)*(1-q*t)*((q-m)+q*t)/(1+t-m*t)
  have c : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have h := c.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have eq : f 0 = q-m := by simp [f]
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp only [Function.comp_apply,f,residual]
  have e : 1+n⁻¹-m*n⁻¹ = (n+1-m)/n := by field_simp
  rw [e,div_div_eq_mul_div]
  field_simp

theorem lower_limit (q : ℝ) : Tendsto (lower q) atTop (𝓝 2) := by
  let f := fun t : ℝ => 2-(t+Real.sqrt (t^2+4*q*(t-t^2)))
  have c : ContinuousAt f 0 := by unfold f; fun_prop
  have h := c.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have eq : f 0 = 2 := by simp [f]
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp only [Function.comp_apply,f,lower]
  have e : (n⁻¹)^2+4*q*(n⁻¹-(n⁻¹)^2) = (1+4*q*(n-1))/n^2 := by field_simp
  rw [e,Real.sqrt_div' _ (sq_nonneg n),Real.sqrt_sq hn.le,add_div,one_div]

/-- A single value of the error and minimum distance, with a witnessing family. -/
def attained (m n : ℕ) (e d : ℝ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Fintype V) (_ : DecidableEq V)
    (F : ExactFamily (G := V) n m),
    critical F = e ∧ IsLeast (Set.range fun i => 2*(1-(best (F.factors i):ℝ)/n)) d

private theorem attain_degree {k m r : ℕ} (hm : 2 ≤ m) (hq : m < 2^k) (hr : Odd r) :
    ∃ d : ℝ, attained m ((2^k)^r) (residual (2^k) m ((2^k)^r)) d ∧
      lower (2^k) ((2^k)^r) ≤ d ∧ d ≤ 2 := by
  obtain ⟨V,g,f,h,F,e,b⟩ := realize hm hq hr
  let D := fun i => 2*(1-(best (F.factors i):ℝ)/((2^k)^r))
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  refine ⟨D i,⟨V,g,f,h,F,e,?_⟩,b i,?_⟩
  · simp only [Nat.cast_pow,Nat.cast_ofNat]
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact mi j (Finset.mem_univ _)
  · dsimp [D]
    have : 0 ≤ (best (F.factors i):ℝ)/((2^k)^r) := by positivity
    linarith

theorem fixed_scale {k m : ℕ} (hm : 2 ≤ m) (hq : m < 2^k) :
    ∃ (N : ℕ → ℕ) (e d : ℕ → ℝ),
      (∀ j, attained m (N j) (e j) (d j)) ∧ Tendsto N atTop atTop ∧
      Tendsto e atTop (𝓝 ((2:ℝ)^k-m)) ∧ Tendsto d atTop (𝓝 2) := by
  let N := fun j : ℕ => ((2:ℕ)^k)^(2*(j+1)+1)
  have grow : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ)^k by omega)).comp
      (show Tendsto (fun j : ℕ => 2*(j+1)+1) atTop atTop from
        tendsto_atTop_mono (f := fun j : ℕ => j) (by intro j; omega) tendsto_id)
  have lim : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have A (j : ℕ) : ∃ d, attained m (N j) (residual (2^k) m (N j)) d ∧
      lower (2^k) (N j) ≤ d ∧ d ≤ 2 := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using
      attain_degree hm hq (show Odd (2*(j+1)+1) from ⟨j+1,rfl⟩)
  choose d hd using A
  exact ⟨N,fun j => residual (2^k) m (N j),d,fun j => (hd j).1,grow,
    (residual_limit _ _).comp lim,
    tendsto_of_tendsto_of_tendsto_of_le_of_le ((lower_limit _).comp lim) tendsto_const_nhds
      (fun j => (hd j).2.1) (fun j => (hd j).2.2)⟩

theorem every_fixed_size {m : ℕ} (hm : 2 ≤ m) :
    ∃ (c : ℝ) (N : ℕ → ℕ) (e d : ℕ → ℝ), 0 < c ∧
      (∀ j, attained m (N j) (e j) (d j)) ∧ Tendsto N atTop atTop ∧
      Tendsto e atTop (𝓝 c) ∧ Tendsto d atTop (𝓝 2) := by
  obtain ⟨N,e,d,h⟩ := fixed_scale hm (Nat.lt_two_pow_self (n := m))
  exact ⟨2^m-(m:ℝ),N,e,d,sub_pos.mpr (by exact_mod_cast Nat.lt_two_pow_self (n:=m)),h⟩

/-- The same sequence defeats every exponent strictly larger than two.
Here e j * m * (N j)^2 is the unnormalized sum of squared residuals. -/
theorem superquadratic {m : ℕ} (hm : 2 ≤ m) :
    ∃ (N : ℕ → ℕ) (e d : ℕ → ℝ), (∀ j, attained m (N j) (e j) (d j)) ∧
      Tendsto N atTop atTop ∧ Tendsto d atTop (𝓝 2) ∧ (∀ᶠ j in atTop, 1 < d j) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun j => e j * m * (N j:ℝ)^2 / (N j:ℝ)^(2+ε)) atTop (𝓝 0) := by
  obtain ⟨c,N,e,d,_,a,g,l,z⟩ := every_fixed_size hm
  refine ⟨N,e,d,a,g,z,z.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2)),?_⟩
  intro ε pos
  have t : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp g
  have u := (l.mul (tendsto_const_nhds (x := (m:ℝ)))).div_atTop ((tendsto_rpow_atTop pos).comp t)
  refine u.congr' ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with j hj
  simp only [Function.comp_apply,Real.rpow_add hj,Real.rpow_two]
  have v := Real.rpow_pos_of_pos hj ε
  field_simp

#print axioms superquadratic
#print axioms selection
#print axioms realize
#print axioms residual_limit
#print axioms lower_limit
#print axioms fixed_scale
#print axioms every_fixed_size
end EPDF.Gold
