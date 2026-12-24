import TilingGap
import EPDF.Averages
import EPDF.Sharpness
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Attainment of the repair curve on a dense set without subgroup partners. -/
namespace EPDF.Equality
open Finset
abbrev V (k : ℕ) := ZMod 2 × (Fin k → ZMod 2)
abbrev G (k : ℕ) := ZMod 9 × V k × V k
variable {k : ℕ}

def C : Finset (ZMod 9) := {0,3,6}
def R : Finset (ZMod 9) := {0,1,-1}
def plane (k : ℕ) : Finset (V k) := {1} ×ˢ univ
def bit (P : Finset (V k)) (x : V k) : V k := if x ∈ P then (1,0) else 0
def T (P : Finset (V k)) : Finset (G k) :=
  C ×ˢ (univ.image fun x => (x, bit P x))
def B (k : ℕ) : Finset (G k) := R ×ˢ ({0} ×ˢ univ)
def K (k : ℕ) : Finset (G k) := C ×ˢ (univ ×ˢ {0})
def q (k : ℕ) := Fintype.card (V k)

lemma q_eq (k : ℕ) : q k = 2 * 2^k := by simp [q,V,ZMod.card]
lemma plane_card (k : ℕ) : (plane k).card = 2^k := by simp [plane, ZMod.card]
lemma negV (x : V k) : -x = x := by
  have a : ∀ b : ZMod 2, -b = b := by decide
  exact Prod.ext (a x.1) (funext fun i => a (x.2 i))

@[simp] lemma memT (P : Finset (V k)) (g : G k) :
    g ∈ T P ↔ g.1 ∈ C ∧ bit P g.2.1 = g.2.2 := by
  rcases g with ⟨a,x,y⟩
  simp [T]
@[simp] lemma memB (g : G k) : g ∈ B k ↔ g.1 ∈ R ∧ g.2.1 = 0 := by rw [B,mem_product,mem_product,mem_singleton]; simp
@[simp] lemma memK (g : G k) : g ∈ K k ↔ g.1 ∈ C ∧ g.2.2 = 0 := by rw [K,mem_product,mem_product,mem_singleton]; simp
lemma sizeT (P : Finset (V k)) : (T P).card = 3 * q k := by
  rw [T,card_product,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]
  rw [show C.card = 3 by decide]; rfl
lemma sizeK (k : ℕ) : (K k).card = 3 * q k := by
  simp [K, show C.card = 3 by decide, q]
lemma sizeB (k : ℕ) : (B k).card = 3 * q k := by
  simp [B, show R.card = 3 by decide, q]
lemma sizeG (k : ℕ) : Fintype.card (G k) = (3*q k)*(3*q k) := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
  change 9 * (q k * q k) = _
  ring

lemma bit_zero {P : Finset (V k)} (hp : P ⊆ plane k) : bit P 0 = 0 :=
  if_neg (fun h => by have := hp h; simp [plane] at this)

lemma disjoint (P : Finset (V k)) : supportDisjoint (T P : Set (G k)) (B k) := by
  rintro g ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,eq⟩
  obtain ⟨cx,fx⟩ := (memT P x).mp hx
  obtain ⟨cy,fy⟩ := (memT P y).mp hy
  obtain ⟨ra,za⟩ := (memB a).mp ha
  obtain ⟨rb,zb⟩ := (memB b).mp hb
  have h : ∀ i ∈ C, ∀ j ∈ C, ∀ u ∈ R, ∀ v ∈ R, v-u=j-i → j=i := by decide
  have e := h _ cx _ cy _ ra _ rb (congrArg Prod.fst eq)
  have xy : y.2.1 = x.2.1 := by
    apply sub_eq_zero.mp
    simpa [za,zb] using (congrArg (fun p : G k => p.2.1) eq).symm
  exact sub_eq_zero.mpr (Prod.ext e (Prod.ext xy (by rw [← fy, ← fx, xy])))

def family (P : Finset (V k)) (hp : P ⊆ plane k) :
    ExactFamily (G := G k) (3*q k) 2 where
  factors i := if i=0 then T P else B k
  size i := by split; exact sizeT P; exact sizeB k
  zero_mem i := by
    split
    · exact (memT _ _).mpr ⟨by change (0 : ZMod 9) ∈ C; decide, bit_zero hp⟩
    · exact (memB _).mpr ⟨by change (0 : ZMod 9) ∈ R; decide,rfl⟩
  symm := by
    intro i x hx
    split_ifs at *
    · obtain ⟨a,b⟩ := (memT P x).mp hx
      exact (memT _ _).mpr ⟨(by decide : ∀ z ∈ C, -z ∈ C) _ a, by simpa [negV] using b⟩
    · obtain ⟨a,b⟩ := (memB x).mp hx
      exact (memB _).mpr ⟨(by decide : ∀ z ∈ R, -z ∈ R) _ a, by simp [b]⟩
  pair_exact := by
    intro i j hij
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact (exact_iff_disjoint _ _ (by rw [sizeT,sizeB,sizeG])).mpr (disjoint P)
    · exact (exact_iff_disjoint _ _ (by rw [sizeB,sizeT,sizeG])).mpr fun g a b => disjoint P g b a
    · exact (hij (Fin.ext (by omega))).elim
  group_size := sizeG k
  nontrivial_n := by
    rw [q_eq]
    have : 0 < 2^k := by positivity
    omega
  nontrivial_m := by decide


lemma no_partner {P : Finset (V k)} (hp : P ⊆ plane k) (H : AddSubgroup (G k)) :
    ¬ exactDifference (T P : Set (G k)) H := by
  classical
  intro ex
  let := Fintype.ofFinite H
  have sz := size_exact (T P) (Set.toFinset (H : Set (G k))) (by simpa using ex)
  rw [sizeT,sizeG,Set.toFinset_card] at sz
  have eq : Fintype.card H = 3 * q k :=
    Nat.eq_of_mul_eq_mul_left (by rw [q_eq]; positivity) sz
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card (G := H) 3 (by rw [eq]; simp)
  have z3 : (3:ℕ) • z = 0 := hz ▸ addOrderOf_nsmul_eq_zero z
  have z3' : (3:ℕ) • (z.val : G k) = 0 := congrArg Subtype.val z3
  have fst : z.val.1 ∈ C := by
    apply (by decide : ∀ a : ZMod 9, (3:ℕ) • a = 0 → a ∈ C)
    exact congrArg Prod.fst z3'
  have kill (x : V k) (h : (3:ℕ) • x = 0) : x = 0 := by
    have e : x+x=0 := by simpa [negV] using neg_add_cancel x
    rw [show (3:ℕ)=2+1 by decide,add_smul,one_smul,two_smul,e,zero_add] at h
    exact h
  have x0 := kill z.val.2.1 (congrArg (fun p : G k => p.2.1) z3')
  have y0 := kill z.val.2.2 (congrArg (fun p : G k => p.2.2) z3')
  have tz : z.val ∈ T P := (memT _ _).mpr ⟨fst, by rw [x0,y0,bit_zero hp]⟩
  have t0 : 0 ∈ T P := (memT _ _).mpr ⟨by change (0:ZMod 9) ∈ C; decide, bit_zero hp⟩
  have zv := exact_implies_supportDisjoint ex z.val
    ⟨0,t0,_,tz,sub_zero _⟩ ⟨0,H.zero_mem,_,z.property,sub_zero _⟩
  have zz : z = 0 := Subtype.ext zv
  simp [zz] at hz

def w (P : Finset (V k)) (x : V k) : ℝ := if x ∈ P then 1 else 0

lemma fail_poly {P : Finset (V k)} (hp : P ⊆ plane k) (x y : V k) :
    (if bit P (y-x) = bit P y - bit P x then (0:ℝ) else 1) =
      w P x + w P y + w P (y-x) - 2*(w P x*w P y + w P x*w P (y-x) + w P y*w P (y-x)) := by
  have tri (hx : x ∈ P) (hy : y ∈ P) (hz : y-x ∈ P) : False := by
    have e (z : V k) (h : z ∈ P) : z.1 = 1 := mem_singleton.mp (mem_product.mp (hp h)).1
    have eq := e _ hz
    simp [e _ hx, e _ hy] at eq
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> by_cases hz : y-x ∈ P
  · exact (tri hx hy hz).elim
  all_goals norm_num [bit,w,hx,hy,hz,negV, Prod.ext_iff] <;> decide

lemma loss_formula {P : Finset (V k)} (hp : P ⊆ plane k) :
    (loss (T P) : ℝ) = 9 * (3 * P.card * (q k : ℝ) - 6 * (P.card : ℝ)^2) := by
  have total : ∑ x, w P x = (P.card : ℝ) := by simp [w]
  have r (x : V k) : ∑ y, w P (y-x) = (P.card : ℝ) :=
    (Equiv.sum_comp (Equiv.subRight x) (w P)).trans total
  have l (y : V k) : ∑ x, w P (y-x) = (P.card : ℝ) :=
    (Equiv.sum_comp (Equiv.subLeft y) (w P)).trans total
  have mix : ∑ x, ∑ y, w P y * w P (y-x) = (P.card : ℝ)^2 := by
    rw [sum_comm]
    simp_rw [← mul_sum,l,← sum_mul,total,sq]
  have core : (∑ x, ∑ y, if bit P (y-x) = bit P y - bit P x then (0:ℝ) else 1) =
      3 * P.card * (q k : ℝ) - 6 * (P.card : ℝ)^2 := by
    simp_rw [fail_poly hp,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_add_distrib]
    rw [mix]
    simp [sum_const, nsmul_eq_mul,← mul_sum,← sum_mul,total,r,q]
    ring
  have closed : ∀ a ∈ C, ∀ b ∈ C, b-a ∈ C := by decide
  have cnt (a b : ZMod 9) (ha : a ∈ C) (hb : b ∈ C) (x y : V k) :
      (if (b,y,bit P y) - (a,x,bit P x) ∉ T P then (1:ℝ) else 0) =
      (if bit P (y-x) = bit P y - bit P x then (0:ℝ) else 1) := by
    simp [closed _ ha _ hb]
  rw [loss_eq,card_filter]
  push_cast
  rw [sum_product]
  change (∑ p ∈ C ×ˢ (univ.image fun x => (x, bit P x)),
    ∑ z ∈ C ×ˢ (univ.image fun x => (x, bit P x)), if z-p ∉ T P then (1:ℝ) else 0) = _
  have inj : Function.Injective (fun x => (x,bit P x)) := fun _ _ h => congrArg Prod.fst h
  simp_rw [sum_product, sum_image inj.injOn]
  trans ∑ _a ∈ C, ∑ _b ∈ C, ∑ x, ∑ y, if bit P (y-x) = bit P y - bit P x then (0:ℝ) else 1
  · refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b hb => sum_congr rfl fun x _ => sum_congr rfl fun y _ => cnt a b ha hb x y
  · simp [core,show C.card = 3 by decide]
    ring

lemma holes (P : Finset (V k)) : (T P \ K k).card = 3 * P.card := by
  have h : T P \ K k = C ×ˢ (P.image fun x => (x,bit P x)) := by
    ext ⟨a,x,y⟩
    rw [mem_sdiff, memT,memK,mem_product,mem_image]
    simp only [Prod.mk.injEq]
    have ne : ((1,0) : V k) ≠ 0 := by simp [Prod.ext_iff]
    by_cases hx : x ∈ P <;> simp [hx,bit] <;> grind
  rw [h,card_product,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    show C.card = 3 by decide]

lemma recover {P : Finset (V k)} (hp : P ⊆ plane k)
    (lt : 6*P.card < q k) (small : 9*loss (T P) < 2*(3*q k)^2) :
    high (T P) = K k := by
  have size : (high (T P)).card = 3*q k := by
    simpa [family] using (TilingGap.size (family P hp) 0 (by simpa [family] using small)).1
  apply eq_of_subset_of_card_le _ (by rw [size,sizeK])
  intro g hg
  by_contra h
  have hc : diffClosed (K k : Set (G k)) := by
    intro x hx y hy
    obtain ⟨a,b⟩ := (memK x).mp hx
    obtain ⟨c,d⟩ := (memK y).mp hy
    exact (memK _).mpr ⟨(by decide : ∀ i ∈ C, ∀ j ∈ C, i-j ∈ C) _ a _ c,by simp [b,d]⟩
  have zero : diffCount (K k) (K k) g = 0 := by
    by_contra! u
    obtain ⟨x,hx,y,hy,eq⟩ := count_pos.mp (Nat.pos_of_ne_zero u)
    exact h (eq ▸ hc y hy x hx)
  have b := compare_count (T P) (K k) g
  rw [zero,holes] at b
  have c := (mem_filter.mp hg).2
  rw [sizeT] at c
  omega

noncomputable def rate (k t : ℕ) : ℝ := t / (q k : ℝ)
def defect (u : ℝ) := 3*u*(1-2*u)
noncomputable def bound (d : ℝ) := (1 - Real.sqrt (1-8*d/3))/2

lemma loss_rate {P : Finset (V k)} (hp : P ⊆ plane k) :
    (loss (T P) : ℝ) / ((3*q k : ℕ) : ℝ)^2 = defect (rate k P.card) := by
  have h : 0 < (q k : ℝ) := by rw [q_eq]; positivity
  rw [loss_formula hp]
  unfold defect rate
  push_cast
  field_simp
  ring

lemma inverse {u : ℝ} (h : u < 1/6) : bound (defect u) = 2*u := by
  unfold bound defect
  rw [show 1-8*(3*u*(1-2*u))/3 = (1-4*u)^2 by ring, Real.sqrt_sq (by linarith)]
  ring


/-- The repair curve is attained at the unique nearest subgroup, even though
no subgroup is a tiling partner of this factor. -/
def Realizes (A : Finset (G k)) (d : ℝ) : Prop :=
    let n := 3*q k
    (∀ H : AddSubgroup (G k), ¬ exactDifference (A : Set (G k)) H) ∧
    (loss A : ℝ)/(n:ℝ)^2 = d ∧
    diffClosed (high A : Set (G k)) ∧ (high A).card = n ∧
    (∀ J : Finset (G k), diffClosed (J : Set (G k)) → J.card = n →
      (A \ J).card ≤ (A \ high A).card → high A = J) ∧
    2 * ((A \ high A).card : ℝ) / n = bound d ∧
    2 * (1 - (Critical.best A : ℝ) / n) = bound d

/-- Require an actual tiling pair as well as the numerical equality. -/
def Attained (d : ℝ) : Prop :=
  ∃ (k : ℕ) (F : ExactFamily (G := G k) (3*q k) 2), Realizes (F.factors 0) d

/-- Every allowed choice of points in the affine hyperplane works. -/
theorem equality_for_subset {P : Finset (V k)} (hp : P ⊆ plane k)
    (lt : rate k P.card < 1/6) (sm : defect (rate k P.card) < 2/9) :
    Realizes (T P) (defect (rate k P.card)) := by
  have qp : (0:ℝ) < q k := by rw [q_eq]; positivity
  have six : 6*P.card < q k := by
    unfold rate at lt
    rw [div_lt_iff₀ qp] at lt
    exact_mod_cast (show 6*(P.card:ℝ)<q k by linarith)
  have small : 9 * loss (T P) < 2*(3*q k)^2 := by
    rw [← loss_rate hp,div_lt_div_iff₀ (by rw [q_eq]; positivity) (by norm_num)] at sm
    exact_mod_cast (show 9*(loss (T P):ℝ)<2*((3*q k:ℕ):ℝ)^2 by linarith)
  have e : (family P hp).factors 0 = T P := by simp [family]
  have rep := TilingGap.repair (family P hp) 0 (by simpa [e] using small)
  rw [e] at rep
  unfold Realizes
  dsimp only
  refine ⟨no_partner hp,loss_rate hp,rep.2.1,rep.2.2.1,rep.2.2.2.1,?_⟩
  classical
  have highCard := rep.2.2.1
  have cand : high (T P) ∈ Critical.candidates (T P) :=
    mem_filter.mpr ⟨mem_univ _, highCard.trans (sizeT P).symm, rep.2.1⟩
  have best : Critical.best (T P) = (T P ∩ high (T P)).card := by
    refine le_antisymm (Finset.sup_le ?_) (le_sup (f := fun H => (T P ∩ H).card) cand)
    intro J hJ
    obtain ⟨szJ,closed⟩ := (mem_filter.mp hJ).2
    by_contra! larger
    have c := card_sdiff_add_card_inter (T P) J
    have c' := card_sdiff_add_card_inter (T P) (high (T P))
    have eqJ := rep.2.2.2.1 J closed (szJ.trans (sizeT P)) (by omega)
    rw [eqJ] at larger
    exact (lt_irrefl _ larger)
  have out : 2 * (((T P \ high (T P)).card) : ℝ) / ((3*q k : ℕ):ℝ) =
      bound (defect (rate k P.card)) := by
    rw [recover hp six small,holes,inverse lt]
    unfold rate
    push_cast
    field_simp
  refine ⟨out,?_⟩
  rw [best, ← out]
  have card := card_sdiff_add_card_inter (T P) (high (T P))
  rw [sizeT] at card
  have sum : ((T P \ high (T P)).card : ℝ) + (T P ∩ high (T P)).card = ((3*q k:ℕ):ℝ) :=
    by exact_mod_cast card
  have np : 0 < ((3*q k:ℕ):ℝ) := by rw [q_eq]; positivity
  field_simp
  linarith

theorem equality_at (k t : ℕ) (lt : rate k t < 1/6)
    (sm : defect (rate k t) < 2/9) : Attained (defect (rate k t)) := by
  have qp : (0:ℝ) < q k := by rw [q_eq]; positivity
  have six : 6*t < q k := by
    unfold rate at lt
    rw [div_lt_iff₀ qp] at lt
    exact_mod_cast (show 6*(t:ℝ)<q k by linarith)
  obtain ⟨P,hp,sz⟩ := exists_subset_card_eq
    (show t ≤ (plane k).card by rw [plane_card]; rw [q_eq] at six; omega)
  subst t
  refine ⟨k, family P hp, ?_⟩
  rw [show (family P hp).factors 0 = T P by simp [family]]
  exact equality_for_subset hp lt sm

lemma preimage {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 2/9) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1/6 ∧ defect u = x := by
  let y := Real.sqrt (1 - 8*x/3)
  have hy : y^2 = 1 - 8*x/3 := Real.sq_sqrt (by linarith)
  have pos : 0 ≤ y := Real.sqrt_nonneg _
  have h : 1/3 < y := by nlinarith
  have h' : y ≤ 1 := by nlinarith
  refine ⟨(1-y)/4,by linarith,by linarith,?_⟩
  unfold defect
  nlinarith

lemma strict {u v : ℝ} (_hu : u < 1/6) (hv : v < 1/6) (h : u < v) :
    defect u < defect v := by
  unfold defect
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-2*(v+u) by linarith)]

lemma dyadic {u v : ℝ} (lo : 0 ≤ u) (h : u < v) :
    ∃ k t : ℕ, u < rate k t ∧ rate k t < v := by
  have pos := sub_pos.mpr h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(v-u)) (show (1:ℝ)<2 by norm_num)
  have qp : (0:ℝ) < q k := by rw [q_eq]; positivity
  have sub : 1 < (q k:ℝ)*(v-u) := by
    apply (div_lt_iff₀ pos).mp
    rw [q_eq]
    push_cast
    linarith [show (0:ℝ) < 2^k by positivity]
  refine ⟨k,⌊u*(q k:ℝ)⌋₊+1,?_⟩
  unfold rate
  rw [lt_div_iff₀ qp, div_lt_iff₀ qp]
  push_cast
  exact ⟨Nat.lt_floor_add_one _, by nlinarith [Nat.floor_le (mul_nonneg lo qp.le)]⟩

/-- Every open subinterval of (0, 2/9) contains an attained value. -/
theorem dense_equality {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2/9) :
    ∃ d, a < d ∧ d < b ∧ Attained d := by
  obtain ⟨u,hu,lu,eu⟩ := preimage ha (hab.le.trans hb)
  obtain ⟨v,_,lv,ev⟩ := preimage (ha.trans hab.le) hb
  have uv : u < v := by
    rcases lt_trichotomy u v with h|h|h
    · exact h
    · rw [h] at eu; linarith
    · linarith [strict lv lu h]
  obtain ⟨k,t,h1,h2⟩ := dyadic hu uv
  have lt := h2.trans lv
  have upper := (strict lt lv h2).trans_eq ev
  exact ⟨_,eu ▸ strict lu lt h1,upper,equality_at k t lt (upper.trans_le hb)⟩

#print axioms no_partner
#print axioms loss_formula
#print axioms recover
#print axioms equality_for_subset
#print axioms equality_at
#print axioms dense_equality
end EPDF.Equality
