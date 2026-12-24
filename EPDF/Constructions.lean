import EPDF.Intersection
import EPDF.Periods

namespace EPDF
open Finset Critical
section Gold
variable {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E]
    [CharP E 2] [DecidableEq K] [DecidableEq E]
local notation "q" => Fintype.card K
local notation "n" => Fintype.card E

theorem gold {d : ℕ} (odd : Odd d) (hd : 3 ≤ d) (card : n = q ^ d) (hq : 4 ≤ q) :
    ∃ F : ExactFamily (G := E × E) n (q-1),
      (∀ s : Kˣ, ∃ i, F.factors i = graph (Gold.power (s:K))) ∧
      IsEPDF F ((q-2)*(q-3)) ((q-1)*(q-2)) ∧
      level F (support F)+2=q ∧ level F (AMD.outside F)=(q-1:ℝ)*(n-q)/(n-q+2:ℝ) ∧
      leak F=(n-1:ℝ)*(n-q)/n^2 ∧ critical F=(n-1:ℝ)*((n:ℝ)^2-(q:ℝ)^2)/(n^2*(n-q+2:ℝ)) ∧
      ∀ i, AddSubgroup.closure (F.factors i : Set (E × E)) = ⊤ ∧
      2-(1+Real.sqrt (1+4*q*(n-1:ℝ)))/n ≤ 2*(1-(best (F.factors i):ℝ)/n) := by
  obtain ⟨F,t,s,e⟩ := Gold.family_full odd card hq
  obtain ⟨a,b,l,c⟩ := Gold.statistics F s
  have large : q<n := by
    rw [card]
    simpa only [pow_one] using (pow_lt_pow_right₀ (show 1 < q by omega) (show 1 < d by omega))
  refine ⟨F,t,e,a,b,l,c,fun i => ?_⟩
  obtain ⟨r,hr,h⟩ := s i
  rw [h]
  refine ⟨Gold.generates odd card large hr,?_⟩
  simpa using distance_bound (graph (Gold.power (E:=E) r)) (by rw [graph_card]; exact Fintype.card_pos) q
    (graph_bound _ _ (fun _ ha x => (Gold.frequency hr ha x).le))

omit [DecidableEq K] in
theorem gold_extension {m : ℕ} (F : ExactFamily (G := E × E) n m) (hq : 3 ≤ q)
    (A : Finset (Fin m)) (size : A.card = q-1) (more : q ≤ m)
    (old : ∀ i ∈ A, ∃ s : K, s ≠ 0 ∧ F.factors i = graph (Gold.power s))
    (extra : ∀ i ∉ A, q-1 ≤ (periods F i).card) :
    (q-1:ℝ)*(n-1:ℝ)/(q*n:ℝ)*(1-(q:ℝ)/n)^2 ≤ critical F := by
  apply extension_bound F hq A size more _ extra
  intro i hi g hg
  obtain ⟨s,hs,e⟩ := old i hi
  obtain ⟨x,y⟩ := g
  rw [blocks,e,mem_erase,mem_graph] at hg
  have eq : Gold.power s x = y := hg.2
  subst y
  have hx : x ≠ 0 := fun h => hg.1 (by simp [h,Gold.power])
  rw [D,e]
  simpa [freq,Gold.power] using Gold.frequency hs hx 0
end Gold

section PcN
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [DecidableEq K]
local notation "n" => Fintype.card K

theorem pcn (k : ℕ) (card : n=3^(2*k+1)) :
    ∃ F : ExactFamily (G := K × K) n 2,
      F.factors 0 = graph (fun x => x^5) ∧ F.factors 1 = graph (fun x => -(x^5)) ∧
      IsEPDF F 0 2 ∧ level F (support F) = 1 ∧
      level F (AMD.outside F) = 2*(n-3:ℝ)/(n-1:ℝ) ∧
      critical F = 1-9/(n:ℝ)^2 ∧ ∀ i, energy (F.factors i)+3*n = 4*n^2 ∧
      2-(1+Real.sqrt (16*n-15:ℝ))/n ≤ 2*(1-(best (F.factors i):ℝ)/n) := by
  obtain ⟨F,e,h,p⟩ := pcn_family k card
  have ns := pcn_nonsquare k card
  obtain ⟨a,b,c⟩ := Quintic.statistics ns F e h
  refine ⟨F,e,h,p,a,b,c,fun i => ?_⟩
  have eq : ∃ f : K → K, F.factors i = graph f ∧ ∀ a x, freq f a x = freq (fun z => z^5) a x := by
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact ⟨_,e,fun _ _ => rfl⟩
    refine ⟨_,h,fun a x => ?_⟩
    simp only [freq,graph_counts,show ∀ y z : K, -y - -z = -(y-z) by intros; abel,neg_inj]
  obtain ⟨f,hf,t⟩ := eq
  rw [hf]
  constructor
  · have r (a) (ha : a ∈ univ.erase (0:K)) : ∑ x, freq f a x = n*3 := by
      simp_rw [t]; exact (Quintic.rows ns (mem_erase.mp ha).1).2
    rw [row_energy,sum_congr rfl r,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
    have pos : 1 ≤ n := Fintype.card_pos
    rw [Nat.sub_mul,add_assoc,show 3*n=1*(n*3) by ring,Nat.sub_add_cancel (Nat.mul_le_mul_right _ pos)]
    ring
  have d := distance_bound (graph f) (by rw [graph_card]; exact Fintype.card_pos) 4 (graph_bound f 4 (fun a ha x => by
    rw [t]; exact Quintic.cap ns a ha x))
  rw [graph_card] at d
  push_cast at d
  rwa [show 16*n-15=(1:ℝ)+4*4*(n-1:ℝ) by ring]
end PcN
end EPDF
