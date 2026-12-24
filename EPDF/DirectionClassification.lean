import EPDF.DirectionFive
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}

omit [Fintype K] in
lemma rational_zeros (S T : Finset K) (d : K) (n : d ∉ S) (ds : S.card=3)
    (r : ∀ t ∈ T, t ∉ S ∧ ∑ v ∈ S, (d-v)/(t-v)=0) : T.card ≤ 2 := by
  let L (v : K) := ∏ w ∈ S.erase v, (Y-C w)
  let A := ∑ v ∈ S, C (d-v)*L v
  have h : A.natDegree ≤ 2 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simp [L,card_erase_of_mem hi,ds])
  by_contra! big
  have z : A=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _ (h.trans_lt big)
    intro t ht
    obtain ⟨w,u⟩ := r t ht
    rw [show A=_ from rfl,eval_finsetSum,← mul_zero (∏ j ∈ S, (t-j)),← u,mul_sum]
    apply sum_congr rfl
    intro v hv
    have nv : t≠v := fun e => w (e.symm ▸ hv)
    rw [← mul_prod_erase _ _ hv,eval_mul,eval_C,show L v=_ from rfl,eval_prod]
    simp only [eval_sub,eval_X,eval_C]
    field_simp
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have nz : (L v).eval v≠0 := by
    rw [show L v=_ from rfl,eval_prod]
    exact prod_ne_zero_iff.mpr fun w hw => by
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (mem_erase.mp hw).1.symm
  have e := congrArg (eval v) z
  rw [show A=_ from rfl,eval_finsetSum,sum_eq_single_of_mem v hv,eval_mul,eval_C,eval_zero] at e
  · exact mul_ne_zero (sub_ne_zero.mpr (show d≠v from fun a => n (a.symm ▸ hv))) nz e
  intro w _ ne
  rw [eval_mul,show L w=_ from rfl,eval_prod,prod_eq_zero (mem_erase.mpr ⟨ne.symm,hv⟩)
    (by simp),mul_zero]

theorem large_line (b : Boundary f m) (na : ¬∀ x y, f (x+y)=f x+f y) :
    ∃ a, q+3 < 4*width f a := by
  by_contra! s
  obtain ⟨t,ht,h⟩ := other_exists b s na
  have five := (slow_info b s ht h).2.2.1
  obtain ⟨x,n,v⟩ := has_fast b s
  have l := fast_le b s na n
  have u := (five_many b s five x l).2 (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (slow f x).card by omega)
  have d := (triple b s na n hi).1
  have j := rational_zeros _ (slow f x) (f x/x) (notMem_erase _ _) d
    (fun _ g => (triple b s na n g).2)
  omega

lemma forced_nonadd (b : Boundary f m) : ¬∀ x y, f (x+y)=f x+f y := by
  intro add
  let t := f 1
  have ht : t ∈ bad f := mem_compl.mpr (fun e => one_ne_zero ((mem_filter.mp e).2
    (show proj f t 1=proj f t 0 by simp [proj,b.zero,t])))
  obtain ⟨c,a⟩ := exists_type b ht
  have v : (∑ _r ∈ vals f t, 2) ≤ ∑ r ∈ vals f t, (fibre f t r).card := by
    apply sum_le_sum
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    have h : ({x,x+1} : Finset K) ⊆ fibre f t (proj f t x) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> simp [proj,t,add,mul_add]
    have := card_le_card h
    simpa using this
  rw [sum_const,smul_eq_mul,count_vals b ht a,total] at v
  have := b.mq
  omega

theorem classification (f : K → K) (z : f 0=0) (sym : ∀ x, f (-x) = -f x) :
    2*(bad f).card=q+3 ↔ q%4=1 ∧ Standard f := by
  refine ⟨fun eq => ?_,fun h => standard_count f h.2 h.1⟩
  have parity' := parity f sym eq
  have := Fintype.one_lt_card (α:=K)
  have b : Boundary f ((q+1)/2) := ⟨z,sym,by omega,by omega,by omega⟩
  have na := forced_nonadd b
  exact ⟨parity',(secant_iff f z sym na eq).mpr (large_line b na)⟩

variable [DecidableEq K]
theorem family_iff (F : ExactFamily (G:=K × K) (Fintype.card K) m)
    (i : Fin m) (f : K → K) (g : withLines F i f) (odd : Odd q)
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
    exact ⟨u,((classification f z sym).mp b).2,mx⟩
  rintro ⟨u,s,c⟩
  have := standard_count f s u
  have := partition f
  omega

end
end EPDF.Directions
