import EPDF.DirectionTangents
namespace EPDF.Directions
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Y" => Polynomial.X
variable {f : K → K} {m : ℕ} {t : K}


lemma repeat_root {x : K} (h : 2 < (line f t x).card) :
    (Y-C t)^2 ∣ pencil f x := by
  have e : (line f t x).card=1+rootMultiplicity t (pencil f x) := count_line f t x
  exact (le_rootMultiplicity_iff (show pencil f x≠0 from (monic_prod_X_sub_C _ _).ne_zero)).mp (by omega)

lemma pencil_compare (b : Boundary f m) {x y a d : K}
    (l : 2 < (line f t x).card) (l' : 2 < (line f t y).card)
    (e : ∀ r : K, r≠a → r≠d → (pencil f x).eval r=(pencil f y).eval r) :
    pencil f x=pencil f y := by
  let Q := pencil f x-pencil f y
  have qp := b.mq
  have hm := b.hm
  have dc (x : K) : (pencil f x).natDegree=q-1 := by simp [pencil]
  have d1 (x : K) : (pencil f x).coeff (q-1)=1 := by
    rw [← dc x]
    exact (monic_prod_X_sub_C _ _).coeff_natDegree
  have qd : Q.natDegree ≤ q-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [show Q=_ from rfl,coeff_sub]
    by_cases w : i=q-1
    · rw [w,d1,d1,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (show (pencil f x).natDegree < i by rw [dc];omega),
        coeff_eq_zero_of_natDegree_lt (show (pencil f y).natDegree < i by rw [dc];omega),sub_self]
  obtain ⟨B,hB⟩ : (Y-C t)^2 ∣ Q := dvd_sub (repeat_root l) (repeat_root l')
  apply sub_eq_zero.mp
  change Q=0
  rw [hB]
  suffices B=0 by rw [this,mul_zero]
  by_contra n
  rw [hB,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) n,natDegree_pow,natDegree_X_sub_C] at qd
  apply n
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (((univ.erase a).erase d).erase t)
  · intro r hr
    obtain ⟨rt,u⟩ := mem_erase.mp hr
    obtain ⟨rd,v⟩ := mem_erase.mp u
    have z : Q.eval r=0 := by rw [show Q=_ from rfl,eval_sub,e r (mem_erase.mp v).1 rd,sub_self]
    rw [hB,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at z
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr rt))
  have j (S : Finset K) (z : K) : S.card ≤ (S.erase z).card+1 := by
    by_cases h : z ∈ S
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  have i := j ((univ.erase a).erase d) t
  have k := j (univ.erase a) d
  rw [card_erase_of_mem (mem_univ _),card_univ] at k
  omega

lemma mono_tangent (b : Boundary f m) (s : Small f)
    (na : ¬∀ x y, f (x+y)=f x+f y)
    (mono : ∀ t ∈ bad f, TypeAt f t 2) {x : K} (n : x≠0) :
    ∃ a, tang f x={a} := by
  have v : slow f x=∅ := eq_empty_iff_forall_notMem.mpr fun t h =>
    (mem_filter.mp h).2 (mono t (mem_filter.mp (mem_filter.mp h).1).1)
  have e : fast f x=tang f x :=
    filter_true_of_mem (fun t ht => mono t (mem_filter.mp ht).1)
  have h := fast_le b s na n
  have j := no_half_single b s (x:=x) (by rw [v,card_empty])
  rw [← e]
  exact card_eq_one.mp (by omega)

lemma off_axis (b : Boundary f m) (s : Small f)
    (na : ¬∀ x y, f (x+y)=f x+f y)
    (mono : ∀ t ∈ bad f, TypeAt f t 2) {x : K} (n : proj f t x ≠ 0) :
    (line f t x).card ≤ 2 := by
  by_contra! l
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ line f t x, y≠x := by
    by_contra! w
    have := card_le_card (show line f t x ⊆ {x} from fun z hz => mem_singleton.mpr (w z hz))
    rw [card_singleton] at this;omega
  have g := mem_line.mp hy
  have l' : 2 < (line f t y).card := by unfold line;rw [g];exact l
  obtain ⟨a,ax⟩ := mono_tangent b s na mono (x:=x) (fun r => n (by simp [r,proj,b.zero]))
  obtain ⟨d,dy⟩ := mono_tangent b s na mono (x:=y) (fun r => n (by rw [← g];simp [r,proj,b.zero]))
  have pe := pencil_compare b (a:=a) (d:=d) l l' (by
    intro r ra rd
    by_cases h : r ∈ good f
    · rw [good_pencil h,good_pencil h]
    have w := mem_compl.mpr h
    have u : x ∉ singles f r := fun j => ra (mem_singleton.mp (ax ▸
      (show r ∈ tang f x from mem_filter.mpr ⟨w,j⟩)))
    have v : y ∉ singles f r := fun j => rd (mem_singleton.mp (dy ▸
      (show r ∈ tang f y from mem_filter.mpr ⟨w,j⟩)))
    rw [pencil_value (mono r w),pencil_value (mono r w),if_neg u,if_neg v])
  obtain ⟨ha,sx⟩ := mem_filter.mp (show a ∈ tang f x by simp [ax])
  have sy : y ∈ singles f a := by
    rw [mem_singles]
    have w := mem_singles.mp sx
    unfold line fibre at w ⊢
    rw [count_line,← pe,← count_line];exact w
  obtain ⟨u,h⟩ := centroid b ha (mono a ha)
  have v := (axis (u:=u) h sx (fun r => n (by simp [r,proj,b.zero]))).2
  unfold proj at g n
  rw [v y sy,v x sx] at g
  have j : t=a-u⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (t-(a-u⁻¹))*(y-x)=0 by linear_combination g)).resolve_right (sub_ne_zero.mpr ne))
  exact n (by rw [j,v x sx,sub_self])


lemma line_sum (f : K → K) (x : K) : ∑ t ∈ bad f, ((line f t x).card-1)=q-1 := by
  have u : ∑ t, ((line f t x).card-1)=q-1 := by
    simp only [line,fibre,count_line,pencil,mult,Nat.add_sub_cancel_left]
    have e := sum_card_fiberwise_eq_card_filter (univ.erase x) univ (slope f x)
    simpa [eq_comm] using e
  rw [← u]
  apply sum_subset (subset_univ _)
  intro t _ n
  rw [good_one (notMem_compl.mp n : t ∈ good f),Nat.sub_self]

lemma other_exists (b : Boundary f m) (s : Small f)
    (na : ¬∀ x y, f (x+y)=f x+f y) :
    ∃ t ∈ bad f, ¬TypeAt f t 2 := by
  by_contra! mono
  let a := f 1
  have g : proj f a 1=0 := by simp [proj,a]
  have za : proj f a 0=0 := by simp [proj,b.zero]
  have ha : a ∈ bad f := mem_compl.mpr (fun h => one_ne_zero ((mem_filter.mp h).2 (g.trans za.symm)))
  have ca : (line f a 1).card=width f a := by unfold width line fibre;rw [g,za]
  obtain ⟨d,hd⟩ := mono_tangent b s na mono (x:=1) one_ne_zero
  obtain ⟨u,w⟩ := mem_filter.mp (show d ∈ tang f 1 by simp [hd])
  have cd := mem_singles.mp w
  have da : d≠a := by
    intro ne
    subst d
    have sub : ({0,1} : Finset K) ⊆ line f a 1 := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact mem_line.mpr (za.trans g.symm)
      exact own _ _ _
    have := card_le_card sub
    simp [cd] at this
  have v := line_sum f 1
  have de := mem_erase.mpr ⟨da,u⟩
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ de,ca,cd] at v
  have h : ∑ t ∈ ((bad f).erase a).erase d, ((line f t 1).card-1) ≤
      ∑ _ ∈ ((bad f).erase a).erase d, 1 := by
    apply sum_le_sum
    intro r hr
    have n := (mem_erase.mp (mem_erase.mp hr).2).1
    have := off_axis b s na mono (t:=r) (x:=1) (by simpa [proj,sub_eq_zero] using n)
    omega
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem de,card_erase_of_mem ha,b.eq] at h
  have := b.mq
  have := b.hm
  have := s a
  omega

end
end EPDF.Directions
