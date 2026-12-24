import EPDF.LeastSquares
namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

def periods (i : Fin m) := (blocks F i).filter fun g => D F i g = n

theorem period_iff (i : Fin m) (g : G) :
    g ∈ periods F i ↔ g ≠ 0 ∧ ∀ x ∈ F.factors i, g+x ∈ F.factors i := by
  have t : D F i g = n ↔ ∀ x ∈ F.factors i, g+x ∈ F.factors i := by
    rw [D,count_sum,← card_filter]
    simpa only [F.size] using (card_filter_eq_iff (s:=F.factors i) (p:=fun x => g+x ∈ F.factors i))
  simp only [periods,mem_filter,t,blocks,mem_erase]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by simpa using h.2 0 (F.zero_mem i)⟩,h.2⟩⟩

noncomputable def part (a : ℝ) (i : Fin m) := ∑ g ∈ blocks F i, ((D F i g:ℝ)-a)^2
theorem parts (a b : ℝ) : ∑ i, part F a i ≤ cost F a b := by
  have t : ∑ i, part F a i = ∑ g ∈ support F, R F a b g ^ 2 := by
    rw [support,sum_biUnion (block_disjoint F)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun g hg => ?_
    obtain ⟨ne,hg⟩ := mem_erase.mp hg
    obtain ⟨e,s⟩ := isolated F ne (i:=i) (count_pos.mpr ⟨0,F.zero_mem i,g,hg,sub_zero _⟩)
    rw [R,if_neg ne,e,if_pos (s.mpr hg)]
  rw [t]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem period_part (a : ℝ) (i : Fin m) :
    (periods F i).card*((n:ℝ)-a)^2 ≤ part F a i := by
  have t (g) (hg : g ∈ periods F i) : ((D F i g:ℝ)-a)^2 = ((n:ℝ)-a)^2 := by
    rw [(mem_filter.mp hg).2]
  rw [← nsmul_eq_mul,← sum_const,← sum_congr rfl t]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem period_bound :
    (∑ i, ((periods F i).card:ℝ))/m * (n:ℝ)^2/(n-1:ℝ)^2 * leak F ^ 2 ≤ critical F := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by have := F.nontrivial_m; omega)
  have np : (2:ℝ)≤n := by exact_mod_cast F.nontrivial_n
  have nn : (0:ℝ)<n := by linarith
  have d : (n:ℝ)-1 ≠ 0 := by linarith
  rw [leakage_formula F (means F).support_zero,critical,error]
  refine le_trans (b:= (∑ i, (periods F i).card*((n:ℝ)-(level F (support F)+2))^2)/(m*n^2:ℝ)) ?_
    (div_le_div_of_nonneg_right ((sum_le_sum fun i _ => period_part F _ i).trans (parts F _ _)) (by positivity))
  rw [← sum_mul]
  apply le_of_eq
  field_simp

theorem extension_bound {q : ℕ} (hq : 3 ≤ q) (A : Finset (Fin m)) (size : A.card=q-1)
    (more : q ≤ m)
    (old : ∀ i ∈ A, ∀ g ∈ blocks F i, D F i g = q)
    (extra : ∀ i ∉ A, q-1 ≤ (periods F i).card) :
    (q-1:ℝ)*(n-1:ℝ)/(q*n:ℝ)*(1-(q:ℝ)/n)^2 ≤ critical F := by
  let a := level F (support F) + 2
  let b := level F (AMD.outside F)
  let l := (m:ℝ)-(q-1:ℝ)
  have np : (2:ℝ) ≤ n := by exact_mod_cast F.nontrivial_n
  have qp : (3:ℝ) ≤ q := by exact_mod_cast hq
  have mp : (q:ℝ) ≤ m := by exact_mod_cast more
  have mx : (m:ℝ) ≤ n+1 := by exact_mod_cast bound F
  have lp : 1 ≤ l := by unfold l; linarith
  have oldsum (i) (hi : i ∈ A) : part F a i=(n-1:ℝ)*((q:ℝ)-a)^2 := by
    have t (g) (hg : g ∈ blocks F i) : ((D F i g:ℝ)-a)^2=((q:ℝ)-a)^2 := by rw [old i hi g hg]
    rw [part,sum_congr rfl t,sum_const,nsmul_eq_mul,block_size,Nat.cast_sub (by have := F.nontrivial_n; omega),Nat.cast_one]
  have newpart (i) (hi : i ∈ Aᶜ) : (q-1:ℝ)*((n:ℝ)-a)^2 ≤ part F a i := by
    apply le_trans _ (period_part F a i)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have t : ((q-1:ℕ):ℝ) ≤ (periods F i).card := by exact_mod_cast extra i (mem_compl.mp hi)
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at t
  have p := parts F a b
  rw [← sum_add_sum_compl A,sum_congr rfl oldsum] at p
  have t := (add_le_add le_rfl (sum_le_sum newpart)).trans p
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,Fintype.card_fin,size,
    Nat.cast_sub (show q-1 ≤ m by omega),Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one] at t
  have c : (n-1:ℝ)+l>0 := by linarith
  have d : (q-1:ℝ)*(n-1:ℝ)*l*(n-q:ℝ)^2 ≤ ((n-1:ℝ)+l)*cost F a b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t c.le)
    have h := mul_nonneg (show 0≤(q-1:ℝ) by linarith)
      (sq_nonneg ((n-1:ℝ)*(q-a)+l*(n-a)))
    unfold l at *
    linear_combination h
  have f : ((n-1:ℝ)+l)*m ≤ (n:ℝ)*q*l := by
    have u : l ≤ (n-1:ℝ)*(q-1:ℝ) := by
      unfold l
      nlinarith [mul_nonneg (sub_nonneg.mpr np) (sub_nonneg.mpr qp)]
    have w := mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr u)
    unfold l at *
    nlinarith
  have mp' : (0:ℝ)<m := by linarith
  have np' : (0:ℝ)<n := by linarith
  have qp' : (0:ℝ)<q := by linarith
  have lp' : 0<l := by linarith
  have r := (mul_le_mul_of_nonneg_left d mp'.le).trans
    (show _ ≤ (n:ℝ)*q*l*cost F a b by
      rw [← mul_assoc,mul_comm (m:ℝ)]
      exact mul_le_mul_of_nonneg_right f (by unfold cost; positivity))
  change _ ≤ cost F a b / (m*n^2:ℝ)
  field_simp
  apply le_of_mul_le_mul_left _ lp'
  linear_combination r
end EPDF.Critical
