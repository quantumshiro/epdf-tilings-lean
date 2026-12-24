import EPDF.Graphs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace EPDF.Geometry
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def twist (x : K) := if quadraticChar K x = 1 then x else -x
def dir (t x : K) := ((1-t)*x,(1+t)*x)
def line (t : K) := univ.image (dir t)
def proj (t : K) (p : K × K) := t*(p.1+p.2)+(p.1-p.2)

private theorem count_sq (hc : ringChar K ≠ 2) :
    2 * Fintype.card {x : K // quadraticChar K x = 1} + 1 = Fintype.card K := by
  have e (x : K) : (2:ℤ)*(if quadraticChar K x = 1 then 1 else 0) + (if x=0 then 1 else 0)
      = quadraticChar K x + 1 := by
    by_cases hx : x=0
    · simp [hx]
    rcases quadraticChar_dichotomy hx with h|h <;> norm_num [hx,h]
  have s := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  simp only [sum_add_distrib,← mul_sum,quadraticChar_sum_zero hc,zero_add,sum_ite_eq',
    mem_univ,if_true,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] at s
  rw [Fintype.card_subtype]
  exact_mod_cast s

private theorem not_closed (hc : ringChar K ≠ 2) (two : (2:K) ≠ 0) :
    ¬diffClosed (graph (@twist K _ _ _) : Set (K × K)) := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one hc
  have na : a ≠ 0 := by intro h; subst a; simp at ha
  intro h
  have he := h (1,1) (by simp [twist]) (a,-a) (by simp [twist,ha])
  simp only [mem_coe,mem_graph,Prod.fst_sub,Prod.snd_sub,twist] at he
  split_ifs at he
  · exact mul_ne_zero two na (by linear_combination -he)
  · exact two (by linear_combination -he)

omit [Fintype K] [DecidableEq K] in
private theorem proj_dir (t x : K) : proj t (dir t x) = 0 := by simp [dir,proj]; ring

private theorem proj_inj {t : K} (ht : quadraticChar K t = 1) (two : (2:K) ≠ 0) :
    Function.Injective (fun x => proj t (x,twist x)) := by
  let u := fun x : K => if quadraticChar K x = 1 then t*x else x
  have nz : t ≠ 0 := by intro h; subst t; simp at ht
  have e (x : K) : proj t (x,twist x) = 2*u x := by
    simp only [proj,twist,u]; split <;> ring
  have c (x : K) : quadraticChar K (u x) = quadraticChar K x := by
    unfold u; split <;> simp only [map_mul,ht,one_mul]
  intro x y h
  dsimp only at h
  rw [e,e] at h
  have b := mul_left_cancel₀ two h
  have d : quadraticChar K x = quadraticChar K y := by rw [← c x,← c y,b]
  unfold u at b
  rw [d] at b
  split at b
  · exact mul_left_cancel₀ nz b
  · exact b

private theorem vanishes {t : K} {g : K × K} (h : g ∈ diffSupport (line t : Set (K × K))) :
    proj t g = 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  simp [proj,dir]; ring

private theorem mixed {t : K} (ht : quadraticChar K t = 1) (two : (2:K) ≠ 0) :
    supportDisjoint (graph (@twist K _ _ _) : Set (K × K)) (line t) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ h
  have e := vanishes h
  have eq : proj t y = proj t x := by
    simp only [proj,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination e
  have z := proj_inj ht two (a₁ := y.1) (a₂ := x.1) (by
    dsimp only; rw [mem_graph.mp hy,mem_graph.mp hx]; exact eq)
  exact sub_eq_zero.mpr (Prod.ext z (by rw [← mem_graph.mp hy,← mem_graph.mp hx,z]))

private theorem lines {s t : K} (ne : s ≠ t) (two : (2:K) ≠ 0) :
    supportDisjoint (line s : Set (K × K)) (line t) := by
  intro g hs ht
  have a := vanishes hs
  have b := vanishes ht
  unfold proj at a b
  have e := mul_eq_zero.mp (show (s-t)*(g.1+g.2)=0 by linear_combination a-b)
  have c := e.resolve_left (sub_ne_zero.mpr ne)
  rw [c,mul_zero,zero_add] at a
  have d : g.1 = 0 := (mul_eq_zero.mp (show 2*g.1=0 by linear_combination c+a)).resolve_left two
  exact Prod.ext d (by simpa [d] using c)

theorem selected (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (k : ℕ) (hm : 2 ≤ k+1)
    (a : Fin k ↪ {t : K // quadraticChar K t = 1}) :
    ∃ F : ExactFamily (G:=K × K) (Fintype.card K) (k+1),
      F.factors 0=graph (@twist K _ _ _) ∧
      (∀ j : Fin k, F.factors j.succ=line (a j).val) ∧
      IsEPDF F ((k+1-1)*(k+1-2)) ((k+1)*(k+1-1)) ∧ ¬IsDPDF F ∧
      AddSubgroup.closure (support F : Set (K × K)) = ⊤ := by
  have hc : ringChar K ≠ 2 := fun h => by have := FiniteField.even_card_iff_char_two.mp h; omega
  have two : (2:K) ≠ 0 := fun h => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -h)
  have neg : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  let A := graph (@twist K _ _ _)
  let T : Fin (k+1) → Finset (K × K) := Fin.cases A (fun i => line (a i).val)
  have sz (i : Fin (k+1)) : (T i).card = Fintype.card K := by
    refine Fin.cases (by simp [T,A]) (fun j => ?_) i
    simp only [T,Fin.cases_succ,line]
    rw [card_image_of_injective,card_univ]
    intro x y h
    have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    simp only [dir] at e f
    exact mul_left_cancel₀ two (by linear_combination e+f)
  have dis (i j : Fin (k+1)) (h : i ≠ j) : supportDisjoint (T i : Set (K × K)) (T j) := by
    revert h
    induction i using Fin.cases <;> induction j using Fin.cases <;> intro h
    · exact (h rfl).elim
    · exact mixed (a _).property two
    · exact fun g x y => mixed (a _).property two g y x
    · exact lines (fun e => h (congrArg Fin.succ (a.injective (Subtype.ext e)))) two
  let F : ExactFamily (G := K × K) (Fintype.card K) (k+1) :=
    { factors := T
      size := sz
      zero_mem := by
        intro i
        induction i using Fin.cases
        · simp [T,A,twist]
        · exact mem_image.mpr ⟨0,mem_univ _,by simp [dir]⟩
      symm := by
        intro i
        induction i using Fin.cases
        · intro p hp
          simp [T,A] at hp ⊢
          rw [← hp]; unfold twist
          rw [show quadraticChar K (-p.1) = quadraticChar K p.1 by
            rw [← neg_one_mul p.1,map_mul,neg,one_mul]]
          split <;> simp
        · intro p hp
          obtain ⟨x,_,rfl⟩ := mem_image.mp hp
          exact mem_image.mpr ⟨-x,mem_univ _,by simp [dir]⟩
      pair_exact := fun i j h => (exact_iff_disjoint _ _ (by simp [sz])).mpr (dis i j h)
      group_size := Fintype.card_prod _ _
      nontrivial_n := by have := Fintype.one_lt_card (α:=K);omega
      nontrivial_m := hm }
  refine ⟨F,rfl,fun _ => rfl,puncturing F,fun h => not_closed hc two ((rigidity F).mp h 0), generates F⟩

theorem positive_explicit (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ (Fintype.card K+1)/2) :
    ∃ F : ExactFamily (G := K × K) (Fintype.card K) m,
      (∃ i, F.factors i = graph (@twist K _ _ _) ∧
        ¬diffClosed (F.factors i : Set (K × K)) ∧
        ∀ j, j ≠ i → ∃ t : K, F.factors j = line t) ∧
      IsEPDF F ((m-1)*(m-2)) (m*(m-1)) ∧ ¬IsDPDF F ∧
      AddSubgroup.closure (support F : Set (K × K)) = ⊤ := by
  obtain _|k := m
  · omega
  have hc : ringChar K ≠ 2 := fun h => by have := FiniteField.even_card_iff_char_two.mp h; omega
  have two : (2:K) ≠ 0 := fun h => Ring.neg_one_ne_one_of_char_ne_two hc (by linear_combination -h)
  obtain ⟨a⟩ : Nonempty (Fin k ↪ {t : K // quadraticChar K t = 1}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; have := count_sq hc; omega)
  obtain ⟨F,g,v,p,n,c⟩ := selected K hq k hm a
  refine ⟨F,⟨0,g,by rw [g];exact not_closed hc two,?_⟩,p,n,c⟩
  intro j ne
  cases j using Fin.cases with
  | zero => exact (ne rfl).elim
  | succ j => exact ⟨(a j).val,v j⟩

theorem positive (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ (Fintype.card K+1)/2) :
    ∃ F : ExactFamily (G := K × K) (Fintype.card K) m,
      IsEPDF F ((m-1)*(m-2)) (m*(m-1)) ∧ ¬IsDPDF F ∧
      AddSubgroup.closure (support F : Set (K × K)) = ⊤ := by
  obtain ⟨F,_,h⟩ := positive_explicit K hq m hm hu
  exact ⟨F,h⟩
end EPDF.Geometry
