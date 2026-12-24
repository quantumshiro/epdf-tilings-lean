import EPDF.Characterization
import EPDF.Energy

namespace EPDF.General
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {n m : ℕ}

structure Family (G : Type*) [AddCommGroup G] [Fintype G] (n m : ℕ) where
  T : Fin m → Finset G
  size : ∀ i, (T i).card = n
  zero : ∀ i, 0 ∈ T i
  sym : ∀ i, symmetric (T i : Set G)
  dis : ∀ i j, i ≠ j → ∀ g ∈ T i, g ∈ T j → g = 0
  group_size : Fintype.card G = n*n
  hm : 2 ≤ m

variable (F : Family G n m)
def A (i : Fin m) := (F.T i).erase 0
def S := univ.biUnion (A F)
def ext (U : Fin m → Finset G) (g : G) :=
  ∑ i, ∑ j, if i = j then 0 else diffCount (U i) (U j) g
def epdf := ∀ g : G, g ≠ 0 → ext (A F) g = if g ∈ S F then (m-1)*(m-2) else m*(m-1)

theorem remove (i j : Fin m) {g : G} (hg : g ≠ 0) :
    diffCount (F.T i) (F.T j) g =
      diffCount (A F i) (A F j) g + hit (F.T i) g + hit (F.T j) g := by
  rw [count_sum, count_sum, ← sum_erase_add _ _ (F.zero i)]
  simp only [add_zero]
  unfold hit A
  congr 1
  have hi : -g ∈ (F.T i).erase 0 ↔ g ∈ F.T i := by
    rw [mem_erase]
    exact ⟨fun h => by simpa using F.sym i _ h.2,
      fun h => ⟨neg_ne_zero.mpr hg,F.sym i _ h⟩⟩
  simp only [← hi]
  rw [← sum_ite_eq' ((F.T i).erase 0) (-g) (fun _ => (1 : ℕ)), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = -g
  · simp [h, F.zero]
  · have hx : g + x ≠ 0 := by simpa [add_comm, eq_neg_iff_add_eq_zero] using h
    simp [h,hx]

theorem hits {g : G} (hg : g ≠ 0) :
    ∑ i, hit (F.T i) g = hit (S F) g := by
  by_cases h : g ∈ S F
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    have hi' := (mem_erase.mp hi).2
    rw [sum_eq_single i]
    · simp [hit,h,hi']
    · intro j _ hji
      have hj : g ∉ F.T j := fun hj => hg (F.dis j i hji g hj hi')
      simp [hit,hj]
    · simp
  · have hh : ∀ i, g ∉ F.T i := fun i hi =>
      h (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hg,hi⟩⟩)
    simp [hit,h,hh]

lemma off_one (i : Fin m) : ∑ j : Fin m, (if i = j then 0 else 1 : ℕ) = m-1 := by
  simpa using off_diag (fun _ => 1) i

theorem completion : epdf F ↔ ∀ g, ext F.T g = m*(m-1) := by
  have h0 : ext F.T 0 = m*(m-1) := by
    have one (i j : Fin m) (h : i ≠ j) : diffCount (F.T i) (F.T j) 0 = 1 := by
      apply card_eq_one.mpr
      refine ⟨(0,0),?_⟩
      ext ⟨x,y⟩
      simp only [mem_filter,mem_product,mem_singleton,Prod.mk.injEq,sub_eq_zero]
      exact ⟨by rintro ⟨⟨hx,hy⟩,rfl⟩; exact ⟨F.dis i j h _ hx hy,F.dis i j h _ hx hy⟩,
        by rintro ⟨rfl,rfl⟩; exact ⟨⟨F.zero i,F.zero j⟩,rfl⟩⟩
    calc
      _ = ∑ i : Fin m, ∑ j : Fin m, (if i=j then 0 else 1 : ℕ) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs with h; rfl; exact one i j h
      _ = _ := by simp [off_one]
  have he (g : G) (hg : g ≠ 0) : ext F.T g = m*(m-1) ↔
      ext (A F) g = if g ∈ S F then (m-1)*(m-2) else m*(m-1) := by
    have col : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else hit (F.T i) g) =
        (m-1) * hit (S F) g := by
      rw [← hits F hg, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← off_one i, sum_mul]
      simp [ite_mul]
    have row : ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else hit (F.T j) g) =
        (m-1) * hit (S F) g := by
      rw [sum_comm]; simpa [eq_comm] using col
    have hs : ext (A F) g + (m-1)*hit (S F) g + (m-1)*hit (S F) g = ext F.T g := by
      unfold ext
      rw [← col]
      conv_lhs => rhs; rw [col, ← row]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [remove F i j hg]
    rw [← hs]
    have := F.hm
    by_cases h : g ∈ S F
    · simp only [hit,h,if_true,mul_one]
      have e : m*(m-1)=(m-1)*(m-2)+2*(m-1) := by
        nth_rw 1 [show m=m-2+2 by omega]
        rw [add_mul,mul_comm (m-2)]
      omega
    · simp [hit,h]
  exact ⟨fun h g => if e : g = 0 then e.symm ▸ h0 else (he g e).mpr (h g e),
    fun h g hg => (he g hg).mp (h g)⟩

def X (i : Fin m) (χ : AddChar G ℂ) := ∑ x ∈ F.T i, χ x
omit [DecidableEq G] in
theorem negX (i : Fin m) (χ : AddChar G ℂ) : ∑ x ∈ F.T i, χ (-x) = X F i χ :=
  sum_bij' (fun x _ => -x) (fun x _ => -x) (fun x hx => F.sym i x hx)
    (fun x hx => F.sym i x hx) (by simp) (by simp) (by simp)

theorem transform (i j : Fin m) (χ : AddChar G ℂ) :
    ∑ g, (diffCount (F.T i) (F.T j) g : ℂ) * χ g = X F i χ * X F j χ := by
  rw [weighted,← negX F i]
  simp_rw [sub_eq_add_neg,χ.map_add_eq_mul,← sum_mul,← mul_sum]
  exact mul_comm _ _

def spectrum (χ : AddChar G ℂ) :=
  ∑ i, ∑ j, if i=j then 0 else X F i χ * X F j χ

theorem spectral : epdf F ↔ ∀ χ : AddChar G ℂ, χ ≠ 0 → spectrum F χ = 0 := by
  rw [completion]
  have tr (χ : AddChar G ℂ) : ∑ g, (ext F.T g : ℂ)*χ g = spectrum F χ := by
    simp only [ext,Nat.cast_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [transform]
  constructor
  · intro h χ ne
    rw [← tr]
    simp [h,← mul_sum,AddChar.sum_eq_ite,ne]
  intro h g
  have t (χ : AddChar G ℂ) :
      (∑ a, (ext F.T a : ℂ) * χ a) * χ (-g) =
        if χ = 0 then ((m*(m-1):ℕ) : ℂ) * Fintype.card G else 0 := by
    rw [tr]
    split_ifs with e
    · subst χ
      have hh : spectrum F 0 = ((m*(m-1):ℕ) : ℂ) * Fintype.card G := by
        have hh : ∑ i : Fin m, ∑ j : Fin m, (if i=j then 0 else 1 : ℕ) = m*(m-1) := by
          simp [off_one]
        rw [← hh,F.group_size,Nat.cast_sum,sum_mul]
        simp [spectrum,X,F.size,Nat.cast_ite,sum_mul,ite_mul]
      simpa using hh
    · rw [h χ e,zero_mul]
  have tot := sum_congr (s₁ := univ) rfl (fun χ _ => t χ)
  simp only [sum_mul,mul_assoc,← AddChar.map_add_eq_mul,sum_ite_eq',mem_univ,if_true] at tot
  rw [sum_comm] at tot
  simp only [← mul_sum, AddChar.sum_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero,mul_ite,
    mul_zero,sum_ite_eq',mem_univ,if_true] at tot
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0) tot)

theorem two (B : Family G n 2) : epdf B ↔
    exactDifference (B.T 0 : Set G) (B.T 1) := by
  rw [spectral,exact_iff_fourier _ _ (by rw [B.size,B.size,B.group_size])]
  refine forall_congr' fun χ => forall_congr' fun _ => ?_
  rw [negX]
  change spectrum B χ = 0 ↔ X B 0 χ * X B 1 χ = 0
  simp [spectrum,Fin.sum_univ_two,mul_comm (X B 1 χ),← two_mul]

end EPDF.General
