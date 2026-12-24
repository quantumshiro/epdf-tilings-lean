import EPDF.Residual
import Mathlib.Analysis.Real.Sqrt

namespace EPDF.Critical
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m) {a b ε : ℝ}

/-- The error on a single translate controls all external correlations. -/
theorem exterior (ha : 0 ≤ a) (center : ∑ g, R F a b g = 0)
    (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    (i : Fin m) {g : G} (hg : g ∉ F.factors i) :
    b * D F i g ≤ n + 2*ε*n^2 := by
  have h : (m:ℝ) ≤ 4*n := by
    exact_mod_cast (show m ≤ 4*n by have := bound F; have := F.nontrivial_n; omega)
  have h1 := shift_bound F a b i g
  have h2 : ∑ z ∈ F.factors i, |R F a b (g+z)| ≤ 2*ε*n^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ n * (m*(ε*n)^2) := h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))
      _ ≤ n * (4*n*(ε*n)^2) := by gcongr
      _ = _ := by ring
  linarith only [translated F a b i hg,centered F a b center,h2,ha]

theorem outside_small (ha : 0 ≤ a) (center : ∑ g, R F a b g = 0)
    (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    (i : Fin m) (good : ∀ g ∈ used F i, |R F a b g| ≤ ε*n)
    {g : G} (hg : g ∉ F.factors i) :
    (D F i g:ℝ) ≤ Real.sqrt (n+3*ε*n^2) := by
  by_cases p : 0 < D F i g
  · have nz : g ≠ 0 := fun h => hg (h.symm ▸ F.zero_mem i)
    obtain ⟨e,s⟩ := isolated F nz p
    have h := (abs_le.mp (good g (mem_filter.mpr ⟨mem_univ _,nz,p⟩))).2
    simp [R,nz,e,s,hg] at h
    have hd : (D F i g : ℝ) ≤ n := by exact_mod_cast (count_le _ _ g).trans (F.size i).le
    apply Real.le_sqrt_of_sq_le
    nlinarith only [exterior F ha center he hc i hg,
      mul_le_mul_of_nonneg_right h (show 0 ≤ (D F i g:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ ε*n by positivity)]
  · rw [Nat.eq_zero_of_not_pos p,Nat.cast_zero]; exact Real.sqrt_nonneg _

theorem inside_close (i : Fin m) (good : ∀ g ∈ used F i, |R F a b g| ≤ ε*n)
    {g : G} (hg : g ∈ F.factors i) (nz : g ≠ 0) : |(D F i g:ℝ)-a| ≤ ε*n := by
  have p : 0 < D F i g := count_pos.mpr ⟨0,F.zero_mem i,g,hg,sub_zero _⟩
  obtain ⟨e,s⟩ := isolated F nz p
  simpa [R,nz,e,s,hg] using good g (mem_filter.mpr ⟨mem_univ _,nz,p⟩)

private theorem parameters {n k : ℕ} {a u v : ℝ} (hk : 1 ≤ k) (hn : (k:ℝ)^2 < n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 2*n ≤ (k:ℝ)*a)
    (hs : 20*(u+k*v+3) < a) :
    ∃ l : ℕ, l+1+k*⌊v⌋₊ ≤ ⌊a-u⌋₊ ∧ 5*⌈a+u⌉₊ < 6*l ∧ n < k*l ∧ n < l*l := by
  let l := ⌈a/2 + 2*a/5⌉₊
  have kv : 0 ≤ (k:ℝ)*v := by positivity
  have al : 0 < a := by linarith
  have ll : a/2+2*a/5 ≤ (l:ℝ) := Nat.le_ceil _
  have lh : (l:ℝ) < a/2+2*a/5+1 := Nat.ceil_lt_add_one (by positivity)
  have kl : (n:ℝ) < k*(l:ℝ) := by
    have kp : (0:ℝ)<k := by exact_mod_cast hk
    nlinarith [mul_pos kp (show 0 < (l:ℝ)-a/2 by linarith)]
  have lk : (k:ℝ)<l := by nlinarith
  refine ⟨l,?_,?_,by exact_mod_cast kl,?_⟩
  · have h := mul_le_mul_of_nonneg_left (Nat.floor_le hv) (show (0:ℝ) ≤ k by positivity)
    have z : (l:ℝ)+1+k*↑⌊v⌋₊ ≤ (⌊a-u⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (a-u)]
    exact_mod_cast z
  · have h : 5*(⌈a+u⌉₊:ℝ) < 6*l := by linarith [Nat.ceil_lt_add_one (show 0 ≤ a+u by positivity)]
    exact_mod_cast h
  · exact_mod_cast (show (n:ℝ)<l*(l:ℝ) by nlinarith)

theorem finite_dichotomy (ha : 0 ≤ a) (center : ∑ g, R F a b g = 0)
    (he : 0 ≤ ε) (hc : cost F a b ≤ m*(ε*n)^2)
    {k : ℕ} (hk : 1 ≤ k) (hn : (k:ℝ)^2 < n)
    (hs : 20*(ε*n+k*Real.sqrt (n+3*ε*n^2)+3) < a)
    (hlarge : 2*n ≤ (k:ℝ)*a) : |(n:ℝ)-a| ≤ ε*n := by
  obtain ⟨l,ma,w,big,sq⟩ := parameters hk hn (by positivity) (Real.sqrt_nonneg _) hlarge hs
  obtain ⟨i,good⟩ := select F a b he hc
  have band : Band (F.factors i) ⌊a-ε*n⌋₊ ⌈a+ε*n⌉₊ ⌊Real.sqrt (n+3*ε*n^2)⌋₊ := by
    refine ⟨F.zero_mem _,F.symm _,?_,?_⟩
    · intro x hx nz
      obtain ⟨a1,a2⟩ := abs_le.mp (inside_close F i good hx nz)
      exact ⟨Nat.floor_le_of_le (by unfold D at *; linarith),
        by apply Nat.cast_le (α := ℝ) |>.mp; apply le_trans _ (Nat.le_ceil _); unfold D at *; linarith⟩
    · exact fun x hx => Nat.le_floor (outside_small F ha center he hc i good hx)
  have hm := F.nontrivial_m
  obtain ⟨j,hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,fun h => by have hh := congrArg Fin.val h; simp [e] at hh⟩
    · exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  have closed := band_closed _ (F.pair_exact i j hij) band ma w
    (by rw [F.size];exact big) (by rw [F.size];exact sq)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (blocks F i).card by
    rw [block_size]; have := F.nontrivial_n; omega)
  obtain ⟨nz,mem⟩ := mem_erase.mp hx
  have h := inside_close F i good mem nz
  have eq : D F i x = n := by
    rw [D,count_sum]
    have h1 (z : G) (hz : z ∈ F.factors i) : x+z ∈ F.factors i := by
      simpa using closed _ mem _ (F.symm _ _ hz)
    rw [sum_const_nat (m := 1) (fun z hz => if_pos (h1 z hz)),F.size,mul_one]
  rwa [eq] at h
end EPDF.Critical
