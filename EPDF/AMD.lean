import EPDF.Structure

namespace EPDF.AMD
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {n m : ℕ} (F : ExactFamily (G := G) n m)

def outside := (insert 0 (support F))ᶜ
def success (i : Fin m) (x g : G) := ∑ j ∈ univ.erase i, hit (blocks F j) (g+x)

theorem outside_card : (outside F).card = (n-1)*(n+1-m) := by
  rw [outside,card_compl,card_insert_of_notMem (no_zero F),support_size,F.group_size]
  have := F.nontrivial_n
  rw [Nat.mul_sub (n-1),Nat.sub_mul, Nat.sub_mul,mul_add]
  simp only [one_mul,mul_one]
  rw [mul_comm n m, Nat.mul_sub m]
  simp only [mul_one]
  omega

theorem cross {i j : Fin m} (h : i ≠ j) {g : G} (hg : g ≠ 0) :
    diffCount (blocks F i) (blocks F j) g + hit (F.factors i) g + hit (F.factors j) g = 1 := by
  rw [← remove_origins F _ _ hg,exact_count (F.pair_exact _ _ h)]

theorem row (i : Fin m) {g : G} (hg : g ≠ 0) :
    (∑ x ∈ blocks F i, success F i x g) ≤ m-1 ∧
    (g ∈ outside F → (∑ x ∈ blocks F i, success F i x g) = m-1) := by
  have count : ∑ x ∈ blocks F i, success F i x g =
      ∑ j ∈ univ.erase i, diffCount (blocks F i) (blocks F j) g := by
    simp only [success,hit,count_sum]; rw [sum_comm]
  rw [count]
  have one : ∑ _j ∈ univ.erase i, 1 = m-1 := by simp
  constructor
  · rw [← one]
    exact sum_le_sum fun j hj => by
      have := cross F (mem_erase.mp hj).1.symm hg
      omega
  intro h
  have out (k : Fin m) : g ∉ F.factors k := fun hk =>
    (mem_compl.mp h) (mem_insert_of_mem (mem_biUnion.mpr
      ⟨k,mem_univ _,mem_erase.mpr ⟨hg,hk⟩⟩))
  rw [← one]
  exact sum_congr rfl fun j hj => by
    simpa [hit,out] using cross F (mem_erase.mp hj).1.symm hg

theorem column_single {i j : Fin m} (hij : i ≠ j) {x : G} (hx : x ∈ blocks F i) :
    ∑ g ∈ outside F, hit (blocks F j) (g+x) = n+1-m := by
  obtain ⟨nz,hi⟩ := mem_erase.mp hx
  have out (k : Fin m) (hk : k ≠ i) : x ∉ F.factors k := fun h =>
    nz (exact_inter_only_zero (F.zero_mem k) (F.zero_mem i) (F.pair_exact k i hk) h hi)
  have c (k : Fin m) : diffCount (blocks F k) (blocks F j) x =
      if k = i then 0 else if k = j then 0 else 1 := by
    by_cases e : k=j
    · subst k
      have z : diffCount (blocks F j) (blocks F j) x = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro p
        obtain ⟨a,ha,b,hb,he⟩ := count_pos.mp p
        exact nz (exact_implies_supportDisjoint (F.pair_exact i j hij) _
          ⟨0,F.zero_mem i,x,hi,sub_zero _⟩
          ⟨a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,he⟩)
      simp [z,hij.symm]
    have hc := cross F e nz
    by_cases f : k=i
    · subst k; simp [hit,hi,out j hij.symm] at hc; simpa using hc
    · simpa [hit,e,f,out k f,out j hij.symm] using hc
  let u := fun g => hit (blocks F j) (g+x)
  have full : ∑ g, u g = n-1 := by
    have hh := Equiv.sum_comp (Equiv.addRight x) (hit (blocks F j))
    change (∑ g, hit (blocks F j) (g+x)) = _
    rw [show (∑ g, hit (blocks F j) (g+x)) = ∑ g, hit (blocks F j) g from hh]
    simp [hit,block_size]
  have part : ∑ g ∈ insert 0 (support F), u g = m-2 := by
    rw [sum_insert (no_zero F)]
    have z : u 0 = 0 := by simp [u,hit,blocks,out j hij.symm]
    rw [z,zero_add,support,sum_biUnion (block_disjoint F)]
    have eq (k : Fin m) : ∑ g ∈ blocks F k, u g = diffCount (blocks F k) (blocks F j) x := by
      simp [count_sum,u,hit,add_comm]
    simp_rw [eq,c]
    have h := off_diag (fun k => if k = j then 0 else 1) i
    have hj := off_diag (fun _ => 1) j
    have eq (r s : Fin m) : (r=s) ↔ s=r := eq_comm
    have e : (∑ k : Fin m, if k = j then 0 else 1 : ℕ) = m-1 := by
      simpa [eq j] using hj
    simpa [eq i,hij,hij.symm,e,Nat.sub_sub] using h
  have eq := sum_add_sum_compl (insert 0 (support F)) u
  rw [part,full] at eq
  change ∑ g ∈ (insert 0 (support F))ᶜ, u g = _
  have := F.nontrivial_m
  have := F.nontrivial_n
  omega

theorem column (i : Fin m) {x : G} (hx : x ∈ blocks F i) :
    ∑ g ∈ outside F, success F i x g = (m-1)*(n+1-m) := by
  unfold success
  rw [sum_comm]
  simpa using sum_const_nat (s := univ.erase i) (m := n+1-m)
    (f := fun j => ∑ g ∈ outside F, hit (blocks F j) (g+x))
    (fun j hj => column_single F (mem_erase.mp hj).1.symm hx)

noncomputable def value (n m : ℕ) : ℝ := ((m-1:ℕ):ℝ) / ((n-1:ℕ):ℝ)
noncomputable def payoff (P : Fin m → G → ℝ) (w : Fin m → ℝ) (g : G) :=
  ∑ i, w i * ∑ x ∈ blocks F i, P i x * success F i x g

noncomputable def uniform {n : ℕ} (_ : Fin m) (_ : G) : ℝ := (((n-1:ℕ):ℝ))⁻¹

theorem normalized (i : Fin m) : ∑ x ∈ blocks F i, uniform (n := n) i x = 1 := by
  have hn : (n-1:ℕ) ≠ 0 := by have := F.nontrivial_n; omega
  simp [uniform,block_size,hn]

theorem mean (P : Fin m → G → ℝ) (w : Fin m → ℝ)
    (hp : ∀ i, ∑ x ∈ blocks F i, P i x = 1) (hw : ∑ i, w i = 1) :
    ∑ g ∈ outside F, payoff F P w g = (outside F).card * value n m := by
  have h (i : Fin m) : ∑ g ∈ outside F, w i * ∑ x ∈ blocks F i, P i x * success F i x g =
      w i * ((m-1:ℕ):ℝ) * ((n+1-m:ℕ):ℝ) := by
    rw [← mul_sum,sum_comm]
    have e (x : G) (hx : x ∈ blocks F i) :
        ∑ g ∈ outside F, P i x * success F i x g = P i x * (((m-1)*(n+1-m):ℕ):ℝ) := by
      rw [← mul_sum,← Nat.cast_sum,column F i hx]
    rw [sum_congr rfl e,← sum_mul,hp]; push_cast; ring
  unfold payoff
  rw [sum_comm]
  simp_rw [h]
  rw [← sum_mul,← sum_mul,hw,outside_card F,value,Nat.cast_mul]
  have hn : ((n-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by have := F.nontrivial_n; omega)
  field_simp

theorem minimax (hm : m ≤ n) (w : Fin m → ℝ) (wn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    (∀ g : G, g ≠ 0 → payoff F (uniform (n := n)) w g ≤ value n m) ∧
    (∀ P : Fin m → G → ℝ, (∀ i, ∑ x ∈ blocks F i, P i x = 1) →
      ∃ g ∈ outside F, value n m ≤ payoff F P w g) := by
  constructor
  · intro g hg
    calc
      _ ≤ ∑ i, w i * value n m := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (wn i)
        unfold uniform value
        rw [← mul_sum,← Nat.cast_sum,div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (row F i hg).1) (by positivity)
      _ = _ := by rw [← sum_mul,hw,one_mul]
  intro P hp
  by_contra! bad
  have ne : (outside F).Nonempty := card_pos.mp (by
    rw [outside_card F]; have := F.nontrivial_n; exact Nat.mul_pos (by omega) (by omega))
  have e := sum_lt_sum_of_nonempty ne bad
  rw [mean F P w hp hw,sum_const,nsmul_eq_mul] at e
  exact lt_irrefl _ e

theorem strong (hm : m ≤ n) (i : Fin m) :
    (∀ g : G, g ≠ 0 → (∑ x ∈ blocks F i, uniform (n := n) i x * success F i x g) ≤ value n m) ∧
    (∀ P : Fin m → G → ℝ, (∀ k, ∑ x ∈ blocks F k, P k x = 1) →
      ∃ g ∈ outside F, value n m ≤ ∑ x ∈ blocks F i, P i x * success F i x g) := by
  simpa [payoff,ite_mul] using minimax F hm (fun j => if i=j then 1 else 0)
    (by intro j; split <;> norm_num) (by simp)

/-- The integer rounding lower bound, without exactness or symmetry. -/
theorem fixed_parameters (A : Fin m → Finset G) (hc : Fintype.card G = n*n)
    (size : ∀ i, (A i).card = n-1) (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hr : 2*m < n+3) (i : Fin m) :
    ∃ g : G, g ≠ 0 ∧ m-1 ≤ ∑ j ∈ univ.erase i, diffCount (A i) (A j) g := by
  let B := univ.erase (0:G)
  have tot (j : Fin m) (hj : j ∈ univ.erase i) :
      ∑ g ∈ B, diffCount (A i) (A j) g = (n-1)*(n-1) := by
    have z : diffCount (A i) (A j) 0 = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨x,hx,y,hy,e⟩ := count_pos.mp pos
      rw [sub_eq_zero.mp e] at hy
      exact disjoint_left.mp (dis _ _ (mem_erase.mp hj).1.symm) hx hy
    have t : ∑ g, (diffCount (A i) (A j) g : ℤ) = ((n-1:ℕ):ℤ)*((n-1:ℕ):ℤ) := by
      simpa [size] using weighted (A i) (A j) (fun _ => (1:ℤ))
    rw [← Nat.cast_sum,← sum_erase_add _ _ (mem_univ 0),z,add_zero] at t
    exact_mod_cast t
  by_contra! bad
  have b : ∑ g ∈ B, ∑ j ∈ univ.erase i, diffCount (A i) (A j) g ≤ B.card*(m-2) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun g hg => ?_
    have := bad g (mem_erase.mp hg).1
    omega
  rw [sum_comm, sum_const_nat tot] at b
  simp [B,hc] at b
  have factor : n*n-1=(n-1)*(n+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]; omega
  rw [factor,mul_assoc,← mul_assoc,mul_comm (m-1),mul_assoc] at b
  have h := le_of_mul_le_mul_left b (show 0 < n-1 by omega)
  have hh : (((m-1:ℕ):ℤ))*((n-1:ℕ):ℤ) ≤ ((n:ℤ)+1)*((m-2:ℕ):ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hm] at hh
  norm_num at hh
  nlinarith
end EPDF.AMD
