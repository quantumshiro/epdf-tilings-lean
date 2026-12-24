import EPDF.PrimeProjection
namespace EPDF.Plane
open Finset Polynomial Directions
noncomputable section
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "V" => ZMod p × ZMod p
local notation "Y" => Polynomial.X

variable {m : ℕ} (F : ExactFamily (G:=ZMod p × ZMod p) p m)
def Straight (A : Finset V) : Prop := ∃ d, A=L d

lemma straight_iff (i : Fin m) : Straight (F.factors i) ↔ diffClosed (F.factors i : Set V) := by
  rw [Straight,line_iff]
  constructor
  · rintro ⟨a,b,_,e⟩ x hx y hy
    rw [e] at hx hy ⊢
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u-v,mem_univ _,by simp [mul_sub]⟩
  intro h
  obtain ⟨x,hx,n⟩ : ∃ x ∈ F.factors i, x ≠ 0 := by
    by_contra! e
    have := card_le_card (show F.factors i ⊆ {0} from fun x hx => mem_singleton.mpr (e x hx))
    rw [F.size,card_singleton] at this
    exact hp.out.one_lt.not_ge this
  have nz : x.1 ≠ 0 ∨ x.2 ≠ 0 := by by_contra! e;exact n (Prod.ext e.1 e.2)
  have mul (j : ℕ) : j • x ∈ F.factors i := by
    induction j with
    | zero => rw [zero_smul];exact F.zero_mem i
    | succ j ih => rw [succ_nsmul,← sub_neg_eq_add];exact h _ ih _ (F.symm i _ hx)
  refine ⟨x.1,x.2,nz,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    have u := mul r.val
    change (r.val • x.1,r.val • x.2) ∈ F.factors i at u
    simpa only [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm] using u
  rw [F.size,card_image_of_injective _ (by
    intro a b v
    obtain ⟨u,w⟩ := Prod.mk.inj v
    exact nz.elim (fun n => mul_left_cancel₀ n u) (fun n => mul_left_cancel₀ n w)),card_univ,ZMod.card]

lemma graph_nonadd {i : Fin m} (n : ¬ Straight (F.factors i))
    {d : Option K} {f : K → K} (e : (F.factors i).image (coords d)=graph f) :
    ¬∀ x y, f (x+y)=f x+f y := by
  intro h
  apply n
  apply (straight_iff F i).mpr
  intro x hx y hy
  have v (z : V) (hz : z ∈ F.factors i) : f (coords d z).1=(coords d z).2 :=
    mem_graph.mp (e ▸ mem_image_of_mem (coords d) hz)
  have w : coords d (x-y) ∈ (F.factors i).image (coords d) := by
    rw [e,map_sub,mem_graph,Prod.fst_sub,Prod.snd_sub]
    apply eq_sub_iff_add_eq.mpr
    rw [← v y hy,← h,sub_add_cancel,v x hx]
  obtain ⟨r,hr,u⟩ := mem_image.mp w
  exact (coords d).injective u ▸ hr

lemma packing : ∑ i, (dirs (F.factors i)).card ≤ p+1 := by
  rw [← card_biUnion (s:=univ) (t:=fun i => dirs (F.factors i))
    (fun _ _ _ _ ne => separate F ne)]
  exact (card_le_univ _).trans (by simp [ZMod.card])

lemma nonlinear (odd : Odd p) {i : Fin m} (n : ¬ Straight (F.factors i)) :
    p+3 ≤ 2*(dirs (F.factors i)).card := by
  obtain ⟨d,f,e,z,_,c⟩ := describe F i
  have := lower f (by rwa [ZMod.card]) z (graph_nonadd F n e)
  rw [ZMod.card] at this
  omega

theorem classification (odd : Odd p) :
    (IsDPDF F ∧ m≤p+1 ∧ ∀ i, Straight (F.factors i)) ∨
    (¬ IsDPDF F ∧ 2*m≤p+1 ∧ ∃ i, ¬Straight (F.factors i) ∧
      (∀ j, j≠i → Straight (F.factors j)) ∧
      (2*m=p+1 → p%4=1 ∧ ∃ d : Option K, ∃ f : K → K,
        (F.factors i).image (coords d)=graph f ∧ Standard f)) := by
  by_cases v : ∀ i, Straight (F.factors i)
  · exact Or.inl ⟨(rigidity F).mpr (fun i => (straight_iff F i).mp (v i)),EPDF.bound F,v⟩
  push Not at v
  obtain ⟨i,n⟩ := v
  have k := nonlinear F odd n
  have u := packing F
  have l : ∑ _j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, (dirs (F.factors j)).card :=
    sum_le_sum fun j _ => card_pos.mpr (direction _ (F.size j))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at l
  rw [← add_sum_erase _ _ (mem_univ i)] at u
  have := F.nontrivial_m
  right
  refine ⟨fun r => n ((straight_iff F i).mpr ((rigidity F).mp r i)),by omega,i,n,?_,?_⟩
  · intro j ne
    by_contra w
    have h := nonlinear F odd w
    have a := single_le_sum (f:=fun j => (dirs (F.factors j)).card) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ne,mem_univ _⟩)
    omega
  intro r
  obtain ⟨d,f,e,z,s,c⟩ := describe F i
  have h := lower f (by rwa [ZMod.card]) z (graph_nonadd F n e)
  rw [ZMod.card] at h
  obtain ⟨t,g⟩ := (Directions.classification f z s).mp (by rw [ZMod.card];omega)
  rw [ZMod.card] at t
  exact ⟨t,d,f,e,g⟩


theorem sharp_plane (odd : Odd p) :
    (∃ U : ExactFamily (G:=ZMod p × ZMod p) p ((p+1)/2), ¬IsDPDF U) ↔ p%4=1 := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨_,_,i,_,_,e⟩ := (classification U odd).resolve_left (fun v => h v.1)
    exact (e (by obtain ⟨k,h⟩ := odd;omega)).1
  intro e
  have v := Directions.sharp («K»:=ZMod p) (by rw [ZMod.card];exact e)
  obtain ⟨U,_,_,n,_⟩ := v
  have h : ∃ W : ExactFamily (G:=V) (Fintype.card K) ((Fintype.card K+1)/2), ¬IsDPDF W := ⟨U,n⟩
  exact Eq.mp (congrArg (fun n => ∃ W : ExactFamily (G:=V) n ((n+1)/2), ¬IsDPDF W) (ZMod.card p)) h

theorem binary_plane (U : ExactFamily (G:=ZMod 2 × ZMod 2) 2 m) :
    IsDPDF U ∧ m ≤ 3 ∧ ∀ i, Straight (U.factors i) := by
  have h (i : Fin m) : diffClosed (U.factors i : Set (ZMod 2 × ZMod 2)) := by
    obtain ⟨a,b,_,e⟩ := card_eq_two.mp (U.size i)
    intro x hx y hy
    by_cases eq : x=y
    · rw [eq,sub_self];exact U.zero_mem i
    have w : x=0 ∨ y=0 := by
      have v := U.zero_mem i
      simp only [e,mem_insert,mem_singleton,mem_coe] at hx hy v
      grind
    rcases w with rfl|rfl
    · rw [zero_sub];exact U.symm i y hy
    rw [sub_zero];exact hx
  exact ⟨(rigidity U).mpr h,EPDF.bound U,fun i => (straight_iff U i).mpr (h i)⟩

end
end EPDF.Plane
