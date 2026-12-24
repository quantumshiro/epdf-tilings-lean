import EPDF.Saturation
import EPDF.Residual
namespace EPDF.Pack
open Finset Critical
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {n m : ℕ} (F : ExactFamily (G:=G) n m)

theorem growth (i : Fin m) (nc : ¬diffClosed (F.factors i : Set G)) :
    n+(n-n/n.minFac) ≤ (addSet (F.factors i) (F.factors i)).card := by
  let T := F.factors i
  let K := AddSubgroup.closure (T:Set G)
  have sub : (T:Set G) ⊆ K := AddSubgroup.subset_closure
  have z := F.zero_mem i
  have sy := F.symm i
  have size : T.card=n := F.size i
  have hn := F.nontrivial_n
  have hm := F.nontrivial_m
  obtain ⟨j,ij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases e : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h)⟩
  have maximal (B : Finset G) (tb : T ⊆ B)
      (d : diffSupport (B:Set G) ⊆ diffSupport T) : T=B := by
    have p := Critical.packing B (F.factors j) (fun g hg =>
      exact_implies_supportDisjoint (F.pair_exact i j ij) g (d hg))
    rw [F.group_size,F.size] at p
    exact eq_of_subset_of_card_le tb (by rw [size];exact le_of_mul_le_mul_right p (by omega))
  have ss : (addSet T T).card < (elems K).card := by
    have u : addSet T T ⊆ elems K := fun _ hx => el.mpr (into K sub sub hx)
    by_contra! r
    have e := eq_of_subset_of_card_le u r
    have cl : diffClosed (elems K : Set G) := fun x hx y hy =>
      el.mpr (K.sub_mem (el.mp hx) (el.mp hy))
    have w := maximal (elems K) (fun _ hx => el.mpr (sub hx)) (by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      have v : y-x ∈ elems K := cl _ hy _ hx
      rw [← e] at v
      obtain ⟨a,ha,b,hb,t⟩ := mem_add.mp v
      exact ⟨-b,sy b hb,a,ha,by simpa using t⟩)
    exact nc (show diffClosed (T:Set G) by rw [w];exact cl)
  obtain ⟨H,zh,cl,hK,proper,grow⟩ := atom K T sub z sy ss
  have ns : ¬T ⊆ H := by
    intro h
    have p : K ≤ subgroupOfDiffClosed (H:Set G) zh cl := (AddSubgroup.closure_le _).mpr h
    exact (not_le.mpr proper) (card_le_card fun x hx => p (el.mp hx))
  change n+(n-n/n.minFac) ≤ (addSet T T).card
  by_contra! bad
  have base : T.card ≤ (addSet H T).card := card_le_card fun x hx => mem_add.mpr ⟨0,zh,x,hx,zero_add _⟩
  have dv := Nat.div_le_self n n.minFac
  rw [size] at grow base
  have small : (addSet H T).card < T.card+H.card := by rw [size];linarith [Nat.sub_le n (n/n.minFac)]
  have eq := maximal (addSet H T) (fun x hx => mem_add.mpr ⟨0,zh,x,hx,zero_add _⟩)
    (saturated z zh cl ns small)
  have p : H.card ∣ n := by
    rw [← size]
    apply period_dvd zh cl
    intro x hx t ht
    rw [eq]
    exact mem_add.mpr ⟨_,ht,_,hx,add_comm _ _⟩
  have lt : H.card < n := by
    have h : H ⊆ T := fun x hx => eq.symm ▸ (self z hx : x ∈ addSet H T)
    have r := card_le_card h
    have l : H.card ≠ T.card := fun l => ns (eq_of_subset_of_card_le h l.ge).symm.subset
    omega
  have u : H.card ≤ n/n.minFac := by
    obtain ⟨k,hk⟩ := p
    have kl : 2 ≤ k := by nlinarith
    have le := Nat.minFac_le_of_dvd kl (show k ∣ n from ⟨_,by rw [hk,mul_comm]⟩)
    exact (Nat.le_div_iff_mul_le (Nat.minFac_pos _)).mpr
      ((Nat.mul_le_mul_left H.card le).trans_eq hk.symm)
  have t := Nat.sub_add_cancel dv
  linarith

theorem packing :
    m*(n-1) + (univ.filter fun i => ¬diffClosed (F.factors i : Set G)).card * (n-n/n.minFac)
      ≤ n*n-1 := by
  have row (i : Fin m) : n-1 + (if ¬diffClosed (F.factors i : Set G) then n-n/n.minFac else 0)
      ≤ (used F i).card := by
    let T := F.factors i
    have z : 0 ∈ addSet T T := self (F.zero_mem i) (F.zero_mem i)
    have e : used F i = (addSet T T).erase 0 := by
      ext x
      simp only [used,mem_filter,mem_univ,true_and,D,count_pos,mem_erase,mem_add]
      apply and_congr_right
      rintro _
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        exact ⟨_,hb,_,F.symm i _ ha,(sub_eq_add_neg _ _).symm⟩
      · rintro ⟨a,ha,b,hb,rfl⟩
        exact ⟨_,F.symm i _ hb,_,ha,by simp⟩
    rw [e,card_erase_of_mem z]
    have q : n ≤ (addSet T T).card := (F.size i).symm.trans_le (card_le_card (self (F.zero_mem i)))
    by_cases h : diffClosed (F.factors i : Set G)
    · rw [if_neg (not_not.mpr h)];omega
    have r : n+(n-n/n.minFac) ≤ (addSet T T).card := growth F i h
    rw [if_pos h];have := F.nontrivial_n;omega
  have dis : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (used F) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨nz,p⟩ := (mem_filter.mp hx).2
    exact nz (exact_implies_supportDisjoint (F.pair_exact _ _ hij) _
      (count_pos.mp p) (count_pos.mp (mem_filter.mp hy).2.2))
  have w := card_le_card (show univ.biUnion (used F) ⊆ univ.erase 0 by
    intro g hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.1,mem_univ _⟩)
  rw [card_biUnion dis,card_erase_of_mem (mem_univ _),card_univ,F.group_size] at w
  have u := (sum_le_sum (s:=univ) fun i _ => row i).trans w
  rwa [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at u
end EPDF.Pack
