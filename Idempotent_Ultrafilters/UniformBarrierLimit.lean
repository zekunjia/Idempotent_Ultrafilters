module

public import Idempotent_Ultrafilters.UniformBarrierFront

/-!
# Injectively labelled uniform families for selective limits

At a nonconstant limit we separate the successor ultrafilters by disjoint
sets, thin the base to make the section ranks uniform, and diagonalize
once more to keep the labels in their allotted sets. Thus the labels
recover the minimum of each node as well as its tail.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective.Barrier

open Filter Set
open scoped Ordinal Classical

variable {p v : UF} {X : Set ℕ} {B : Family} {α : Ordinal.{0}} {f : Finset ℕ → ℕ}

/-- Every large set of labels contains a complete restriction of B. -/
structure Code (p v : UF) (α : Ordinal.{0}) (X : Set ℕ) (B : Family)
    (f : Finset ℕ → ℕ) : Prop where
  large : X ∈ p
  uniform : Uniform α X B
  inj : InjOn f B
  covers : ∀ A ∈ v, ∃ H ∈ p, ∀ s ∈ B, (s : Set ℕ) ⊆ H → f s ∈ A

def Coded (p v : UF) : Prop := ∃ α X B f, Code p v α X B f

theorem point (p : UF) (n : ℕ) : Coded p (pure n) := by
  refine ⟨0,univ,{∅},fun _ => n,univ_mem,.zero _,?_,fun A ha => ?_⟩
  · exact fun _ h _ e _ => (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp e).symm
  · exact ⟨univ,univ_mem,fun _ _ _ => ha⟩

private def head (s : Finset ℕ) : ℕ := if e : s.Nonempty then s.min' e else 0

private theorem head_insert {i : ℕ} {s : Finset ℕ} (h : (s : Set ℕ) ⊆ Ioi i) :
    head (insert i s) = i := by
  rw [head,dite_eq_left (Finset.insert_nonempty i s)]
  apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  apply Finset.le_min'
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact le_rfl
  · exact le_of_lt (h hj)

private theorem undo {i : ℕ} {s : Finset ℕ} (h : (s : Set ℕ) ⊆ Ioi i) :
    (insert i s : Finset ℕ).erase i = s :=
  Finset.erase_insert fun e => lt_irrefl i (h e)

private def join (Y : Set ℕ) (T : ℕ → Family) : Family :=
  {s | ∃ i ∈ Y, ∃ t ∈ T i, (t : Set ℕ) ⊆ Y ∩ Ioi i ∧ insert i t = s}

private def label (g : ℕ → Finset ℕ → ℕ) (s : Finset ℕ) :=
  g (head s) (s.erase (head s))

private theorem label_insert (g : ℕ → Finset ℕ → ℕ) {i : ℕ} {s : Finset ℕ}
    (h : (s : Set ℕ) ⊆ Ioi i) : label g (insert i s) = g i s := by
  rw [label,head_insert h,undo h]

private theorem after_join {i : ℕ} (hi : i ∈ X) (T : ℕ → Family) :
    after (join X T) i = restrictTo (T i) (X ∩ Ioi i) := by
  ext s
  constructor
  · rintro ⟨h,j,_,t,ht,sub,e⟩
    have l := sub.trans inter_subset_right
    have eq := congrArg head e
    rw [head_insert h,head_insert l] at eq
    subst j
    have tail := congrArg (fun a : Finset ℕ => a.erase i) e
    change (insert i t : Finset ℕ).erase i = (insert i s : Finset ℕ).erase i at tail
    rw [undo h,undo l] at tail
    subst t
    exact ⟨ht,sub⟩
  · rintro ⟨hs,sub⟩
    exact ⟨sub.trans inter_subset_right,i,hi,s,hs,sub,rfl⟩

variable {T : ℕ → Family} {g : ℕ → Finset ℕ → ℕ} {w : ℕ → UF}
    {Y : ℕ → Set ℕ} {a : ℕ → Ordinal.{0}}

private theorem uniform_join (hi : X.Infinite) (r : Ranks α X a)
    (sub : ∀ i ∈ X, X ∩ Ioi i ⊆ Y i) (u : ∀ i, Uniform (a i) (Y i) (T i)) :
    Uniform α X (join X T) := by
  refine .node ?_ ?_ r ?_
  · rintro ⟨i,_,t,_,_,e⟩
    exact (Finset.insert_nonempty i t).ne_empty e
  · rintro _ ⟨i,hx,t,_,inc,rfl⟩
    rw [Finset.coe_insert]
    exact insert_subset hx (inc.trans inter_subset_left)
  · intro i hx
    rw [after_join hx]
    exact (u i).shrink (sub i hx) (infinite_tail hi i)

private theorem inj_join {D : ℕ → Set ℕ} (sep : X.Pairwise fun i j => Disjoint (D i) (D j))
    (inj : ∀ i, InjOn (g i) (T i))
    (owned : ∀ i ∈ X, ∀ t ∈ T i, (t : Set ℕ) ⊆ X ∩ Ioi i → g i t ∈ D i) :
    InjOn (label g) (join X T) := by
  rintro _ ⟨i,hi,s,hs,si,rfl⟩ _ ⟨j,hj,t,ht,tj,rfl⟩ eq
  rw [label_insert g (si.trans inter_subset_right),label_insert g (tj.trans inter_subset_right)] at eq
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (sep hi hj ne) (owned i hi s hs si) (eq.symm ▸ owned j hj t ht tj)
  subst j
  rw [inj i hs ht eq]

/-- A separate diagonalization is allowed for each large target set. -/
private theorem cover_join (hp : IsSelective p) (e : Limits p v w)
    (c : ∀ i, Code p (w i) (a i) (Y i) (T i) (g i)) (X : Set ℕ)
    (A : Set ℕ) (ha : A ∈ v) :
    ∃ H ∈ p, ∀ s ∈ join X T, (s : Set ℕ) ⊆ H → label g s ∈ A := by
  have pick (i : ℕ) : ∃ K ∈ p, A ∈ w i → ∀ s ∈ T i, (s : Set ℕ) ⊆ K → g i s ∈ A := by
    by_cases h : A ∈ w i
    · obtain ⟨K,hk,k⟩ := (c i).covers _ h
      exact ⟨K,hk,fun _ => k⟩
    · exact ⟨univ,univ_mem,fun hi => (h hi).elim⟩
  choose K hk k using pick
  obtain ⟨H,hh,diag⟩ := hp.diagonal K hk
  refine ⟨_,inter_mem hh ((e A).mp ha),?_⟩
  rintro _ ⟨i,_,t,ht,sub,rfl⟩ inc
  obtain ⟨hi,a⟩ := inc (Finset.mem_insert_self _ _)
  rw [label_insert g (sub.trans inter_subset_right)]
  exact k i a t ht fun j hj => diag i hi j (inc (Finset.mem_insert_of_mem hj)).1 (sub hj).2

theorem limit (hp : IsSelective p) (e : Limits p v w) (ih : ∀ i, Coded p (w i)) :
    Coded p v := by
  by_cases same : {i | w i = v} ∈ p
  · obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem same
    exact (show w i = v from hi) ▸ ih i
  obtain ⟨D,U,hu,hd,sep⟩ := e.disjoint hp (Ultrafilter.compl_mem_iff_notMem.mpr same)
  unfold Coded at ih
  choose a Y T g c using ih
  obtain ⟨R,hr,α,r⟩ := select_ranks hp a (fun i => (c i).uniform.small)
  have pick (i : ℕ) : ∃ K ∈ p, K ⊆ Y i ∧
      (i ∈ U → ∀ t ∈ T i, (t : Set ℕ) ⊆ K → g i t ∈ D i) := by
    by_cases h : i ∈ U
    · obtain ⟨L,hl,sub⟩ := (c i).covers _ (hd i h)
      exact ⟨_,inter_mem (c i).large hl,inter_subset_left,
        fun _ t ht inc => sub t ht (inc.trans inter_subset_right)⟩
    · exact ⟨Y i,(c i).large,Subset.rfl,fun hi => (h hi).elim⟩
  choose K hk inc own using pick
  obtain ⟨H,hh,diag⟩ := hp.diagonal K hk
  let X := H ∩ U ∩ R
  have hx : X ∈ p := inter_mem (inter_mem hh hu) hr
  have high (i : ℕ) (hi : i ∈ X) : X ∩ Ioi i ⊆ K i :=
    fun j hj => diag i hi.1.1 j hj.1.1.1 hj.2
  have ix := infinite hp.1 hx
  refine ⟨α,X,join X T,label g,hx,?_,?_,cover_join hp e c X⟩
  · exact uniform_join ix (r.shrink inter_subset_right ix)
      (fun i hi => (high i hi).trans (inc i)) (fun i => (c i).uniform)
  · exact inj_join (sep.mono (show X ⊆ U from fun _ h => h.1.2)) (fun i => (c i).inj)
      (fun i hi t ht s => own i hi.1.2 t ht (s.trans (high i hi)))

theorem of_generated (hp : IsSelective p) (hg : Generated p v) : Coded p v := by
  induction hg with
  | point n => exact point p n
  | limit e _ ih => exact limit hp e ih

end Idempotent_Ultrafilters.Selective.Barrier
