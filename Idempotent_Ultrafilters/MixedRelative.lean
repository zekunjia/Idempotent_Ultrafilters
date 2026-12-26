module

public import Idempotent_Ultrafilters.Mixed

/-!
# Mixed definitions over a specified real domain

The object language has all standard numbers, but its second sort need
not consist of all external sets of numbers. Both bound set variables
and set parameters range over this sort. An additional predicate is a
family, not a new sort over which the formulas can quantify.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

variable {n r : ℕ} {S S' w w' D : Family}

def Formula.evalOn (S w : Family) : {n r : ℕ} → Formula n r → Tuple n r → Prop
  | _, _, .atom a, v => a.eval v
  | _, _, .query i, v => v.2 i ∈ w
  | _, _, .neg φ, v => ¬ φ.evalOn S w v
  | _, _, .conj φ ψ, v => φ.evalOn S w v ∧ ψ.evalOn S w v
  | _, _, .exNat φ, v => ∃ k : ℕ, φ.evalOn S w (push k v.1, v.2)
  | _, _, .exSet φ, v => ∃ X ∈ S, φ.evalOn S w (v.1, push X v.2)

def DefinableOn (S w D : Family) : Prop :=
  ∃ (n r : ℕ) (φ : Formula n (r+1)) (c : Fin n → ℕ) (b : Fin r → Set ℕ),
    (∀ i, b i ∈ S) ∧ D = {X ∈ S | φ.evalOn S w (c, push X b)}

/-- Ultrafilter conditions on the indicated domain. In an application the
domain is a Boolean algebra, but several transfer lemmas need no closure
hypothesis on the domain. -/
structure FreeOn (S w : Family) : Prop where
  subset : w ⊆ S
  univ : Set.univ ∈ w
  empty : ∅ ∉ w
  upward : ∀ {X Y}, X ∈ w → Y ∈ S → X ⊆ Y → Y ∈ w
  inter : ∀ {X Y}, X ∈ w → Y ∈ w → X ∩ Y ∈ w
  either : ∀ X ∈ S, X ∈ w ∨ Xᶜ ∈ w
  free : ∀ n : ℕ, {n} ∉ w

/-- The sets tested are in S. At both occurrences on the right,
membership in w already implies membership in S for a relative filter. -/
def IdempotentOn (S w : Family) : Prop :=
  ∀ A ∈ S, A ∈ w ↔ {n | {m | m + n ∈ A} ∈ w} ∈ w

def AvoidsOn (S w : Family) : Prop :=
  ∀ D : Family, FreeOn S D → IdempotentOn S D → ¬ DefinableOn S w D

theorem self_definable_on (h : w ⊆ S) : DefinableOn S w w := by
  refine ⟨0,0,.query 0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
  ext X
  exact ⟨fun hx => ⟨h hx,hx⟩,fun hx => hx.2⟩

theorem self_fails_on (hf : FreeOn S w) (hi : IdempotentOn S w) : ¬ AvoidsOn S w :=
  fun h => h w hf hi (self_definable_on hf.subset)

theorem DefinableOn.subset (h : DefinableOn S w D) : D ⊆ S := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact fun _ hx => hx.1

theorem push_mem {b : Fin r → Set ℕ} {X : Set ℕ} (hX : X ∈ S)
    (hb : ∀ i, b i ∈ S) (i : Fin (r+1)) : push X b i ∈ S := by
  cases i using Fin.cases with
  | zero => exact hX
  | succ i => exact hb i

/-- The predicate need only agree on the common real sort. No comparison
of larger collections of families is needed to transfer satisfaction. -/
theorem Formula.evalOn_congr (φ : Formula n r) (v : Tuple n r)
    (hs : ∀ X, X ∈ S ↔ X ∈ S') (hw : ∀ X ∈ S, X ∈ w ↔ X ∈ w')
    (hv : ∀ i, v.2 i ∈ S) : φ.evalOn S w v ↔ φ.evalOn S' w' v := by
  induction φ with
  | atom => exact Iff.rfl
  | query i => exact hw _ (hv i)
  | neg _ ih => exact not_congr (ih _ hv)
  | conj _ _ ih jh => exact and_congr (ih _ hv) (jh _ hv)
  | exNat _ ih => exact exists_congr fun k => ih (push k v.1,v.2) hv
  | exSet _ ih =>
    refine exists_congr fun X => ?_
    rw [← hs]
    exact and_congr_right fun hx => ih _ (push_mem hx hv)

theorem definableOn_congr (hs : ∀ X, X ∈ S ↔ X ∈ S') (hw : ∀ X ∈ S, X ∈ w ↔ X ∈ w') :
    DefinableOn S w D ↔ DefinableOn S' w' D := by
  have hh {n r : ℕ} (φ : Formula n (r+1)) (c : Fin n → ℕ)
      (b : Fin r → Set ℕ) (hb : ∀ i, b i ∈ S) :
      {X ∈ S | φ.evalOn S w (c, push X b)} = {X ∈ S' | φ.evalOn S' w' (c, push X b)} := by
    ext X
    simp only [Set.mem_ofPred_eq,← hs]
    exact and_congr_right fun hx => φ.evalOn_congr _ hs hw (push_mem hx hb)
  constructor
  · rintro ⟨n,r,φ,c,b,hb,rfl⟩
    exact ⟨n,r,φ,c,b,fun i => (hs _).mp (hb i),hh φ c b hb⟩
  · rintro ⟨n,r,φ,c,b,hb,rfl⟩
    have h : ∀ i, b i ∈ S := fun i => (hs _).mpr (hb i)
    exact ⟨n,r,φ,c,b,h,(hh φ c b h).symm⟩

theorem avoidsOn_congr (hs : ∀ X, X ∈ S ↔ X ∈ S') (hw : ∀ X ∈ S, X ∈ w ↔ X ∈ w') :
    AvoidsOn S w ↔ AvoidsOn S' w' := by
  obtain rfl := Set.ext hs
  exact ⟨fun h _ hf hi hd => h _ hf hi ((definableOn_congr hs hw).mpr hd),
    fun h _ hf hi hd => h _ hf hi ((definableOn_congr hs hw).mp hd)⟩

theorem Formula.evalOn_univ (φ : Formula n r) (w : Family) (v : Tuple n r) :
    φ.evalOn Set.univ w v ↔ φ.eval w v := by
  induction φ with
  | atom | query => exact Iff.rfl
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | exNat _ ih => exact exists_congr fun k => ih _
  | exSet _ ih => exact exists_congr fun X => (Iff.of_eq (true_and _)).trans (ih _)

theorem definableOn_univ : DefinableOn Set.univ w D ↔ Definable w D := by
  simp [DefinableOn,Definable,Formula.evalOn_univ]

variable {U : Ultrafilter ℕ}

theorem freeOn_members : FreeOn Set.univ (members U) ↔ Free U := by
  refine ⟨fun h => h.free,fun h => ?_⟩
  exact ⟨Set.subset_univ _,Filter.univ_mem,Ultrafilter.empty_notMem,
    fun hx _ hxy => Filter.mem_of_superset hx hxy,fun hx hy => Filter.inter_mem hx hy,
    fun X _ => U.mem_or_compl_mem X,h⟩

theorem FreeOn.compl_iff {X : Set ℕ} (h : FreeOn S w) (hx : X ∈ S) :
    Xᶜ ∉ w ↔ X ∈ w := by
  refine ⟨fun hc => (h.either X hx).resolve_right hc,fun hm hc => h.empty ?_⟩
  simpa using h.inter hm hc

/-- On the full domain these are exactly the member families of actual
free ultrafilters, not just the ones obtained by an embedding. -/
theorem freeOn_univ : FreeOn Set.univ w ↔ ∃ U : Ultrafilter ℕ, Free U ∧ w = members U := by
  constructor
  · intro h
    let f : Filter ℕ :=
      { sets := w
        univ_sets := h.univ
        sets_of_superset := fun hx hxy => h.upward hx (Set.mem_univ _) hxy
        inter_sets := h.inter }
    exact ⟨Ultrafilter.ofComplNotMemIff f (fun _ => h.compl_iff (Set.mem_univ _)),h.free,rfl⟩
  · rintro ⟨U,hU,rfl⟩
    exact freeOn_members.mpr hU

theorem idempotentOn_members : IdempotentOn Set.univ (members U) ↔ Idempotent U :=
  ⟨fun h X => h X (Set.mem_univ _),fun h X _ => h X⟩

theorem avoidsOn_members : AvoidsOn Set.univ (members U) ↔ AvoidsMixed U := by
  constructor
  · exact fun h V hf hi hd => h _ (freeOn_members.mpr hf)
      (idempotentOn_members.mpr hi) (definableOn_univ.mpr hd)
  · intro h D hf hi hd
    obtain ⟨V,hV,rfl⟩ := freeOn_univ.mp hf
    exact h V hV (idempotentOn_members.mp hi) (definableOn_univ.mp hd)

end Idempotent_Ultrafilters.Mixed
