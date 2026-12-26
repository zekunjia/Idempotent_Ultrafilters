module

public import Idempotent_Ultrafilters.RawSite
public import Idempotent_Ultrafilters.RawAsserts
public import Idempotent_Ultrafilters.UniverseCatalogue

/-! # Recursive decoding of all sets as names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

abbrev subs (x : V) := ZFSet.sUnion (ZFSet.sUnion x)

noncomputable abbrev arg (x : V) (i : Shrink.{0} (subs x)) : subs x :=
  (equivShrink.{0} (subs x)).symm i

abbrev Edges (x : V) :=
  Σ p : P, {i : Shrink.{0} (subs x) // ZFSet.pair (S.code p) (arg x i).val ∈ x}

noncomputable abbrev target {x : V} (i : S.Edges x) := (arg x i.2.val).val

theorem wf : WellFounded (fun a b : V => a.rank < b.rank) :=
  InvImage.wf ZFSet.rank wellFounded_lt

theorem descending {x : V} (i : S.Edges x) : (S.target i).rank < x.rank :=
  child_lt (arg x i.2.val).property

noncomputable def unpack : V → Name P :=
  wf.fix fun x f => ⟨S.Edges x,Sigma.fst,fun i => f (S.target i) (S.descending i)⟩

theorem unpack_eq (x : V) :
    S.unpack x = ⟨S.Edges x,Sigma.fst,fun i => S.unpack (S.target i)⟩ := by
  unfold unpack
  rw [WellFounded.fix_eq]

theorem edge {x : V} (i : S.Edges x) :
    ZFSet.pair (S.code i.1) (S.target i) ∈ x := i.2.property

theorem get {x y : V} {p : P} (e : ZFSet.pair (S.code p) y ∈ x) :
    ∃ i : S.Edges x, i.1 = p ∧ S.target i = y := by
  let j := equivShrink.{0} (subs x) ⟨y,child e⟩
  have he : (arg x j).val = y := by simp [j,arg]
  exact ⟨⟨p,j,by rw [he]; exact e⟩,rfl,he⟩

noncomputable def names : Set (Name P) := S.unpack '' M

theorem hereditary (h : TransitiveZF M) : Hereditary S.names := by
  rintro _ ⟨x,hx,rfl⟩
  rw [S.unpack_eq x]
  intro i
  exact ⟨_,child_inside h hx (S.edge i),rfl⟩

theorem names_countable (hm : M.Countable) : S.names.Countable :=
  hm.image _

noncomputable def value (G : Set P) (x : V) := (S.unpack x).val G

theorem mem_value (G : Set P) (x z : V) :
    z ∈ S.value G x ↔ ∃ p ∈ G, ∃ y, ZFSet.pair (S.code p) y ∈ x ∧ S.value G y = z := by
  unfold value
  rw [S.unpack_eq x,Name.mem_val]
  constructor
  · rintro ⟨i,hp,he⟩
    exact ⟨_,hp,_,S.edge i,he⟩
  · rintro ⟨p,hp,y,hy,he⟩
    obtain ⟨i,rfl,rfl⟩ := S.get hy
    exact ⟨i,hp,he⟩

noncomputable def ext (G : Set P) := Formula.model S.names G

theorem mem_ext (G : Set P) (z : V) :
    z ∈ S.ext G ↔ ∃ x ∈ M, S.value G x = z := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,he⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
end Idempotent_Ultrafilters.Universe.Site
