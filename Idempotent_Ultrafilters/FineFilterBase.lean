module

public import Idempotent_Ultrafilters.UniverseChoicePicks
public import Idempotent_Ultrafilters.UniverseSetTerms

/-!
# Directed families on an internal set

All sets in a basis are nonempty, and any two have a common refinement
in that basis. The maximality argument quantifies only over subfamilies
in the transitive model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fine

open ForcingName

variable {B : Set V} {F U D P x y : V}

/-- A nonempty directed family of nonempty sets. -/
structure Basis (U : V) : Prop where
  inhabited : ∃ x, x ∈ U
  proper : ∀ x ∈ U, ∃ a, a ∈ x
  refine : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, z ⊆ x ∧ z ⊆ y

/-- A proper ultrafilter on the internal subsets of a set F. -/
structure Ultra (B : Set V) (F U : V) : Prop where
  subset : ∀ {x}, x ∈ U → x ⊆ F
  univ : F ∈ U
  empty : ∅ ∉ U
  upward : ∀ {x y}, x ∈ U → y ∈ B → y ⊆ F → x ⊆ y → y ∈ U
  inter : ∀ {x y}, x ∈ U → y ∈ U → x ∩ y ∈ U
  decide : ∀ x ∈ B, x ⊆ F → x ∈ U ∨ F \ x ∈ U

theorem Ultra.nonempty (e : Ultra B F U) (hx : x ∈ U) : ∃ a, a ∈ x := by
  rcases ZFSet.eq_empty_or_nonempty x with rfl|ex
  · exact (e.empty hx).elim
  · exact ex

private theorem basis_def (h : TransitiveZF B) {k : ℕ} {u : Env k → V} (hu : Term B u) :
    Definable B fun v => Basis (u v) := by
  have d : Definable B fun v =>
      ∀ x ∈ u v, ∀ y ∈ u v, ∃ z ∈ u v, z ⊆ x ∧ z ⊆ y := by
    apply Tower.ball h hu
    apply Tower.ball h hu.weaken
    apply Tower.bex h hu.weaken.weaken
    have z := first B (k+2)
    exact (Tower.sub h z (first B k).weaken.weaken).and
      (Tower.sub h z (first B (k+1)).weaken)
  have p : Definable B fun v => ∀ x ∈ u v, ∃ a, a ∈ x := by
    apply Tower.ball h hu
    exact Tower.nonempty h (first B k)
  apply ((Tower.nonempty h hu).and (p.and d)).congr
  exact fun _ _ => ⟨fun e => ⟨e.1,e.2.1,e.2.2⟩,fun e => ⟨e.inhabited,e.proper,e.refine⟩⟩

private theorem maximal_basis (h : TransitiveZF B) (hc : InternalChoice B)
    (mp : P ∈ B) (md : D ∈ B) (sd : D ⊆ P) (d : Basis D) :
    ∃ U ∈ B, D ⊆ U ∧ U ⊆ P ∧ Basis U ∧
      ∀ C ∈ B, C ⊆ P → Basis C → U ⊆ C → C ⊆ U := by
  obtain ⟨Q,mq,eq⟩ := h.power _ mp
  obtain ⟨R,mr,er⟩ := ((Tower.sub h (Term.param md) (first B 0)).and
    (basis_def h (first B 0))).separate h mq
  have mem (x : V) : x ∈ R ↔ (x ∈ B ∧ x ⊆ P) ∧ D ⊆ x ∧ Basis x := by
    rw [er,eq]
  have chain (C) (mc : C ∈ B) (sc : C ⊆ R) (ne : ∃ a, a ∈ C) (ord : Tower.Chain C) :
      ZFSet.sUnion C ∈ R := by
    obtain ⟨a,ha⟩ := ne
    have good := fun x (hx : x ∈ C) => (mem x).mp (sc hx)
    have inU (x) (hx : x ∈ C) : x ⊆ ZFSet.sUnion C :=
      fun _ hz => ZFSet.mem_sUnion.mpr ⟨x,hx,hz⟩
    have sub : D ⊆ ZFSet.sUnion C := fun _ hz => inU a ha ((good _ ha).2.1 hz)
    refine (mem _).mpr ⟨⟨h.unions _ mc,?_⟩,sub,⟨?_,?_,?_⟩⟩
    · intro x hx
      obtain ⟨t,ht,xt⟩ := ZFSet.mem_sUnion.mp hx
      exact (good t ht).1.2 xt
    · obtain ⟨x,hx⟩ := d.inhabited
      exact ⟨x,sub hx⟩
    · intro x hx
      obtain ⟨t,ht,xt⟩ := ZFSet.mem_sUnion.mp hx
      exact (good t ht).2.2.proper x xt
    · intro x hx y hy
      obtain ⟨t,ht,xt⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨u,hu,yu⟩ := ZFSet.mem_sUnion.mp hy
      have both : ∃ b ∈ C, x ∈ b ∧ y ∈ b := by
        rcases ord t ht u hu with e|e
        · exact ⟨u,hu,e xt,yu⟩
        · exact ⟨t,ht,xt,e yu⟩
      obtain ⟨b,hb,xb,yb⟩ := both
      obtain ⟨z,hz,ez⟩ := (good b hb).2.2.refine x xb y yb
      exact ⟨z,inU b hb hz,ez⟩
  obtain ⟨u,hu,max⟩ := inclusion_max h (hc.picks h) mr
    ⟨D,(mem _).mpr ⟨⟨md,sd⟩,fun _ e => e,d⟩⟩ chain
  obtain ⟨⟨mu,su⟩,du,b⟩ := (mem _).mp hu
  exact ⟨u,mu,du,su,b,fun C mc s g e =>
    max C ((mem _).mpr ⟨⟨mc,s⟩,fun _ x => e (du x),g⟩) e⟩

/-- A maximal basis contains every internal set which meets all its
members: add all supersets of the resulting intersections at once. -/
private theorem adjoin (h : TransitiveZF B) (mp : P ∈ B)
    (ep : ∀ a, a ∈ P ↔ a ∈ B ∧ a ⊆ F)
    (mu : U ∈ B) (su : U ⊆ P) (b : Basis U)
    (max : ∀ C ∈ B, C ⊆ P → Basis C → U ⊆ C → C ⊆ U)
    (mx : x ∈ B) (sx : x ⊆ F) (meet : ∀ t ∈ U, ∃ a ∈ t, a ∈ x) : x ∈ U := by
  have test : Definable B fun v : Env 1 =>
      ∃ t ∈ U, ∀ a ∈ t, a ∈ x → a ∈ v 0 := by
    apply Tower.bex h (Term.param mu)
    apply Tower.ball h (first B 1)
    exact ((first B 2).mem (Term.param mx)).imp ((first B 2).mem (first B 0).weaken.weaken)
  obtain ⟨C,mc,ec⟩ := test.separate h mp
  have incl : U ⊆ C := fun t ht => (ec t).mpr ⟨su ht,t,ht,fun _ ha _ => ha⟩
  have xc : x ∈ C := by
    obtain ⟨t,ht⟩ := b.inhabited
    exact (ec _).mpr ⟨(ep _).mpr ⟨mx,sx⟩,t,ht,fun _ _ e => e⟩
  refine max C mc (fun _ hc => ((ec _).mp hc).1) ⟨⟨x,xc⟩,?_,?_⟩ incl xc
  · intro y hy
    obtain ⟨_,t,ht,ex⟩ := (ec _).mp hy
    obtain ⟨a,ha,ax⟩ := meet t ht
    exact ⟨a,ex a ha ax⟩
  · intro y hy z hz
    obtain ⟨_,t,ht,et⟩ := (ec _).mp hy
    obtain ⟨_,r,hr,er⟩ := (ec _).mp hz
    obtain ⟨u,hu,ut,ur⟩ := b.refine t ht r hr
    have sub : u ∩ x ⊆ F := fun _ e => sx (ZFSet.mem_inter.mp e).2
    have mem := (ep _).mpr ⟨internal_inter h (h.transitive mu hu) mx,sub⟩
    refine ⟨u ∩ x,(ec _).mpr ⟨mem,u,hu,fun _ a c => ZFSet.mem_inter.mpr ⟨a,c⟩⟩,?_,?_⟩
    · intro a ha
      obtain ⟨au,ax⟩ := ZFSet.mem_inter.mp ha
      exact et a (ut au) ax
    · intro a ha
      obtain ⟨au,ax⟩ := ZFSet.mem_inter.mp ha
      exact er a (ur au) ax

/-- Extend a directed basis to an internally coded ultrafilter. -/
theorem extend (h : TransitiveZF B) (hc : InternalChoice B) (mf : F ∈ B)
    (md : D ∈ B) (sd : ∀ x ∈ D, x ⊆ F) (d : Basis D) :
    ∃ U ∈ B, D ⊆ U ∧ Ultra B F U := by
  obtain ⟨P,mp,ep⟩ := h.power _ mf
  obtain ⟨U,mu,du,su,b,max⟩ := maximal_basis h hc mp md
    (fun x hx => (ep x).mpr ⟨h.transitive md hx,sd _ hx⟩) d
  have sub {a} (ha : a ∈ U) : a ⊆ F := ((ep _).mp (su ha)).2
  have up {a c} (ha : a ∈ U) (mc : c ∈ B) (sc : c ⊆ F) (ac : a ⊆ c) : c ∈ U := by
    apply adjoin h mp ep mu su b max mc sc
    intro t ht
    obtain ⟨r,hr,rt,ra⟩ := b.refine t ht a ha
    obtain ⟨i,hi⟩ := b.proper r hr
    exact ⟨i,rt hi,ac (ra hi)⟩
  refine ⟨U,mu,du,⟨sub,?_,?_,up,?_,?_⟩⟩
  · obtain ⟨a,ha⟩ := b.inhabited
    exact up ha mf (fun _ e => e) (sub ha)
  · intro he
    obtain ⟨i,hi⟩ := b.proper ∅ he
    exact ZFSet.notMem_empty i hi
  · intro a c ha hc'
    obtain ⟨r,hr,ra,rc⟩ := b.refine a ha c hc'
    exact up hr (internal_inter h (h.transitive mu ha) (h.transitive mu hc'))
      (fun _ e => sub ha (ZFSet.mem_inter.mp e).1)
      (fun _ e => ZFSet.mem_inter.mpr ⟨ra e,rc e⟩)
  · intro a ma sa
    by_cases no : F \ a ∈ U
    · exact Or.inr no
    left
    apply adjoin h mp ep mu su b max ma sa
    intro t ht
    by_contra hn
    exact no (up ht (internal_diff h mf ma) (fun _ e => (ZFSet.mem_sdiff.mp e).1)
      (fun i e => ZFSet.mem_sdiff.mpr ⟨sub ht e,fun ie => hn ⟨i,e,ie⟩⟩))

end Idempotent_Ultrafilters.Universe.Fine
