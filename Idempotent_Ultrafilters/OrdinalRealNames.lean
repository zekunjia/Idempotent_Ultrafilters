module

public import Idempotent_Ultrafilters.OrdinalRealMap
public import Idempotent_Ultrafilters.RelativeLReals
public import Idempotent_Ultrafilters.RawMinimal

/-! # Uniform class coding through name evaluation

Valuations need only the enabled labels as a parameter. The site,
the ambient model and the ground model are not graph parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N W S : Set V} {k : ℕ} {P : Type} [Preorder P] {G : Set P}

namespace Site.Valuation

variable {H x y : Env k → V}

theorem active_named (h : TransitiveZF M) (g : Expr M S H)
    (a : Expr M S x) (b : Expr M S y) : Named M S fun v => Active (H v) (x v) (y v) := by
  unfold Active
  apply g.someIn h
  exact a.weaken.relation (top M S k) b.weaken h

theorem certified_named (h : TransitiveZF M) (g : Expr M S H)
    (a : Expr M S x) (b : Expr M S y) :
    Named M S fun v => Certified M (H v) (x v) (y v) := by
  unfold Certified
  apply Named.someValue
  have e := top M S k
  apply (e.relation a.weaken b.weaken h).and
  unfold Simulation
  apply Named.allValue
  apply Named.allValue
  have i := (top M S (k+1)).weaken
  have j := top M S (k+2)
  have r := e.weaken.weaken
  have t := g.weaken.weaken.weaken
  apply (r.relation i j h).imp
  unfold Matches
  apply Named.and
  · apply Named.allValue
    have u := top M S (k+3)
    apply (active_named h t.weaken i.weaken u).imp
    apply j.weaken.someIn h
    exact r.weaken.weaken.relation u.weaken (top M S (k+4)) h
  · apply j.allIn h
    apply Named.someValue
    have u := top M S (k+4)
    exact (active_named h t.weaken.weaken i.weaken.weaken u).and
      (r.weaken.weaken.relation u (top M S (k+3)).weaken h)

end Site.Valuation

theorem Site.value_named (Z : Site N P) (h : TransitiveZF M)
    (g : Z.labels G ∈ M ∩ S) {x y : Env k → V}
    (a : Expr M S x) (b : Expr M S y) :
    Named M S fun v => Z.value G (x v) = y v := by
  apply (Site.Valuation.certified_named h (Expr.param g) a b).congr
  intro v hv
  have mx := a.closed v hv
  exact ⟨fun d => (Z.valuation_correct h mx d).symm,fun d => d ▸
    (Z.valuation_certified h h (Set.Subset.refl M) g.1 mx).2⟩

namespace ClassMap

/-- Only the indicated subclass must be covered. -/
def Covers (f : ClassMap M S) (A : Set V) (d : V) :=
  ∀ x ∈ A, ∃ a ∈ M, a.IsOrdinal ∧ ∃ t ∈ d, f.act a t = x

theorem Covers.sub {f : ClassMap M S} {A B : Set V} {d : V}
    (p : f.Covers A d) (e : B ⊆ A) : f.Covers B d := fun x mx => p x (e mx)

theorem Covers.names (h : TransitiveZF M) (Z : Site N P)
    (g : Z.labels G ∈ M ∩ S) {f : ClassMap M S} {d : V} (p : f.Covers N d) :
    ∃ r : ClassMap M S, r.Covers (Z.ext G) d := by
  let r : ClassMap M S :=
    ⟨fun a t => Z.value G (f.act a t),
      fun a ma t mt =>
        (Z.valuation_certified h h (Set.Subset.refl M) g.1 (f.mem _ ma _ mt)).1,
      fun ha ht hx => Z.value_named h g (f.expr ha ht) hx⟩
  refine ⟨r,fun y my => ?_⟩
  obtain ⟨x,mx,rfl⟩ := (Z.mem_ext G y).mp my
  obtain ⟨a,ma,oa,t,mt,b⟩ := p x mx
  exact ⟨a,ma,oa,t,mt,congrArg (Z.value G) b⟩

end ClassMap

theorem reservoir_labels (h : TransitiveZF M) (F : Set (Reservoir M)) :
    (reservoirSite h).labels F = family (genericFamily F) := by
  ext z
  simp only [Site.labels,ZFSet.mem_range,mem_family_iff,genericFamily]
  constructor
  · exact fun ⟨q,eq⟩ => ⟨_,⟨q.val,q.property,rfl⟩,eq⟩
  · exact fun ⟨_,⟨q,hq,rfl⟩,eq⟩ => ⟨⟨q,hq⟩,eq⟩

end Idempotent_Ultrafilters.Universe
