module

public import Idempotent_Ultrafilters.FragmentTerms
public import Idempotent_Ultrafilters.RelativeLReflection
public import Idempotent_Ultrafilters.ParameterPack
public import Idempotent_Ultrafilters.ParameterHull
public import Idempotent_Ultrafilters.PureSeed

/-!
# Presentations over a bounded constructible level

The parameters defining a set in a successor stage already have
definitions from ordinal leaves. Substitute those definitions, pack
the resulting finite collection of parameters into one ordered tree,
and reflect the single defining formula to an ordinal level containing
the set and its packed parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {M S : Set V} {A Y a x : V}

/-- A definable subset has a name provided both its domain and the
parameters used in its definition have names. -/
theorem RelativeL.Defines.in_hull (d : Defines Y A) (h : TransitiveZF M)
    (hy : Y ∈ hullOf M S) (ys : ∀ y ∈ Y, y ∈ hullOf M S) : A ∈ hullOf M S := by
  apply hull_by_membership h (d.internal h hy.1)
  obtain ⟨n,φ,p,hp,eq⟩ := d
  have sub : {z | z ∈ Y} ⊆ M := fun _ e => h.transitive hy.1 e
  have dom {k : ℕ} {f : Env k → V} (hf : Expr M S f) :
      Named M S (fun v => f v ∈ {z | z ∈ Y}) := hf.mem (hull_expr hy)
  have he : ∀ i, Expr M S (fun v : Env 1 => (Fin.cons (v 0) p : Env (n+1)) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact top M S 0
    | succ j => simpa only [Fin.cons_succ] using hull_expr (n := 1) (ys _ (hp j))
  have test := Named.instantiate sub dom φ (e := fun v : Env 1 => Fin.cons (v 0) p) he
  exact (((top M S 0).mem (hull_expr hy)).and test).congr fun v _ => (eq (v 0)).symm

namespace Fragment

theorem level_named (h : TransitiveZF M) (e : Expr (fun v : Env 1 => level ∅ (v 0)))
    (ma : a ∈ M) (oa : a.IsOrdinal) : level ∅ a ∈ hullOf M {p | PureSeed p} := by
  obtain ⟨φ,ok⟩ := e.graph
  have d : Named M {p | PureSeed p} (fun v : Env 2 => v 0 = level ∅ (v 1)) :=
    ((ParameterPack.formula (M := M) φ).mono (Set.empty_subset _)).congr
      fun v hv => (at_zf ok h v hv).symm
  have t : Universe.Expr M {p | PureSeed p} (fun _ : Env 1 => a) :=
    Universe.Expr.param ⟨ma,PureSeed.ord oa⟩
  exact ⟨level_mem h h.empty ma,t.bind (d.reindex (Fin.cons 1 (fun _ : Fin 1 => 0)))⟩

theorem member_named (h : TransitiveZF M) (e : Expr (fun v : Env 1 => level ∅ (v 0)))
    (ma : a ∈ M) (oa : a.IsOrdinal) : ∀ y ∈ level ∅ a, y ∈ hullOf M {p | PureSeed p} := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro y hy
    rcases mem_level.mp hy with bad|⟨b,hb,d⟩
    · exact (ZFSet.notMem_empty _ bad).elim
    have mb := h.transitive ma hb
    have ob := oa.mem hb
    exact (mem_step.mp d).in_hull h (level_named h e mb ob) (ih b hb mb ob)

/-- One ordinal level and one ordered tree of ordinals suffice to
define a prescribed set uniquely. -/
theorem presentation (h : TransitiveZF M) (eq : build M ∅ = M)
    (e : Expr (fun v : Env 1 => level ∅ (v 0))) {x : V} (hx : x ∈ M) :
    ∃ a ∈ M, a.IsOrdinal ∧ x ∈ level ∅ a ∧ ∃ p ∈ level ∅ a, PureSeed p ∧
      ∃ φ : Formula 2, ∀ y ∈ level ∅ a,
        φ.sat {z | z ∈ level ∅ a} (Fin.cons y (fun _ : Fin 1 => p)) ↔ y = x := by
  have built : x ∈ build M ∅ := eq.symm ▸ hx
  obtain ⟨b,mb,ob,xb⟩ := built
  have name := member_named h e mb ob x xb
  have seed : (∅ : V) ∈ {p | PureSeed p} := PureSeed.ord ZFSet.isOrdinal_empty
  obtain ⟨p,⟨mp,pp⟩,φ,d⟩ := pack_named h seed
    (fun _ u _ v => PureSeed.pair u.2 v.2) name.2
  have m := h.pairing _ hx _ mp
  obtain ⟨a,ma,oa,sub,refl⟩ := reflect_level h h.empty ZFSet.isOrdinal_empty.isTransitive
    φ _ m (fun _ u => by rw [eq]; exact h.transitive m u)
  have xIn := sub (ZFSet.mem_pair.mpr (Or.inl rfl))
  have pIn := sub (ZFSet.mem_pair.mpr (Or.inr rfl))
  refine ⟨a,ma,oa,xIn,p,pIn,pp,φ,fun y hy => ?_⟩
  have r := refl (Fin.cons y (fun _ : Fin 1 => p))
    (Definable.cons_mem (M := {z | z ∈ level ∅ a}) hy (fun _ => pIn))
  rw [eq] at r
  exact r.trans (d y (h.transitive (level_mem h h.empty ma) hy)).symm

end Fragment

end Idempotent_Ultrafilters.Universe
