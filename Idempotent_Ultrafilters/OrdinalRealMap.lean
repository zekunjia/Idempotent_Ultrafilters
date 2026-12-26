module

public import Idempotent_Ultrafilters.OrdinalSeedSyntax
public import Idempotent_Ultrafilters.LeastRealModel

/-! # Uniform class maps on ordinal and real arguments

One parameter-free graph suffices for the whole ordinal-real hull.
An unused argument pair is assigned the empty set, so that the graph
is total without restricting its domain to a class of valid codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy

variable {M N S W : Set V} {k : ℕ} {x y t a : Env k → V}

namespace OrdinalSeed

theorem seed_param (h : TransitiveZF M) [IncludesNumbers S] (hx : Expr M S x) :
    Named M S (fun v => x v ∈ seedParams M) := by
  have d : Named M S (fun v => ∃ U ∈ M, x v ∈ U ∧ seedParams.Certified U) := by
    apply Named.someValue
    have u := top M S k
    apply (hx.weaken.mem u).and
    unfold seedParams.Certified seedParams.Rule
    apply u.allIn h
    have z := top M S (k+1)
    refine (ordinal_named h z).or (Named.or ?_ ?_)
    · change Named M S (fun v : Env (k+2) => ∀ b ∈ v 0, b ∈ ZFSet.omega)
      apply z.allIn h
      exact (top M S (k+2)).mem (Expr.omega h)
    · apply u.weaken.someIn h
      apply u.weaken.weaken.someIn h
      exact z.weaken.weaken.eq ((top M S (k+2)).weaken.pair (top M S (k+3)) h)
  exact d.congr fun v hv =>
    ⟨fun ⟨_,m,e,t⟩ => t.sound h m e,seedParams.certificate h (hx.closed v hv)⟩

/-- This graph uses only definable numerical constants, not the arbitrary
real or ordinal parameters that can be used by an individual presentation. -/
theorem presentation_named (h : TransitiveZF M) [IncludesNumbers S]
    (hp : Expr M S t) (hx : Expr M S x) :
    Named M S (fun v => Presents M (t v) (x v)) := by
  unfold Presents
  apply Named.someValue
  have r := top M S k
  apply (seed_param h r).and
  apply Named.someValue
  have b := top M S (k+1)
  apply (seed_param h b).and
  apply Named.someValue
  have L := top M S (k+2)
  exact (layer_test L).and
    ((hp.weaken.weaken.weaken.eq
      ((layerIndex_named h L).pair (r.weaken.weaken.pair b.weaken h) h)).and
      (points_named h r.weaken.weaken (L.union h) b.weaken hx.weaken.weaken.weaken))

def Names (M : Set V) (a t x : V) : Prop :=
  ∃ w ∈ M, Label M a w ∧ ∃ p ∈ M, SeedCode M w t p ∧ Presents M p x

theorem names_named (h : TransitiveZF M) [IncludesNumbers S]
    (ha : Expr M S a) (ht : Expr M S t) (hx : Expr M S x) :
    Named M S fun v => Names M (a v) (t v) (x v) := by
  unfold Names
  apply Named.someValue
  have w := top M S k
  apply (label_named h ha.weaken w).and
  apply Named.someValue
  have p := top M S (k+1)
  exact (seed_named h w.weaken ht.weaken.weaken p).and
    (presentation_named h p hx.weaken.weaken)

theorem Names.unique (h : TransitiveZF M) {a t x y : V}
    (e : Names M a t x) (f : Names M a t y) : x = y := by
  obtain ⟨w,mw,d,p,_,e,b⟩ := e
  obtain ⟨u,mu,g,q,_,f,c⟩ := f
  obtain rfl := Label.unique h mw mu d g
  obtain rfl := e.determined f
  exact b.unique h c

theorem covers (h : TransitiveZF M) {z : V} (hz : z ∈ hullOf M (seedParams M)) :
    ∃ a ∈ M, a.IsOrdinal ∧ ∃ X ∈ reals M, Names M a (real X) z := by
  obtain ⟨p,mp,hp,u⟩ := (presented h).mp hz
  obtain ⟨w,mw,X,mx,t⟩ := seedCode_exists h ⟨mp,hp⟩
  obtain ⟨a,ma,oa,b⟩ := exists_label h mw t.pure
  exact ⟨a,ma,oa,X,mx,w,mw,b,p,mp,t,u⟩

end OrdinalSeed

/-- A single class function. Only the parameters in S are allowed
in a definition of its graph, and every argument pair has a value. -/
structure ClassMap (M S : Set V) where
  act : V → V → V
  mem : ∀ a ∈ M, ∀ t ∈ M, act a t ∈ M
  graph : ∀ {k : ℕ} {a t x : Env k → V}, Expr M S a → Expr M S t → Expr M S x →
    Named M S fun v => act (a v) (t v) = x v

namespace ClassMap

def Onto (f : ClassMap M S) (D : V) : Prop :=
  ∀ x ∈ M, ∃ a ∈ M, a.IsOrdinal ∧ ∃ t ∈ D, f.act a t = x

theorem expr (f : ClassMap M S) (ha : Expr M S a) (ht : Expr M S t) :
    Expr M S fun v => f.act (a v) (t v) := by
  refine ⟨fun v hv => f.mem _ (ha.closed v hv) _ (ht.closed v hv),?_⟩
  exact (f.graph ha.weaken ht.weaken (top M S k)).congr fun _ _ => eq_comm

/-- Totalization of a definable, single-valued partial graph. -/
theorem totalize (h : TransitiveZF M) (P : V → V → V → Prop)
    (test : ∀ {k : ℕ} {a t x : Env k → V}, Expr M (hullOf M S) a →
      Expr M (hullOf M S) t → Expr M (hullOf M S) x →
      Named M (hullOf M S) fun v => P (a v) (t v) (x v))
    (unique : ∀ a t x y, P a t x → P a t y → x = y) :
    ∃ f : ClassMap M S, ∀ a t x, x ∈ M → P a t x → f.act a t = x := by
  classical
  let d (a t : V) := ∃ x ∈ M, P a t x
  let f (a t : V) := if e : d a t then e.choose else ∅
  have mem (a t) : f a t ∈ M := by
    unfold f
    split
    · exact Exists.choose_spec ‹d a t› |>.1
    · exact h.empty
  have ok (a t x) (mx : x ∈ M) (p : P a t x) : f a t = x := by
    have ex : d a t := ⟨x,mx,p⟩
    rw [show f a t = ex.choose from dite_eq_left ex]
    exact unique _ _ _ _ ex.choose_spec.2 p
  refine ⟨⟨f,fun a _ t _ => mem a t,?_⟩,ok⟩
  intro n a t x ha ht hx
  have lift {y : Env n → V} (hy : Expr M S y) : Expr M (hullOf M S) y :=
    ⟨hy.closed,by
      obtain ⟨l,b,m,q⟩ := hy.graph
      exact ⟨l,b,fun i => ⟨(m i).1,hull_intro (m i)⟩,q⟩⟩
  have yes := test (lift ha) (lift ht) (lift hx)
  have exist : Named M (hullOf M S) fun v => d (a v) (t v) := by
    unfold d
    apply Named.someValue
    exact test (lift ha).weaken (lift ht).weaken (top M _ n)
  let inst : IncludesNumbers (hullOf M S) := OrdinalSeed.numbers h
  have no := exist.neg.and ((Expr.numeral h 0).eq (lift hx))
  apply (yes.or no).flatten.congr
  intro v hv
  by_cases e : d (a v) (t v)
  · rw [show f (a v) (t v) = e.choose from dite_eq_left e]
    exact ⟨fun g => g.elim (unique _ _ _ _ e.choose_spec.2) (fun q => (q.1 e).elim),
      fun g => Or.inl (g ▸ e.choose_spec.2)⟩
  · rw [show f (a v) (t v) = ∅ from dite_eq_right e]
    exact ⟨fun g => g.elim (fun q => (e ⟨_,hx.closed _ hv,q⟩).elim) And.right,
      fun g => Or.inr ⟨e,g⟩⟩

theorem ordinal_real (h : TransitiveZF M) (S : Set V) :
    ∃ f : ClassMap M S, ∀ x ∈ hullOf M (seedParams M),
      ∃ a ∈ M, a.IsOrdinal ∧ ∃ t ∈ family (reals M), f.act a t = x := by
  let inst : IncludesNumbers (hullOf M S) := OrdinalSeed.numbers h
  obtain ⟨f,d⟩ := totalize (S := S) h (OrdinalSeed.Names M)
    (OrdinalSeed.names_named h) (fun _ _ _ _ => OrdinalSeed.Names.unique h)
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨a,ma,oa,X,mx,p⟩ := OrdinalSeed.covers h hx
  exact ⟨a,ma,oa,_,mem_family.mpr mx,d _ _ _ hx.1 p⟩

end ClassMap

theorem LeastRealModel.class_map (n : LeastRealModel W N) :
    ∃ f : ClassMap N ∅, f.Onto (family (reals N)) := by
  obtain ⟨f,d⟩ := ClassMap.ordinal_real n.zf ∅
  exact ⟨f,fun x hx => d x (inner_hull (show x ∈ realInner N by rwa [n.fixed]))⟩

end Idempotent_Ultrafilters.Universe
