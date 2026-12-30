module

public import Idempotent_Ultrafilters.FefermanSeed
public import Idempotent_Ultrafilters.InnerCover

/-!
# Ordinals and a distinguished transitive seed

Finite tuples may use an ordinal, the seed itself, or an element of
the seed. The corresponding hereditary hull contains the relative
constructible hierarchy. This is useful when the ambient universe has
more reals than are in the seed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Hierarchy

variable {W : Set V} {R x y : V}

def base (R x : V) := x.IsOrdinal ∨ x = R ∨ x ∈ R

def certificate (R u : V) :=
  ∀ z ∈ u, base R z ∨ ∃ a ∈ u, ∃ b ∈ u, z = ZFSet.pair a b

def parameters (W : Set V) (R : V) : Set V :=
  {x | ∃ u ∈ W, x ∈ u ∧ certificate R u}

namespace parameters

theorem leaf (w : TransitiveZF W) (mx : x ∈ W) (e : base R x) : x ∈ parameters W R := by
  refine ⟨{x},by simpa using w.pairing _ mx _ mx,ZFSet.mem_singleton.mpr rfl,?_⟩
  intro z hz
  obtain rfl := ZFSet.mem_singleton.mp hz
  exact .inl e

theorem ordinal (w : TransitiveZF W) (mx : x ∈ W) (ox : x.IsOrdinal) :
    x ∈ parameters W R :=
  leaf w mx (.inl ox)

theorem numbers (w : TransitiveZF W) : IncludesNumbers (parameters W R) :=
  ⟨ordinal w w.infinity omega_ordinal,
    fun n => ordinal w (nat_mem_model w n) (omega_ordinal.mem (nat_mem_omega n))⟩

theorem pair (w : TransitiveZF W) : ∀ x ∈ W ∩ parameters W R,
    ∀ y ∈ W ∩ parameters W R, ZFSet.pair x y ∈ parameters W R := by
  rintro x ⟨mx,u,mu,hx,eu⟩ y ⟨my,v,mv,hy,ev⟩
  let T := insert (ZFSet.pair x y) (u ∪ v)
  have l : u ⊆ T := fun _ hz => ZFSet.mem_insert_of_mem _ (left_le _ _ hz)
  have r : v ⊆ T := fun _ hz => ZFSet.mem_insert_of_mem _ (right_le _ _ hz)
  have lift {a z : V} (e : certificate R a) (sa : a ⊆ T) (hz : z ∈ a) :
      base R z ∨ ∃ b ∈ T, ∃ c ∈ T, z = ZFSet.pair b c := by
    rcases e _ hz with b|⟨p,hp,q,hq,eq⟩
    · exact .inl b
    · exact .inr ⟨_,sa hp,_,sa hq,eq⟩
  refine ⟨T,insert_mem w (ordered_mem w mx my) (Reflection.union_mem w mu mv),
    ZFSet.mem_insert _ _,fun z hz => ?_⟩
  rcases ZFSet.mem_insert_iff.mp hz with rfl|h
  · exact .inr ⟨_,l hx,_,r hy,rfl⟩
  exact (ZFSet.mem_union.mp h).elim (lift eu l) (lift ev r)

theorem test (w : TransitiveZF W) (mr : R ∈ W) {k : ℕ} {f : Env k → V}
    (e : Expr W (parameters W R) f) :
    Named W (parameters W R) (fun v => f v ∈ parameters W R) := by
  let S := parameters W R
  have root : R ∈ W ∩ S := ⟨mr,leaf w mr (.inr (.inl rfl))⟩
  change Named W S (fun v => ∃ u ∈ W, f v ∈ u ∧ certificate R u)
  apply Named.someValue
  have u := top W S k
  apply (e.weaken.mem u).and
  unfold certificate base
  apply u.allIn w
  have z := top W S (k+1)
  apply ((seedParams.ordinal_test w z).or
    ((z.eq (Expr.param root)).or (z.mem (Expr.param root)))).or
  apply u.weaken.someIn w
  apply u.weaken.weaken.someIn w
  exact z.weaken.weaken.eq (((top W S (k+2)).weaken).pair (top W S (k+3)) w)

theorem visible (w : TransitiveZF W) (mr : R ∈ W) : Visible W (parameters W R) := by
  let S := parameters W R
  let inst : IncludesNumbers S := numbers w
  have d : Named W S (fun v : Env 1 =>
      ∃ r ∈ W, r ∈ S ∧ ∃ a ∈ W, a ∈ S ∧ ∃ L ∈ W,
        Layer W L ∧ Points W r (ZFSet.sUnion L) a (v 0)) := by
    apply Named.someValue
    have r := top W S 1
    apply (test w mr r).and
    apply Named.someValue
    have a := top W S 2
    apply (test w mr a).and
    apply Named.someValue
    have L := top W S 3
    exact (layer_test L).and
      (points_named w r.weaken.weaken (L.union w) a.weaken (top W S 0).weaken.weaken.weaken)
  apply d.congr
  intro v _
  constructor
  · rintro ⟨r,mr',sr,a,ma,sa,L,_,hl,e⟩
    have named := layer_named w (S := S) (fun _ m o => ordinal w m o) hl
    have hu := (hull_expr (n := 1) named).union w
    exact e.in_hull w (hull_intro ⟨mr',sr⟩)
      ⟨w.unions _ (hl.mem w),(top W S 0).eq hu⟩ (hull_intro ⟨ma,sa⟩)
  · intro hx
    obtain ⟨a,ha,φ,defn⟩ := pack_named w (S := S) (ordinal w w.empty ZFSet.isOrdinal_empty)
      (pair w) hx.2
    obtain ⟨Y,hy,hm,he,L,hl,rfl⟩ := reflect_formula w φ (w.pairing _ hx.1 _ ha.1)
    have tr {y z : V} (my : y ∈ ZFSet.sUnion L) (hz : z ∈ y) : z ∈ ZFSet.sUnion L := by
      obtain ⟨t,ht,hyt⟩ := ZFSet.mem_sUnion.mp my
      exact ZFSet.mem_sUnion.mpr ⟨y,hl.transitive w ht hyt,hz⟩
    have xv := tr hm (ZFSet.mem_pair.mpr (Or.inl rfl))
    have av := tr hm (ZFSet.mem_pair.mpr (Or.inr rfl))
    obtain ⟨r,tag,read⟩ := localTruth_tag φ
    have allowed {b : V} (t : Bounded.Tag b) : b ∈ S := by
      induction t with
      | number i => exact inst.small i
      | pair ta tb p q => exact pair w _ ⟨ta.mem w,p⟩ _ ⟨tb.mem w,q⟩
    have eq (y : V) (my : y ∈ ZFSet.sUnion L) :
        localTruth W r (ZFSet.sUnion L) y a ↔ y = v 0 :=
      (read W w _ hy _ my _ av).trans
        ((he _ (Definable.cons_mem my (fun _ => av))).trans (defn _ (w.transitive hy my)).symm)
    exact ⟨r,tag.mem w,allowed tag,a,ha.1,ha.2,L,hl.mem w,hl,
      xv,(eq _ xv).mpr rfl,fun y my => (eq y my).mp⟩

theorem ord_inner (w : TransitiveZF W) (mx : x ∈ W) (ox : x.IsOrdinal) :
    x ∈ inner W (parameters W R) := by
  refine ⟨_,insert_mem w mx mx,ZFSet.mem_insert _ _,?_⟩
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl|e
  · exact ⟨hull_intro ⟨mx,ordinal w mx ox⟩,fun _ hy => ZFSet.mem_insert_of_mem _ hy⟩
  · have mz := w.transitive mx e
    exact ⟨hull_intro ⟨mz,ordinal w mz (ox.mem e)⟩,
      fun _ hy => ZFSet.mem_insert_of_mem _ (ox.mem_trans hy e)⟩

theorem contains (w : TransitiveZF W) (mr : R ∈ W) (tr : R.IsTransitive) :
    RelativeL.build W R ⊆ inner W (parameters W R) := by
  have vi := visible w mr
  have z := vi.transitiveZF w (ord_inner w w.infinity omega_ordinal)
  apply RelativeL.minimal z _ (fun _ m o => ord_inner w m o)
  refine ⟨_,insert_mem w mr mr,ZFSet.mem_insert _ _,fun b hb => ?_⟩
  rcases ZFSet.mem_insert_iff.mp hb with rfl|e
  · exact ⟨hull_intro ⟨mr,leaf w mr (.inr (.inl rfl))⟩,fun _ ht => ZFSet.mem_insert_of_mem _ ht⟩
  · have mb := w.transitive mr e
    exact ⟨hull_intro ⟨mb,leaf w mb (.inr (.inr e))⟩,
      fun _ ht => ZFSet.mem_insert_of_mem _ (tr _ e ht)⟩

end parameters

open Collapse

variable {M : Set V} {G H : Set (P rows)} {h : TransitiveZF M}

theorem parameters.local_name (v : View h G H)
    (hx : x ∈ parameters ((cohen h).ext G) (seed h G)) :
    LocalName h G H x := by
  obtain ⟨t,mt,hx,e⟩ := hx
  induction x using Site.wf.induction with
  | h z ih =>
    rcases e z hx with (ord|rfl|mem)|⟨p,hp,q,hq,rfl⟩
    · have mz := ((cohen h).generic_extension h v.generic).transitive
        (v.outer.symm ▸ mt) hx
      exact of_fixed v (((cohen h).ordinals h v.generic.1 _ ord).mp mz)
    · exact seed_name v
    · exact element_name v mem
    · have m : ({p,q} : V) ∈ ZFSet.pair p q := ZFSet.mem_pair.mpr (.inr rfl)
      have lt {a : V} (ha : a ∈ ({p,q} : V)) :
          a.rank < (ZFSet.pair p q).rank :=
        (ZFSet.rank_lt_of_mem ha).trans (ZFSet.rank_lt_of_mem m)
      exact (ih _ (lt (ZFSet.mem_pair.mpr (.inl rfl))) hp).pair
        (ih _ (lt (ZFSet.mem_pair.mpr (.inr rfl))) hq) v

/-- Every element has a finitely supported ground name in *each*
presentation of the full extension with this seed. -/
theorem supported_name (hg : (cohen h).GroundGeneric G) (v : View h G H)
    (hx : x ∈ model h G) : LocalName h G H x := by
  have w := (cohen h).generic_extension h hg
  have allowed := parameters.contains w (seed_mem h hg) (seed_transitive h hg)
  have hu := inner_hull (allowed hx)
  obtain ⟨z,hz,φ,e⟩ := pack_named w (parameters.ordinal w w.empty ZFSet.isOrdinal_empty)
    (parameters.pair w) hu.2
  apply define v (v.outer.symm ▸ hu.1) (parameters.local_name v hz.2) φ
  rw [v.outer]
  exact e

end Idempotent_Ultrafilters.Universe.Feferman
