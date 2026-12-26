module

public import Idempotent_Ultrafilters.ReflectStages
public import Idempotent_Ultrafilters.HereditaryHull
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Ordered tuples of real and ordinal parameters

The closure uses only finitely many applications of ordered pairing.
A certificate lists the roots and intermediate pairs of a construction.
Conversely every point in a certificate is generated, since both
components of an ordered pair have strictly smaller rank.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M S : Set V} {k : ℕ}

inductive Seed (M : Set V) : V → Prop where
  | ord {x : V} : x.IsOrdinal → Seed M x
  | bits {x : V} : x ∈ M → x ⊆ ZFSet.omega → Seed M x
  | ordered {x y : V} : Seed M x → Seed M y → Seed M (ZFSet.pair x y)

/-- External ordinals are harmless: an allowed parameter must also
belong to the domain of interpretation. -/
def seedParams (M : Set V) : Set V := {x | Seed M x}

namespace seedParams

variable {x y : V}

theorem empty : ∅ ∈ seedParams M := Seed.ord ZFSet.isOrdinal_empty

theorem ordinal (ho : x.IsOrdinal) : x ∈ seedParams M := Seed.ord ho

theorem real {A : Set ℕ} (ha : A ∈ reals M) : Universe.real A ∈ seedParams M :=
  Seed.bits ha (real_subset_omega A)

theorem pair : ∀ x ∈ M ∩ seedParams M, ∀ y ∈ M ∩ seedParams M,
    ZFSet.pair x y ∈ seedParams M :=
  fun _ hx _ hy => Seed.ordered hx.2 hy.2

theorem components (h : TransitiveZF M) (hp : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have hm : ({x,y} : V) ∈ M := h.transitive hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨h.transitive hm (ZFSet.mem_pair.mpr (Or.inl rfl)),
    h.transitive hm (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

theorem least {T : Set V} (h : TransitiveZF M)
    (ho : ∀ z ∈ M, z.IsOrdinal → z ∈ T)
    (hr : ∀ A ∈ reals M, Universe.real A ∈ T)
    (hp : ∀ a ∈ T, ∀ b ∈ T, ZFSet.pair a b ∈ T) : M ∩ seedParams M ⊆ T := by
  rintro x ⟨hm,hs⟩
  change Seed M x at hs
  induction hs with
  | ord hz => exact ho _ hm hz
  | bits hx hb =>
    obtain ⟨A,rfl⟩ := subset_omega_iff.mp hb
    exact hr A hx
  | ordered _ _ ih jh =>
    obtain ⟨ha,hb⟩ := components h hm
    exact hp _ (ih ha) _ (jh hb)

def Rule (u z : V) :=
  z.IsOrdinal ∨ z ⊆ ZFSet.omega ∨ ∃ a ∈ u, ∃ b ∈ u, z = ZFSet.pair a b

def Certified (u : V) := ∀ z ∈ u, Rule u z

theorem Rule.mono {u w z : V} (hr : Rule u z) (le : u ⊆ w) : Rule w z := by
  rcases hr with he|he|⟨a,ha,b,hb,e⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨_,le ha,_,le hb,e⟩)

private theorem leaf (h : TransitiveZF M) (hx : x ∈ M) (hs : x.IsOrdinal ∨ x ⊆ ZFSet.omega) :
    ∃ u ∈ M, x ∈ u ∧ Certified u := by
  refine ⟨{x},by simpa using h.pairing _ hx _ hx,ZFSet.mem_singleton.mpr rfl,?_⟩
  intro z hz
  obtain rfl := ZFSet.mem_singleton.mp hz
  exact hs.imp_right Or.inl

theorem certificate (h : TransitiveZF M) (hx : x ∈ M) (hs : x ∈ seedParams M) :
    ∃ u ∈ M, x ∈ u ∧ Certified u := by
  change Seed M x at hs
  induction hs with
  | ord he => exact leaf h hx (.inl he)
  | bits _ he => exact leaf h hx (.inr he)
  | @ordered a b _ _ ih jh =>
    obtain ⟨ha,hb⟩ := components h hx
    obtain ⟨u,hu,hau,huc⟩ := ih ha
    obtain ⟨w,hw,hbw,hwc⟩ := jh hb
    let T := insert (ZFSet.pair a b) (u ∪ w)
    have h₁ : u ⊆ T := fun _ e => ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl e))
    have h₂ : w ⊆ T := fun _ e => ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inr e))
    refine ⟨T,insert_mem h hx (Reflection.union_mem h hu hw),ZFSet.mem_insert _ _,?_⟩
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl|he
    · exact Or.inr (Or.inr ⟨_,h₁ hau,_,h₂ hbw,rfl⟩)
    rcases ZFSet.mem_union.mp he with e|e
    · exact (huc _ e).mono h₁
    · exact (hwc _ e).mono h₂

theorem Certified.sound {u : V} (hu : Certified u) (h : TransitiveZF M) (hm : u ∈ M)
    (hx : x ∈ u) : x ∈ seedParams M := by
  have wf : WellFounded (fun a b : V => a.rank < b.rank) :=
    InvImage.wf ZFSet.rank wellFounded_lt
  induction x using wf.induction with
  | h x ih =>
    rcases hu x hx with e|e|⟨a,ha,b,hb,rfl⟩
    · exact Seed.ord e
    · exact Seed.bits (h.transitive hm hx) e
    have hr : ({a,b} : V) ∈ ZFSet.pair a b := ZFSet.mem_pair.mpr (.inr rfl)
    have hl : ∀ z ∈ ({a,b} : V), z.rank < (ZFSet.pair a b).rank :=
      fun _ e => (ZFSet.rank_lt_of_mem e).trans (ZFSet.rank_lt_of_mem hr)
    exact Seed.ordered (ih _ (hl a (ZFSet.mem_pair.mpr (.inl rfl))) ha)
      (ih _ (hl b (ZFSet.mem_pair.mpr (.inr rfl))) hb)

theorem trans_test (h : TransitiveZF M) {a : Env k → V} (ha : Expr M S a) :
    Named M S (fun v => (a v).IsTransitive) := by
  change Named M S (fun v => ∀ y ∈ a v, ∀ z ∈ y, z ∈ a v)
  apply ha.allIn h
  apply (top M S k).allIn h
  exact (top M S (k+1)).mem ha.weaken.weaken

theorem ordinal_test (h : TransitiveZF M) {a : Env k → V} (ha : Expr M S a) :
    Named M S (fun v => (a v).IsOrdinal) := by
  simp only [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  apply (trans_test h ha).and
  apply ha.allIn h
  exact trans_test h (top M S k)

theorem cert_test (h : TransitiveZF M) {u : Env k → V} (ht : Expr M (seedParams M) u) :
    Named M (seedParams M) (fun v => Certified (u v)) := by
  let S := seedParams M
  have ho : ZFSet.omega ∈ M ∩ S := ⟨h.infinity,Seed.bits h.infinity (fun _ e => e)⟩
  unfold Certified Rule
  apply ht.allIn h
  have z := top M S k
  refine (ordinal_test h z).or (Named.or ?_ ?_)
  · change Named M S (fun v : Env (k+1) => ∀ b ∈ v 0, b ∈ ZFSet.omega)
    apply z.allIn h
    exact (top M S (k+1)).mem (Expr.param ho)
  · apply ht.weaken.someIn h
    apply ht.weaken.weaken.someIn h
    exact z.weaken.weaken.eq (((top M S (k+1)).weaken).pair (top M S (k+2)) h)

theorem test (h : TransitiveZF M) {x : Env k → V} (hx : Expr M (seedParams M) x) :
    Named M (seedParams M) (fun v => x v ∈ seedParams M) := by
  have ht : Named M (seedParams M) (fun v => ∃ u ∈ M, x v ∈ u ∧ Certified u) := by
    apply Named.someValue
    have u := top M (seedParams M) k
    exact (hx.weaken.mem u).and (cert_test h u)
  apply ht.congr
  exact fun v hv => ⟨fun ⟨_,hu,e,hc⟩ => hc.sound h hu e,certificate h (hx.closed v hv)⟩

/-- Pairing in the hereditary hull does not require a definition of the
whole hull: just merge the two given transitive witnesses. -/
theorem unordered_inner (h : TransitiveZF M) (hx : x ∈ inner M S) (hy : y ∈ inner M S) :
    ({x,y} : V) ∈ inner M S := by
  have hm := h.pairing _ (inner_sub hx) _ (inner_sub hy)
  have ex := hull_expr (n := 1) (inner_hull hx)
  have ey := hull_expr (n := 1) (inner_hull hy)
  have hp : ({x,y} : V) ∈ hullOf M S := ⟨hm,(top M S 0).eq (ex.unordered ey h)⟩
  obtain ⟨U,hu,hx',ht⟩ := hx
  obtain ⟨W,hw,hy',hs⟩ := hy
  let T := insert ({x,y} : V) (U ∪ W)
  have h₁ : U ⊆ T := fun _ e => ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inl e))
  have h₂ : W ⊆ T := fun _ e => ZFSet.mem_insert_of_mem _ (ZFSet.mem_union.mpr (.inr e))
  refine ⟨T,insert_mem h hm (Reflection.union_mem h hu hw),ZFSet.mem_insert _ _,?_⟩
  intro b hb
  rcases ZFSet.mem_insert_iff.mp hb with rfl|e
  · refine ⟨hp,fun z hz => ?_⟩
    rcases ZFSet.mem_pair.mp hz with rfl|rfl
    · exact h₁ hx'
    · exact h₂ hy'
  rcases ZFSet.mem_union.mp e with e'|e'
  · exact ⟨(ht _ e').1,fun _ hz => h₁ ((ht _ e').2 _ hz)⟩
  · exact ⟨(hs _ e').1,fun _ hz => h₂ ((hs _ e').2 _ hz)⟩

theorem ordered_inner (h : TransitiveZF M) (hx : x ∈ inner M S) (hy : y ∈ inner M S) :
    ZFSet.pair x y ∈ inner M S := by
  have sing : ({x} : V) ∈ inner M S := by simpa using unordered_inner h hx hx
  exact unordered_inner h sing (unordered_inner h hx hy)

theorem ordinal_inner (h : TransitiveZF M) (hx : x ∈ M) (ho : x.IsOrdinal) :
    x ∈ inner M (seedParams M) := by
  refine ⟨_,insert_mem h hx hx,ZFSet.mem_insert _ _,?_⟩
  intro b hb
  rcases ZFSet.mem_insert_iff.mp hb with rfl|e
  · exact ⟨hull_intro ⟨hx,ordinal ho⟩,fun _ hz => ZFSet.mem_insert_of_mem _ hz⟩
  · exact ⟨hull_intro ⟨h.transitive hx e,ordinal (ho.mem e)⟩,
      fun _ hz => ZFSet.mem_insert_of_mem _ (ho.mem_trans hz e)⟩

theorem bits_inner (h : TransitiveZF M) (hx : x ∈ M) (ho : x ⊆ ZFSet.omega) :
    x ∈ inner M (seedParams M) := by
  have tr : ∀ z ∈ (ZFSet.omega : V), z ⊆ ZFSet.omega := by
    intro z hz w hw
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    obtain ⟨i,_,rfl⟩ := mem_nat_iff.mp hw
    exact nat_mem_omega i
  refine ⟨_,insert_mem h hx h.infinity,ZFSet.mem_insert _ _,?_⟩
  intro b hb
  rcases ZFSet.mem_insert_iff.mp hb with rfl|e
  · exact ⟨hull_intro ⟨hx,Seed.bits hx ho⟩,fun _ hz => ZFSet.mem_insert_of_mem _ (ho hz)⟩
  · have hm := h.transitive h.infinity e
    exact ⟨hull_intro ⟨hm,Seed.bits hm (tr _ e)⟩,fun _ hz =>
      ZFSet.mem_insert_of_mem _ (tr _ e hz)⟩

theorem mem_inner (h : TransitiveZF M) (hx : x ∈ M ∩ seedParams M) :
    x ∈ inner M (seedParams M) :=
  least (T := inner M (seedParams M)) h (fun _ hm ho => ordinal_inner h hm ho)
    (fun A ha => bits_inner h ha (real_subset_omega A)) (fun _ ha _ hb => ordered_inner h ha hb) hx

end seedParams

end Idempotent_Ultrafilters.Universe
