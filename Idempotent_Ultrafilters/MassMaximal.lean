module

public import Idempotent_Ultrafilters.MassActiveTurn
public import Idempotent_Ultrafilters.UniverseRelMax
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.RawGather

/-!
# Maximal coherent systems of partial laws

Only the readings on the active algebra are retained at each stage.
For an internal chain of coded partial laws, compactness first produces
one charge extending all its active readings. Every finite set of labels
from the union occurs at one stage, so locality passes the requirements
to the union. Neither the union operation on laws nor the choice of
upper bounds needs to be definable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {H : V}

namespace PartialLaw

private def Agrees (M : Set V) (H p : V) (w : V → ℝ) :=
  ∀ E ∈ active M H (leftPart p), w E = tableWeight (world M H) (rightPart p) E

private def Extends (M : Set V) (H p q : V) :=
  leftPart p ⊆ leftPart q ∧ Agrees M H p (tableWeight (world M H) (rightPart q))

private theorem agrees_def (h : TransitiveZF M) (mh : H ∈ M)
    {k : ℕ} {p c : Env k → V} (hp : Term M p) (hc : Term M c) :
    Definable M fun v => Agrees M H (p v) (tableWeight (world M H) (c v)) := by
  unfold Agrees
  apply Tower.ball h (active_term h mh (hp.leftPart h))
  have mx := world_mem h mh
  exact (tableWeight_family h mx hc.weaken (first M k)).eq
    (tableWeight_family h mx (hp.rightPart h).weaken (first M k)) h

private theorem extends_def (h : TransitiveZF M) (mh : H ∈ M)
    {k : ℕ} {p q : Env k → V} (hp : Term M p) (hq : Term M q) :
    Definable M fun v => Extends M H (p v) (q v) :=
  (Tower.sub h (hp.leftPart h) (hq.leftPart h)).and (agrees_def h mh hp (hq.rightPart h))

private theorem self (p : V) : Extends M H p p :=
  ⟨fun _ e => e,fun _ _ => rfl⟩

private theorem compose {p q r : V} (pq : Extends M H p q) (qr : Extends M H q r) :
    Extends M H p r :=
  ⟨fun _ e => qr.1 (pq.1 e),fun E e =>
    (qr.2 E (active_mono M H pq.1 e)).trans (pq.2 E e)⟩

/-- Simultaneously meet finitely many requirements persistent under extension. -/
private theorem capture {C F : V} (ne : ∃ p, p ∈ C)
    (chain : ∀ p ∈ C, ∀ q ∈ C, Extends M H p q ∨ Extends M H q p)
    (fin : FiniteV F) {P : V → V → Prop}
    (up : ∀ x p q, Extends M H p q → P x p → P x q)
    (each : ∀ x ∈ F, ∃ p ∈ C, P x p) :
    ∃ p ∈ C, ∀ x ∈ F, P x p := by
  suffices aux : ∀ D : Set V, D.Finite → (∀ x ∈ D, ∃ p ∈ C, P x p) →
      ∃ p ∈ C, ∀ x ∈ D, P x p from aux _ fin each
  intro D fd
  induction D, fd using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,ep⟩ := ne
    exact fun _ => ⟨p,ep,fun _ hx => hx.elim⟩
  | @insert x D _ _ ih =>
    intro e
    obtain ⟨p,ep,hp⟩ := e x (Or.inl rfl)
    obtain ⟨q,eq,hq⟩ := ih (fun y hy => e y (Or.inr hy))
    rcases chain p ep q eq with pq|qp
    · refine ⟨q,eq,fun y hy => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl|hy
      · exact up _ _ _ pq hp
      · exact hq y hy
    · refine ⟨p,ep,fun y hy => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl|hy
      · exact hp
      · exact up _ _ _ qp (hq y hy)

private theorem joint (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    {C : V} (mc : C ∈ M) (ne : ∃ p, p ∈ C)
    (chain : ∀ p ∈ C, ∀ q ∈ C, Extends M H p q ∨ Extends M H q p)
    (law : ∀ p ∈ C, Charge M (world M H) (tableWeight (world M H) (rightPart p))) :
    ∃ w, Charge M (world M H) w ∧ ∀ p ∈ C, Agrees M H p w := by
  refine compact (P := Agrees M H) h hc mc (world_mem h mh) ?_ (agrees_def h mh) ?_
  · intro p _
    unfold Agrees
    apply Closed.ball
    exact fun _ e => Closed.eq_const (mem_cylinder.mp (mem_supported.mp e).1).1 _
  · intro F sub fin
    obtain ⟨p,ep,all⟩ := capture ne chain fin (P := Extends M H)
      (fun _ _ _ e a => compose a e) (fun x hx => ⟨x,sub hx,self x⟩)
    exact ⟨_,law p ep,fun q hq => (all q hq).2⟩

end PartialLaw

open PartialLaw

/-- Start the maximality argument above a prescribed partial law.
The cone is internal because extension compares coded weights only
on the smaller active algebra. -/
theorem maximal_above (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    {Good : V → (V → ℝ) → Prop}
    (defn : ∀ {k : ℕ} {b c : Env k → V}, Term M b → Term M c →
      Definable M fun v => Good (b v) (tableWeight (world M H) (c v)))
    (transfer : ∀ B ∈ M, B ⊆ H → ∀ w v, Charge M (world M H) w → Charge M (world M H) v →
      (∀ E ∈ M, v E = w E) → Good B w → Good B v)
    {S : V} {u : V → ℝ} (ms : S ∈ M) (ss : S ⊆ H)
    (hu : Charge M (world M H) u) (seed : Good S u)
    (close : ∀ B ∈ M, B ⊆ H → ∀ w, Charge M (world M H) w →
      (∀ F, FiniteV F → F ⊆ B → ∃ A ∈ M, F ⊆ A ∧ A ⊆ B ∧
        ∃ v, Charge M (world M H) v ∧ Good A v ∧ ∀ E ∈ active M H A, w E = v E) →
      Good B w) :
    ∃ B ∈ M, S ⊆ B ∧ B ⊆ H ∧ ∃ w, Charge M (world M H) w ∧ Good B w ∧
      (∀ E ∈ active M H S, w E = u E) ∧
      ∀ D ∈ M, B ⊆ D → D ⊆ H → ∀ v, Charge M (world M H) v → Good D v →
        (∀ E ∈ active M H B, v E = w E) → D ⊆ B := by
  have mx := world_mem h mh
  obtain ⟨T,mt,et⟩ := relation_set h (internalPower_mem h mh) (tables_mem h mx)
    (R := fun B c => Good B (tableWeight (world M H) c))
    (defn (first M 1) (first M 0).weaken)
  have unpack (p) (ep : p ∈ T) :
      leftPart p ∈ M ∧ leftPart p ⊆ H ∧
      Charge M (world M H) (tableWeight (world M H) (rightPart p)) ∧
      Good (leftPart p) (tableWeight (world M H) (rightPart p)) := by
    obtain ⟨B,eb,c,ec,g,rfl⟩ := (et _).mp ep
    obtain ⟨mb,sb⟩ := mem_internalPower.mp eb
    rw [leftPart_pair,rightPart_pair]
    exact ⟨mb,sb,(mem_tables.mp ec).2.2,g⟩
  have pack (B) (mb : B ∈ M) (sb : B ⊆ H) (w) (hw : Charge M (world M H) w)
      (g : Good B w) :
      ∃ p ∈ T, leftPart p = B ∧ ∀ E ∈ M, tableWeight (world M H) (rightPart p) E = w E := by
    obtain ⟨c,ec,eq⟩ := hw.table h mx
    have ok := transfer B mb sb _ _ hw (mem_tables.mp ec).2.2 eq g
    refine ⟨ZFSet.pair B c,(et _).mpr ⟨_,mem_internalPower.mpr ⟨mb,sb⟩,_,ec,ok,rfl⟩,?_⟩
    rw [leftPart_pair,rightPart_pair]
    exact ⟨rfl,eq⟩
  have upper (C) (mc : C ∈ M) (sub : C ⊆ T) (nc : ∃ p, p ∈ C)
      (chain : ∀ p ∈ C, ∀ q ∈ C, Extends M H p q ∨ Extends M H q p) :
      ∃ q ∈ T, ∀ p ∈ C, Extends M H p q := by
    have ok := fun p (e : p ∈ C) => unpack p (sub e)
    obtain ⟨D,md,ed⟩ := ((first M 0).leftPart h).image h mc
    let B := ZFSet.sUnion D
    have mb : B ∈ M := h.unions _ md
    have into (p) (ep : p ∈ C) : leftPart p ⊆ B :=
      fun _ e => ZFSet.mem_sUnion.mpr ⟨_,(ed _).mpr ⟨p,ep,rfl⟩,e⟩
    have fromB (x) (ex : x ∈ B) : ∃ p ∈ C, x ∈ leftPart p := by
      obtain ⟨A,ea,hx⟩ := ZFSet.mem_sUnion.mp ex
      obtain ⟨p,ep,rfl⟩ := (ed _).mp ea
      exact ⟨p,ep,hx⟩
    have sb : B ⊆ H := by
      intro x ex
      obtain ⟨p,ep,hx⟩ := fromB x ex
      exact (ok p ep).2.1 hx
    obtain ⟨w,hw,agree⟩ := joint h hc mh mc nc chain (fun p e => (ok p e).2.2.1)
    have good : Good B w := by
      apply close B mb sb w hw
      intro F fin sf
      obtain ⟨p,ep,cover⟩ := capture nc chain fin (P := fun x p => x ∈ leftPart p)
        (fun _ _ _ pq e => pq.1 e) (fun x e => fromB x (sf e))
      exact ⟨_,(ok p ep).1,fun _ e => cover _ e,into p ep,_,
        (ok p ep).2.2.1,(ok p ep).2.2.2,agree p ep⟩
    obtain ⟨q,eq,bq,equal⟩ := pack B mb sb _ hw good
    refine ⟨q,eq,fun p ep => ⟨by rw [bq]; exact into p ep,?_⟩⟩
    intro E e
    exact (equal E (mem_cylinder.mp (mem_supported.mp e).1).1).trans (agree p ep E e)
  obtain ⟨s,es,bs,prices⟩ := pack S ms ss u hu seed
  obtain ⟨U,mu,eu⟩ := (extends_def h mh (Term.param (h.transitive mt es))
    (first M 0)).separate h mt
  have ne : ∃ p, p ∈ U := ⟨s,(eu _).mpr ⟨es,self s⟩⟩
  obtain ⟨p,inU,maxP⟩ := rel_max h hc mu ne (R := Extends M H)
    (extends_def h mh) (fun p _ => self p) (fun _ _ _ _ _ _ => compose) (by
      intro C mc sub nc chain
      have through (x) (hx : x ∈ C) := (eu x).mp (sub hx)
      obtain ⟨q,eq,up⟩ := upper C mc (fun x hx => (through x hx).1) nc chain
      obtain ⟨x,hx⟩ := nc
      exact ⟨q,(eu q).mpr ⟨eq,compose (through x hx).2 (up x hx)⟩,up⟩)
  obtain ⟨ep,sp⟩ := (eu p).mp inU
  obtain ⟨mb,sb,hw,g⟩ := unpack p ep
  refine ⟨_,mb,by rw [← bs]; exact sp.1,sb,_,hw,g,?_,?_⟩
  · intro E e
    exact (sp.2 E (by rw [bs]; exact e)).trans (prices E (h.transitive (active_alg h mh ms).family e))
  intro D md inc sd v hv gv agree
  obtain ⟨q,eq,dq,equal⟩ := pack D md sd v hv gv
  have pq : Extends M H p q := by
    refine ⟨by rw [dq]; exact inc,?_⟩
    intro E e
    exact (equal E (mem_cylinder.mp (mem_supported.mp e).1).1).trans (agree E e)
  rw [← dq]
  exact (maxP q ((eu q).mpr ⟨eq,compose sp pq⟩) pq).1

/-- A partial law maximal for simultaneous extension of the label set
and preservation of all active readings. -/
theorem maximal (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    {Good : V → (V → ℝ) → Prop}
    (defn : ∀ {k : ℕ} {b c : Env k → V}, Term M b → Term M c →
      Definable M fun v => Good (b v) (tableWeight (world M H) (c v)))
    (transfer : ∀ B ∈ M, B ⊆ H → ∀ w v, Charge M (world M H) w → Charge M (world M H) v →
      (∀ E ∈ M, v E = w E) → Good B w → Good B v)
    (base : ∃ w, Charge M (world M H) w ∧ Good ∅ w)
    (close : ∀ B ∈ M, B ⊆ H → ∀ w, Charge M (world M H) w →
      (∀ F, FiniteV F → F ⊆ B → ∃ A ∈ M, F ⊆ A ∧ A ⊆ B ∧
        ∃ v, Charge M (world M H) v ∧ Good A v ∧ ∀ E ∈ active M H A, w E = v E) →
      Good B w) :
    ∃ B ∈ M, B ⊆ H ∧ ∃ w, Charge M (world M H) w ∧ Good B w ∧
      ∀ D ∈ M, B ⊆ D → D ⊆ H → ∀ v, Charge M (world M H) v → Good D v →
        (∀ E ∈ active M H B, v E = w E) → D ⊆ B := by
  obtain ⟨u,hu,seed⟩ := base
  obtain ⟨B,mb,_,sb,w,hw,g,_,best⟩ :=
    maximal_above h hc mh defn transfer h.empty (ZFSet.empty_subset H) hu seed close
  exact ⟨B,mb,sb,w,hw,g,best⟩

end Idempotent_Ultrafilters.Universe.Mass
