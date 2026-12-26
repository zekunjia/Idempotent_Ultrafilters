module

public import Idempotent_Ultrafilters.LevelCollapse
public import Idempotent_Ultrafilters.RawGather

/-!
# Internality of the membership collapse

Partial simulations track exactly the members visible in the substructure.
They can be enlarged without choosing any representatives: make one table
of all certified pairs inside a transitive bound and insert the root.
Membership induction gives uniqueness even for a non-extensional domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.CountCollapse

open ForcingName Constructible Hierarchy

variable {M : Set V} {B x y z : V}

/-- Collapse using just the predecessors visible in the substructure B. -/
noncomputable abbrev π (B : V) : V → V := collapse {z | z ∈ B}

private def Sim (B : V) (r : V → V → Prop) (x y : V) :=
  (∀ a ∈ x, a ∈ B → ∃ b ∈ y, r a b) ∧ (∀ b ∈ y, ∃ a ∈ x, a ∈ B ∧ r a b)

private def Table (M : Set V) (B t : V) :=
  ∀ x ∈ M, ∀ y ∈ M, ZFSet.pair x y ∈ t → Sim B (fun a b => ZFSet.pair a b ∈ t) x y

private def Cert (M : Set V) (B x y : V) :=
  ∃ t ∈ M, ZFSet.pair x y ∈ t ∧ Table M B t

private theorem cert_def (h : TransitiveZF M) (mb : B ∈ M)
    {k : ℕ} {x y : Env k → V} (tx : Term M x) (ty : Term M y) :
    Definable M fun v => Cert M B (x v) (y v) := by
  unfold Cert
  apply exValue
  have t := first M k
  apply (t.relation tx.weaken ty.weaken h).and
  unfold Table
  apply allValue
  apply allValue
  have u := (first M (k+1)).weaken
  have v := first M (k+2)
  have r := t.weaken.weaken
  apply (r.relation u v h).imp
  unfold Sim
  apply Definable.and
  · apply Tower.ball h u
    have a := first M (k+3)
    apply (a.mem (Term.param mb)).imp
    apply Tower.bex h v.weaken
    exact r.weaken.weaken.relation a.weaken (first M (k+4)) h
  · apply Tower.ball h v
    apply Tower.bex h u.weaken
    have a := first M (k+4)
    exact (a.mem (Term.param mb)).and
      (r.weaken.weaken.relation a (first M (k+3)).weaken h)

private theorem Sim.enlarge {r t : V → V → Prop} (s : Sim B r x y)
    (e : ∀ a ∈ x, ∀ b ∈ y, r a b → t a b) : Sim B t x y := by
  constructor
  · intro a ha hb
    obtain ⟨b,hb,p⟩ := s.1 a ha hb
    exact ⟨b,hb,e _ ha _ hb p⟩
  · intro b hb
    obtain ⟨a,ha,h,p⟩ := s.2 b hb
    exact ⟨a,ha,h,e _ ha _ hb p⟩

private theorem Cert.step (c : Cert M B x y) (h : TransitiveZF M) :
    Sim B (Cert M B) x y := by
  obtain ⟨t,mt,e,q⟩ := c
  obtain ⟨mx,my⟩ := descend_pair h mt e
  exact (q x mx y my e).enlarge fun _ _ _ _ p => ⟨t,mt,p,q⟩

private theorem Cert.eq (c : Cert M B x y) (h : TransitiveZF M) :
    y = π B x := by
  induction x using ZFSet.inductionOn generalizing y with
  | h x ih =>
    have s := c.step h
    ext b
    rw [π,mem_collapse]
    constructor
    · intro hb
      obtain ⟨a,ha,hb,p⟩ := s.2 b hb
      exact ⟨a,hb,ha,(ih _ ha p).symm⟩
    · rintro ⟨a,ha,hx,rfl⟩
      obtain ⟨b,hb,p⟩ := s.1 a hx ha
      rw [ih _ hx p] at hb
      exact hb

private theorem certify (h : TransitiveZF M) (mb : B ∈ M) (mx : x ∈ M) (my : y ∈ M)
    (s : Sim B (Cert M B) x y) : Cert M B x y := by
  obtain ⟨A,mA,hx,hy,tr⟩ := transitive_container h mx my
  let r (u v : V) := (u = x ∧ v = y) ∨ Cert M B u v
  have d : Definable M (fun e : Env 2 => r (e 0) (e 1)) :=
    (((first M 1).eq (Term.param mx)).and ((Term.var M 1).eq (Term.param my))).or
      (cert_def h mb (first M 1) (Term.var M 1))
  obtain ⟨t,mt,et⟩ := relation_set h mA mA (R := r) d
  refine ⟨t,mt,(et _).mpr ⟨_,hx,_,hy,Or.inl ⟨rfl,rfl⟩,rfl⟩,?_⟩
  intro u _ v _ p
  obtain ⟨a,ha,b,hb,q,e⟩ := (et _).mp p
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  have localSim : Sim B (Cert M B) a b := by
    rcases q with ⟨rfl,rfl⟩|c
    · exact s
    · exact c.step h
  exact localSim.enlarge fun i hia j hjb c =>
    (et _).mpr ⟨i,tr _ ha i hia,j,tr _ hb j hjb,Or.inr c,rfl⟩

private theorem certified (h : TransitiveZF M) (mb : B ∈ M) (mx : x ∈ M) :
    π B x ∈ M ∧ Cert M B x (π B x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain ⟨A,mA,eA⟩ := ((first M 0).mem (Term.param mb)).separate h mx
    have child (a : V) (ha : a ∈ A) :=
      ih a ((eA _).mp ha).1 (h.transitive mA ha)
    have unique (a) (ha : a ∈ A) : ∃! b, b ∈ M ∧ Cert M B a b :=
      ⟨_,child a ha,fun _ hb => hb.2.eq h⟩
    have d := cert_def h mb (Term.var M (1 : Fin 2)) (first M 1)
    obtain ⟨D,mD,eD⟩ := d.replace h mA unique
    have e : D = π B x := by
      ext b
      rw [eD,π,mem_collapse]
      constructor
      · rintro ⟨_,a,ha,c⟩
        obtain ⟨ax,ab⟩ := (eA _).mp ha
        exact ⟨a,ab,ax,(Cert.eq c h).symm⟩
      · rintro ⟨a,ab,ax,rfl⟩
        have ha := (eA a).mpr ⟨ax,ab⟩
        exact ⟨(child a ha).1,a,ha,(child a ha).2⟩
    rw [e] at mD
    refine ⟨mD,certify h mb mx mD ⟨?_,?_⟩⟩
    · intro a ax ab
      exact ⟨π B a,collapse_of_mem ab ax,(child a ((eA a).mpr ⟨ax,ab⟩)).2⟩
    · intro b hb
      obtain ⟨a,ab,ax,rfl⟩ := mem_collapse.mp hb
      exact ⟨a,ax,ab,(child a ((eA a).mpr ⟨ax,ab⟩)).2⟩

/-- The collapse is a definable map on the whole universe, not just B. -/
theorem internal (h : TransitiveZF M) (mb : B ∈ M) : Endomap M (π B) := by
  intro k x tx
  apply Term.of_graph (fun v hv => (certified h mb (tx.closed v hv)).1)
  apply (cert_def h mb tx.weaken (first M k)).congr
  intro v hv
  have c := (certified h mb (tx.weaken.closed v hv)).2
  exact ⟨fun e => e.eq h,fun e => e.symm ▸ c⟩

/-- The entire graph of the collapse on B belongs to the universe. -/
theorem graph (h : TransitiveZF M) (mb : B ∈ M) :
    ∃ g ∈ M, ∀ z, z ∈ g ↔ ∃ x ∈ B, ZFSet.pair x (π B x) = z :=
  (internal h mb (first M 0)).graph_mem h mb

theorem mem (h : TransitiveZF M) (mb : B ∈ M) : π B B ∈ M :=
  Endomap.closed (internal h mb) mb

end Idempotent_Ultrafilters.Universe.CountCollapse
