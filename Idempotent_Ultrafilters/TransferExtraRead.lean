module

public import Idempotent_Ultrafilters.TransferExtraGeneric

/-! # Recovering all generated Boolean decisions from the initial answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Rel

variable {M N : Set V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {W R b A F : V}

theorem query_rebase (h : TransitiveZF M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (R z : V) : (S.rebase h hn sub).queryNeg R z = S.queryNeg R z := by
  let T := S.rebase h hn sub
  have e : T.down (T.region R z) = S.down (S.region R z) := by
    ext x
    by_cases v : x ∈ S.carrier
    · obtain ⟨p,rfl⟩ := (S.elements _).mp v
      exact (T.code_down _ p).trans (show _ ↔ _ by
        simp only [T,code_region,S.code_down]; rfl)
    · exact iff_of_false (fun hx => v (ZFSet.mem_sep.mp hx).1)
        (fun hx => v (ZFSet.mem_sep.mp hx).1)
  unfold queryNeg
  rw [S.misses_rebase h hn sub,e]

theorem query_term (h : TransitiveZF M) (mr : R ∈ M)
    {k : ℕ} {z : Env k → V} (t : Term M z) :
    Term M (fun v => S.queryNeg R (z v)) :=
  S.misses_term h (S.down_term h (S.region_term h (Term.param mr) t))

/-- Ground collections only: one must not close under arbitrary unions
available in the larger model. -/
def supported (W R : V) := ZFSet.sep (S.Built W R) (internalPower M S.carrier)

theorem supported_mem (h : TransitiveZF M) (mw : W ∈ M) (mr : R ∈ M) :
    S.supported W R ∈ M :=
  ((Term.param (internalPower_mem h S.inside)).comprehend h (fun _ => S.Built W R)
    (derivable_def h (S.buildRule_def h mw mr) (first M 0))).closed
      Fin.elim0 (fun i => Fin.elim0 i)

theorem mem_supported : A ∈ S.supported W R ↔ S.Built W R A :=
  ⟨fun e => (ZFSet.mem_sep.mp e).2,fun e =>
    ZFSet.mem_sep.mpr ⟨mem_internalPower.mpr ⟨e.mem,(S.built_props e).1⟩,e⟩⟩

/-- Rules derive positive events only. A negative answer is recorded by
deriving the complementary event. -/
def readRule (W R b A F : V) :=
  (∃ z ∈ W, (z ∉ b ∧ A = S.queryNeg R z) ∨
    (z ∈ b ∧ A = S.misses (S.queryNeg R z))) ∨
  ∃ Y ∈ internalPower M (S.supported W R),
    (A = S.misses (ZFSet.sUnion Y) ∧ ∀ a ∈ Y, S.misses a ∈ F) ∨
    (A = S.misses (S.misses (ZFSet.sUnion Y)) ∧ ∃ a ∈ Y, a ∈ F)

abbrev ReadOut (N : Set V) (W R b : V) := Derivable N (S.readRule W R b)

theorem readRule_def (h : TransitiveZF M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (mw : W ∈ M) (mr : R ∈ M) (mb : b ∈ N) :
    Definable N (fun v : Env 2 => S.readRule W R b (v 0) (v 1)) := by
  let T := S.rebase h hn sub
  have op {k : ℕ} {a : Env k → V} (t : Term N a) :
      Term N (fun v => S.misses (a v)) := by
    simpa only [T,S.misses_rebase h hn sub] using T.misses_term hn t
  have q := T.query_term hn (sub mr) (first N 2)
  simp only [T,S.query_rebase h hn sub] at q
  let a := (first N 1).weaken
  let f := (first N 0).weaken.weaken
  let y := first N 2
  apply Definable.or
  · apply Tower.bex hn (Term.param (sub mw))
    have i := y.mem (Term.param mb)
    exact (i.neg.and (a.eq q)).or (i.and (a.eq (op q)))
  · apply Tower.bex hn (Term.param (sub (internalPower_mem h (S.supported_mem h mw mr))))
    let u := op (Tower.unionTerm hn y)
    apply Definable.or
    · exact (a.eq u).and (Tower.ball hn y _ ((op (first N 3)).mem f.weaken))
    · exact (a.eq (op u)).and (Tower.bex hn y _ ((first N 3).mem f.weaken))

def QueryAnswers (G : Set P) (W R b : V) :=
  ∀ z ∈ W, S.occurs G (S.queryNeg R z) ↔ z ∉ b

theorem read_sound (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (mw : W ∈ M) (mr : R ∈ M) (u : S.QueryAnswers G W R b)
    (d : S.ReadOut N W R b A) : S.occurs G A := by
  have neg {x} (t : S.Built W R x) :=
    S.occurs_misses h hg t.mem (S.built_props t).2.1
  induction d with
  | @derive x f _ _ r _ ih =>
    rcases r with ⟨z,hz,⟨hn,rfl⟩|⟨hy,rfl⟩⟩|⟨Y,my,t⟩
    · exact (u z hz).mpr hn
    · exact (neg (S.build_query h mw mr hz)).mpr (fun e => (u z hz).mp e hy)
    obtain ⟨yM,ys⟩ := mem_internalPower.mp my
    have g : ∀ y ∈ Y, S.Built W R y := fun _ hy => S.mem_supported.mp (ys hy)
    rcases t with ⟨rfl,m⟩ | ⟨rfl,y,hy,m⟩
    · apply (S.occurs_nor h hg yM g).mpr
      rintro ⟨a,ha,ea⟩
      exact (neg (g a ha)).mp (ih _ (m a ha)) ea
    · exact (neg (S.build_nor h yM g)).mpr fun t =>
        (S.occurs_nor h hg yM g).mp t ⟨y,hy,ih y m⟩

theorem read_complete (h : TransitiveZF M) (sub : M ⊆ N) (hg : S.GroundGeneric G)
    (u : S.QueryAnswers G W R b) (d : S.Built W R A) :
    (S.occurs G A → S.ReadOut N W R b A) ∧
    (¬ S.occurs G A → S.ReadOut N W R b (S.misses A)) := by
  induction d with
  | @derive x f mx mf r df ih =>
    have nx := sub mx
    have nn := sub (S.misses_mem h mx)
    rcases r with ⟨_,z,hz,rfl⟩ | rfl
    · have empty : ∀ y ∈ (∅ : V), S.ReadOut N W R b y :=
        fun y hy => (ZFSet.notMem_empty y hy).elim
      exact ⟨fun e => .derive nx (sub h.empty)
        (Or.inl ⟨z,hz,Or.inl ⟨(u z hz).mp e,rfl⟩⟩) empty,
        fun e => .derive nn (sub h.empty)
        (Or.inl ⟨z,hz,Or.inr ⟨Classical.byContradiction (e ∘ (u z hz).mpr),rfl⟩⟩) empty⟩
    have t : f ∈ internalPower M (S.supported W R) :=
      mem_internalPower.mpr ⟨mf,fun _ hy => S.mem_supported.mpr (df _ hy)⟩
    constructor
    · intro e
      have v := (S.occurs_nor h hg mf df).mp e
      obtain ⟨y,my,ey⟩ := (S.misses_term h (first M 0)).image h mf
      apply Derivable.derive nx (sub my) (Or.inr ⟨f,t,Or.inl
        ⟨rfl,fun a ha => (ey _).mpr ⟨a,ha,rfl⟩⟩⟩)
      intro a ha
      obtain ⟨z,hz,rfl⟩ := (ey a).mp ha
      exact (ih z hz).2 (fun i => v ⟨z,hz,i⟩)
    · intro e
      obtain ⟨z,hz,i⟩ := not_not.mp ((S.occurs_nor h hg mf df).not.mp e)
      refine .derive nn (sub (insert_mem h (df z hz).mem h.empty))
        (Or.inr ⟨f,t,Or.inr ⟨rfl,z,hz,ZFSet.mem_insert _ _⟩⟩) ?_
      intro a ha
      obtain rfl := ZFSet.mem_singleton.mp ha
      exact (ih _ hz).1 i

theorem projection_internal (h : TransitiveZF M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (hg : S.GroundGeneric G) (mw : W ∈ M) (mr : R ∈ M) (mb : b ∈ N)
    (u : S.QueryAnswers G W R b) :
    (S.subsite h mw mr).labels (S.projection G W R) ∈ N := by
  obtain ⟨x,mx,ex⟩ := derivable_set hn (S.readRule_def h hn sub mw mr mb)
    (sub (S.supported_mem h mw mr))
  have e : (S.subsite h mw mr).labels (S.projection G W R) = x := by
    ext a
    rw [S.project_iff h mw mr,ex,S.mem_supported]
    exact and_congr_right fun t => ⟨(S.read_complete h sub hg u t).1,S.read_sound h hg mw mr u⟩
  rwa [e]

end Idempotent_Ultrafilters.Universe.Site
