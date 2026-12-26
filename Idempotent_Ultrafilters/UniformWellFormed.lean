module

public import Idempotent_Ultrafilters.UniformSat

/-!
# Recognizing well-formed formula codes at variable arity

A parsing certificate lists pairs of arities and codes. Local checks
require correct atomic addresses, the exact padding of unary operators
and an increase in the arity under a binder. The certificate need not
include any depth annotations: the set-theoretic rank of the syntax
code decreases at every child.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bounded

open ForcingName Hierarchy

variable {M : Set V} {k n : ℕ} {S T r : V}

def Node (M : Set V) (S : V) (n : ℕ) (r : V) : Prop :=
  ∃ x ∈ M, ∃ y ∈ M,
    (x ∈ nat n ∧ y ∈ nat n ∧ (r = tag 0 x y ∨ r = tag 1 x y)) ∨
    (r = tag 2 x (nat 0) ∧ ZFSet.pair (nat n) x ∈ S) ∨
    (r = tag 3 x y ∧ ZFSet.pair (nat n) x ∈ S ∧ ZFSet.pair (nat n) y ∈ S) ∨
    (r = tag 4 x (nat 0) ∧ ZFSet.pair (nat (n+1)) x ∈ S)

def Grammar (M : Set V) (S : V) : Prop :=
  ∀ n : ℕ, ∀ r ∈ M, ZFSet.pair (nat n) r ∈ S → Node M S n r

def Parses (M : Set V) (n : ℕ) (r : V) : Prop :=
  ∃ S ∈ M, Grammar M S ∧ ZFSet.pair (nat n) r ∈ S

private theorem node_def (h : TransitiveZF M) {s r : Env k → V} {i : Env k → ℕ}
    (hs : Term M s) (hi : Number M i) (hr : Term M r) :
    Definable M fun v => Node M (s v) (i v) (r v) := by
  unfold Node
  apply exValue
  apply exValue
  have x := (first M k).weaken
  have y := first M (k+1)
  have j := hi.lift.lift
  have t := hs.weaken.weaken
  have a := hr.weaken.weaken
  have z := Term.param (n := k+2) (nat_mem_model h 0)
  apply Definable.or
  · exact (x.mem j).and ((y.mem j).and
      ((a.eq (tag_term h 0 x y)).or (a.eq (tag_term h 1 x y))))
  apply Definable.or
  · exact (a.eq (tag_term h 2 x z)).and (t.relation j x h)
  apply Definable.or
  · exact (a.eq (tag_term h 3 x y)).and ((t.relation j x h).and (t.relation j y h))
  exact (a.eq (tag_term h 4 x z)).and (t.relation (j.succ h) x h)

private theorem grammar_def (h : TransitiveZF M) {s : Env k → V} (hs : Term M s) :
    Definable M fun v => Grammar M (s v) := by
  unfold Grammar
  apply allNat h
  apply allValue
  have i := ((first M k).num h).lift
  have r := first M (k+1)
  have t := hs.weaken.weaken
  exact (t.relation i r h).imp (node_def h t i r)

private theorem parses_def (h : TransitiveZF M) {i : Env k → ℕ} {r : Env k → V}
    (hi : Number M i) (hr : Term M r) :
    Definable M fun v => Parses M (i v) (r v) := by
  unfold Parses
  apply exValue
  have t := first M k
  exact (grammar_def h t).and (t.relation hi.lift hr.weaken h)

private theorem Node.mono (hr : Node M S n r) (hs : S ⊆ T) : Node M T n r := by
  obtain ⟨x,hx,y,hy,a⟩ := hr
  refine ⟨x,hx,y,hy,?_⟩
  rcases a with a | ⟨e,p⟩ | ⟨e,p,q⟩ | ⟨e,p⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨e,hs p⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e,hs p,hs q⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e,hs p⟩))

private theorem parse_step (h : TransitiveZF M) (hs : S ∈ M) (g : Grammar M S)
    (φ : Formula n) (a : Node M S n (code φ)) : Parses M n (code φ) := by
  have ht := ordered_mem h (nat_mem_model h n) ((code_tag φ).mem h)
  refine ⟨_,insert_mem h ht hs,?_,ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
  have sub : S ⊆ insert (ZFSet.pair (nat n) (code φ)) S :=
    fun _ e => ZFSet.mem_insert_iff.mpr (Or.inr e)
  intro i r hr e
  rcases ZFSet.mem_insert_iff.mp e with he | he
  · obtain ⟨ei,rfl⟩ := ZFSet.pair_inj.mp he
    obtain rfl := nat_inj ei
    exact a.mono sub
  · exact (g _ _ hr he).mono sub

theorem formula_parses (h : TransitiveZF M) (φ : Formula n) :
    Parses M n (code φ) := by
  have emp : Grammar M ∅ := fun _ _ _ e => by simp at e
  induction φ with
  | eq i j =>
    exact parse_step h h.empty emp _ ⟨_,nat_mem_model h i.val,_,nat_mem_model h j.val,
      Or.inl ⟨nat_mem.mpr i.isLt,nat_mem.mpr j.isLt,Or.inl rfl⟩⟩
  | mem i j =>
    exact parse_step h h.empty emp _ ⟨_,nat_mem_model h i.val,_,nat_mem_model h j.val,
      Or.inl ⟨nat_mem.mpr i.isLt,nat_mem.mpr j.isLt,Or.inr rfl⟩⟩
  | neg ψ ih =>
    obtain ⟨S,hs,g,e⟩ := ih
    exact parse_step h hs g _ ⟨_,(code_tag ψ).mem h,_,h.empty,Or.inr (Or.inl ⟨rfl,e⟩)⟩
  | and ψ χ ih jh =>
    obtain ⟨S,hs,g,e⟩ := ih
    obtain ⟨T,ht,f,d⟩ := jh
    have hu := h.unions _ (h.pairing _ hs _ ht)
    rw [ZFSet.sUnion_pair] at hu
    have gu : Grammar M (S ∪ T) := by
      intro i r hr a
      rcases ZFSet.mem_union.mp a with b | b
      · exact (g i r hr b).mono fun _ p => ZFSet.mem_union.mpr (Or.inl p)
      · exact (f i r hr b).mono fun _ p => ZFSet.mem_union.mpr (Or.inr p)
    exact parse_step h hu gu _ ⟨_,(code_tag ψ).mem h,_,(code_tag χ).mem h,
      Or.inr (Or.inr (Or.inl ⟨rfl,ZFSet.mem_union.mpr (Or.inl e),
        ZFSet.mem_union.mpr (Or.inr d)⟩))⟩
  | ex ψ ih =>
    obtain ⟨S,hs,g,e⟩ := ih
    exact parse_step h hs g _ ⟨_,(code_tag ψ).mem h,_,h.empty,Or.inr (Or.inr (Or.inr ⟨rfl,e⟩))⟩

private theorem tag_rank (i : ℕ) (x y : V) :
    x.rank < (tag i x y).rank ∧ y.rank < (tag i x y).rank := by
  have e : ({x,y} : V) ∈ ZFSet.sUnion (ZFSet.sUnion (tag i x y)) :=
    ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_pair.mpr (Or.inr rfl),
      ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
  have lower := Site.child_lt e
  exact ⟨(ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl))).trans lower,
    (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl))).trans lower⟩

theorem parse_sound (g : Grammar M S) (hr : r ∈ M)
    (e : ZFSet.pair (nat n) r ∈ S) : ∃ φ : Formula n, code φ = r := by
  have wf : WellFounded (fun a b : V => a.rank < b.rank) :=
    InvImage.wf ZFSet.rank wellFounded_lt
  induction r using wf.induction generalizing n with
  | h r ih =>
    obtain ⟨x,hx,y,hy,t⟩ := g n r hr e
    rcases t with ⟨a,b,d⟩ | ⟨rfl,p⟩ | ⟨rfl,p,q⟩ | ⟨rfl,p⟩
    · obtain ⟨i,hi,rfl⟩ := mem_nat_iff.mp a
      obtain ⟨j,hj,rfl⟩ := mem_nat_iff.mp b
      rcases d with rfl | rfl
      · exact ⟨.eq ⟨i,hi⟩ ⟨j,hj⟩,rfl⟩
      · exact ⟨.mem ⟨i,hi⟩ ⟨j,hj⟩,rfl⟩
    · obtain ⟨φ,rfl⟩ := ih _ (tag_rank 2 x (nat 0)).1 hx p
      exact ⟨.neg φ,rfl⟩
    · obtain ⟨φ,rfl⟩ := ih _ (tag_rank 3 x y).1 hx p
      obtain ⟨ψ,rfl⟩ := ih _ (tag_rank 3 (code φ) y).2 hy q
      exact ⟨.and φ ψ,rfl⟩
    · obtain ⟨φ,rfl⟩ := ih _ (tag_rank 4 x (nat 0)).1 hx p
      exact ⟨.ex φ,rfl⟩

/-- The existence of a formula of a given arity with a specified code is
uniformly first-order definable, with both inputs free to vary. -/
theorem wellFormed_def (h : TransitiveZF M) {i : Env k → ℕ} {r : Env k → V}
    (hi : Number M i) (hr : Term M r) :
    Definable M fun v => ∃ φ : Formula (i v), code φ = r v := by
  apply (parses_def h hi hr).congr
  intro v hv
  constructor
  · rintro ⟨S,_,g,e⟩
    exact parse_sound g (hr.closed v hv) e
  · rintro ⟨φ,e⟩
    rw [← e]
    exact formula_parses h φ

end Idempotent_Ultrafilters.Universe.Bounded
