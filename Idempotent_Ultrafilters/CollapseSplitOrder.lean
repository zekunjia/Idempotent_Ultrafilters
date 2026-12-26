module

public import Idempotent_Ultrafilters.CollapseRestrict

/-!
# Splitting the collapse order on a disjoint union of row sets

The inverse to the pair of restrictions is union. Disjointness rules
out any disagreement at a key. Both coordinate projections of a filter
coincide with its respective traces, not merely with a dense subset.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Split

open ForcingName

variable {K a b : V}

theorem row_union (e : K = a ∪ b) {z : V} : Row K z ↔ Row a z ∨ Row b z := by
  rw [e]
  constructor
  · rintro ⟨X,hx,he⟩
    rcases ZFSet.mem_union.mp hx with hx|hx
    · exact .inl ⟨X,hx,he⟩
    · exact .inr ⟨X,hx,he⟩
  · rintro (⟨X,hx,he⟩|⟨X,hx,he⟩)
    · exact ⟨X,ZFSet.mem_union.mpr (.inl hx),he⟩
    · exact ⟨X,ZFSet.mem_union.mpr (.inr hx),he⟩

theorem row_key {u y : V} (hr : Row a (ZFSet.pair u y)) : ∃ X ∈ a, ∃ i, u = ZFSet.pair X i := by
  obtain ⟨X,hx,i,_,_,_,e⟩ := hr
  exact ⟨X,hx,i,(ZFSet.pair_inj.mp e).1.symm⟩

theorem no_key (hd : ∀ X ∈ a, X ∉ b) {u y z : V}
    (h₁ : Row a (ZFSet.pair u y)) (h₂ : Row b (ZFSet.pair u z)) : False := by
  obtain ⟨X,hx,i,rfl⟩ := row_key h₁
  obtain ⟨Y,hy,_,e⟩ := row_key h₂
  exact hd X hx ((ZFSet.pair_inj.mp e).1.symm ▸ hy)

theorem no_row (hd : ∀ X ∈ a, X ∉ b) {z : V} (h₁ : Row a z) (h₂ : Row b z) : False := by
  obtain ⟨X,hx,i,hi,y,hy,rfl⟩ := h₁
  exact no_key hd (y := y) ⟨X,hx,i,hi,y,hy,rfl⟩ h₂

def join (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (p : Condition a) (q : Condition b) :
    Condition K where
  val := p.val ∪ q.val
  fin := (p.fin.union q.fin).subset (fun _ hz => ZFSet.mem_union.mp hz)
  graph := by
    intro u y z hy hz
    rcases ZFSet.mem_union.mp hy with ey|ey <;>
      rcases ZFSet.mem_union.mp hz with ez|ez
    · exact p.graph ey ez
    · exact (no_key hd (p.row _ ey) (q.row _ ez)).elim
    · exact (no_key hd (p.row _ ez) (q.row _ ey)).elim
    · exact q.graph ey ez
  row := fun _ hz => (row_union e).mpr ((ZFSet.mem_union.mp hz).imp (p.row _) (q.row _))

theorem join_restrict (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (p : Condition K) :
    join e hd (p.restrict a) (p.restrict b) = p := by
  apply Condition.inj
  ext z
  rw [join,ZFSet.mem_union,Condition.mem_restrict,Condition.mem_restrict]
  exact ⟨fun e => e.elim And.left And.left,fun hz =>
    ((row_union e).mp (p.row _ hz)).imp (fun hr => ⟨hz,hr⟩) (fun hr => ⟨hz,hr⟩)⟩

theorem restrict_join (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (p : Condition a) (q : Condition b) :
    ((join e hd p q).restrict a, (join e hd p q).restrict b) = (p,q) := by
  apply Prod.ext <;> apply Condition.inj <;> ext z
  · change z ∈ ((join e hd p q).restrict a).val ↔ z ∈ p.val
    rw [Condition.mem_restrict,join,ZFSet.mem_union]
    exact ⟨fun he => he.1.resolve_right fun hz => no_row hd he.2 (q.row _ hz),
      fun hz => ⟨Or.inl hz,p.row _ hz⟩⟩
  · change z ∈ ((join e hd p q).restrict b).val ↔ z ∈ q.val
    rw [Condition.mem_restrict,join,ZFSet.mem_union]
    exact ⟨fun he => he.1.resolve_left fun hz => no_row hd (p.row _ hz) he.2,
      fun hz => ⟨Or.inr hz,q.row _ hz⟩⟩

def condIso (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) : Condition K ≃o Condition a × Condition b where
  toFun p := (p.restrict a,p.restrict b)
  invFun q := join e hd q.1 q.2
  left_inv := join_restrict e hd
  right_inv q := restrict_join e hd q.1 q.2
  map_rel_iff' := by
    intro p q
    change (p.restrict a ≤ q.restrict a ∧ p.restrict b ≤ q.restrict b) ↔ p ≤ q
    rw [← p.restricted_le,← p.restricted_le]
    constructor
    · rintro ⟨hl,hr⟩ z hz
      rcases (row_union e).mp (q.row z hz) with h|h
      · exact hl ((q.mem_restrict z).mpr ⟨hz,h⟩)
      · exact hr ((q.mem_restrict z).mpr ⟨hz,h⟩)
    · exact fun hpq => ⟨fun _ hz => hpq ((q.mem_restrict _).mp hz).1,
        fun _ hz => hpq ((q.mem_restrict _).mp hz).1⟩

noncomputable def splitIso (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) :
    P K ≃o P a × P b :=
  ((iso K).trans (condIso e hd)).trans ((iso a).symm.prodCongr (iso b).symm)

theorem left (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (p : P K) :
    decode a (splitIso e hd p).1 = (decode K p).restrict a :=
  (decode a).apply_symm_apply _

theorem right (e : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (p : P K) :
    decode b (splitIso e hd p).2 = (decode K p).restrict b :=
  (decode b).apply_symm_apply _

theorem project (sub : a ⊆ K) (u : P K → P a)
    (hu : ∀ p, decode a (u p) = (decode K p).restrict a)
    {G : Set (P K)} (hg : IsFilter G) : u '' G = trace a G := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine (mem_trace sub hg _).mpr ⟨_,hq,?_⟩
    rw [hu]
    exact fun _ e => (ZFSet.mem_sep.mp e).1
  · rintro ⟨q,hq,e⟩
    refine ⟨q,hq,(decode a).injective ?_⟩
    rw [hu]
    apply Condition.inj
    ext z
    rw [Condition.mem_restrict,← e]
    exact and_iff_left_of_imp ((decode a p).row _)

end Idempotent_Ultrafilters.Universe.Collapse.Split
