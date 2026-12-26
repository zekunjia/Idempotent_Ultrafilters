module

public import Idempotent_Ultrafilters.WirePortsBase
public import Idempotent_Ultrafilters.PortShift
public import Idempotent_Ultrafilters.RawProductExt

/-!
# Encoding refinements that remain in a filter

Only the initial letters of ports leading out of the filter are blocked.
A shift along their pairwise disjoint sequences gives the exact alphabet
of allowed moves. All comparisons for the encoder use the order graph
in the larger model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] {X : V}
  (S : Site M P) (u : Ports M X S.carrier) (G : Set P)

noncomputable def forbidden (a : V) :=
  ZFSet.sep (fun b => S.refines b a ∧ b ∉ S.labels G) S.carrier

theorem forbidden_sub (a : V) : forbidden S G a ⊆ S.carrier :=
  fun _ e => (ZFSet.mem_sep.mp e).1

theorem forbidden_mem (p q : P) :
    S.code q ∈ forbidden S G (S.code p) ↔ q ≤ p ∧ q ∉ G := by
  rw [forbidden,ZFSet.mem_sep,and_iff_right (S.point q),S.law]
  refine and_congr Iff.rfl (not_congr ⟨?_,S.code_mem_labels⟩)
  intro hq
  obtain ⟨b,e⟩ := ZFSet.mem_range.mp hq
  exact (S.inj e) ▸ b.property

theorem forbidden_term (h : TransitiveZF M) (hg : S.labels G ∈ M) {k : ℕ} {a : Env k → V}
    (ha : Term M a) : Term M fun v => forbidden S G (a v) :=
  WellOrdering.restrictTerm h S.inside (fun v b => S.refines b (a v) ∧ b ∉ S.labels G)
    ((S.test (first M k) ha.weaken).and ((first M k).mem (Term.param hg)).neg)

theorem allowed_iff {p : P} (hp : p ∈ G) (y : V) :
    ¬u.blocked (forbidden S G (S.code p)) y ↔ route S u p y ∈ G := by
  constructor
  · intro hn
    by_cases e : ∃ q ≤ p, u.port (S.code q) 0 = y
    · obtain ⟨q,hq,rfl⟩ := e
      rw [route_port S u hq]
      by_contra he
      exact hn ⟨_,(forbidden_mem S G p q).mpr ⟨hq,he⟩,rfl⟩
    · rw [route,dite_eq_right e]
      exact hp
  · rintro hr ⟨a,ha,rfl⟩
    obtain ⟨q,rfl⟩ := (S.elements _).mp (forbidden_sub S G _ ha)
    obtain ⟨hq,hn⟩ := (forbidden_mem S G p q).mp ha
    rw [route_port S u hq] at hr
    exact hn hr

noncomputable def shifted (h : TransitiveZF M) (hg : S.labels G ∈ M) : Machine S X where
  emit p x := u.shift (forbidden S G (S.code p)) x
  next p x := route S u p (u.shift (forbidden S G (S.code p)) x)
  stays _ _ hx := u.shift_mem (forbidden_sub S G _) hx
  test a x y b := u.shift (forbidden S G a) x = y ∧ Transition S u a y b
  law p x y q _ _ := by
    rw [transition_iff]
    exact and_congr_right fun e => by rw [e]
  definable := fun ha hx hy hb =>
    (u.shift_def h (forbidden_term S G h hg ha)
      (fun _ _ => forbidden_sub S G _) hx hy).and (transition_def S u h ha hy hb)

theorem machines (S : Site M P) (h : TransitiveZF M) (_hx : X ∈ M)
    (u : Ports M X S.carrier) {G : Set P} (hg : S.GroundGeneric G) :
    ∃ L : Selector S X,
      Nonempty (Encoder S X (S.rebase h (S.generic_extension h hg) (S.includes h hg.1)) G L) := by
  let N := S.ext G
  have hn := S.generic_extension h hg
  have hs := S.includes h hg.1
  let T := S.rebase h hn hs
  let v : Ports N X T.carrier := u.restrict hs (fun _ hz => hz)
  have he : T.labels G ∈ N := S.generic_mem h hg.1
  let E : Encoder S X T G (selector S u h) :=
    { toMachine := shifted T v G hn he
      move := fun _ _ => rfl
      allowed := fun p hp x _ => (allowed_iff T v G hp _).mp
        (v.shift_allowed (forbidden_sub T G (T.code p)) x)
      surj := fun p hp y hy hy' => (v.shift_range (forbidden_sub T G (T.code p)) y).mpr
        ⟨hy,(allowed_iff T v G hp y).mpr hy'⟩
      inj := fun p => v.shift_inj (forbidden_sub T G (T.code p)) }
  exact ⟨_,⟨E⟩⟩

end Idempotent_Ultrafilters.Universe.Wire
