module

public import Idempotent_Ultrafilters.LawBorelTicket

/-! # A generic filter decoded from the accepted samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  (D : Board N) {T : Site W I} {s : ℕ → V} {g : ℕ → ℕ} {A : Set ℕ}

private theorem report_mono {p q : I} (qp : q ≤ p) {L a : V} {P : Prop}
    (e : T.Reports L a P (T.code p)) : T.Reports L a P (T.code q) := by
  let U := T.region L a
  refine ⟨T.settled_mono qp e.1,?_,fun h => T.down_closed U qp (e.2.mpr h)⟩
  intro hit
  obtain ⟨b,hb⟩ := (T.settled_iff U p).mp e.1
  cases b
  · exact (hb q qp hit).elim
  · exact e.2.mp hb

private theorem ticket_mono {p q : I} (qp : q ≤ p) {n : ℕ}
    (e : D.Ticket T s {A} univ n (T.code p)) : D.Ticket T s {A} univ n (T.code q) := by
  obtain ⟨⟨a,ha,u⟩,m,mx,v⟩ := e
  refine ⟨⟨a,ha,fun i hi => ⟨report_mono qp (u i hi).1,report_mono qp (u i hi).2⟩⟩,
    m,mx,fun i hi => ?_⟩
  obtain ⟨j,x,y⟩ := v i hi
  exact ⟨j,report_mono qp x,report_mono qp y⟩

variable (hb : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)

theorem checked_of_generic {G : Set I}
    (es : ∀ i, s i ∈ N.labels) (hg : S.GroundGeneric G)
    (selected : ∀ i, g i ∈ A ↔ D.p i ∈ G)
    (even : ∀ i, i+i ∈ A ↔ i ∈ N.row G D.maskLabel)
    (odd : ∀ i, i+i+1 ∈ A ↔ SampleNames.Hit S G N.yes (s i))
    (ret : ∀ n, D.ReturnAt univ G n) :
    ∀ n, ∃ j, D.Check (S.rebase hb hw sub) s g n j A := by
  intro n
  let T := S.rebase hb hw sub
  have pred : D.Prefixes s {A} G n :=
    ⟨A,rfl,fun i _ => ⟨(even i).symm,(odd i).symm⟩⟩
  obtain ⟨p,hp,ok⟩ := (D.ticket_iff hb hw sub es hg n).mpr ⟨pred,ret n⟩
  obtain ⟨q,hq,hit⟩ := hg.2 _ (D.ground n) (D.dense n)
  obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
  have low (k : ℕ) : ∃ a ∈ G, a ≤ r ∧ ∀ i < k, g i ∈ A → a ≤ D.p i := by
    induction k with
    | zero => exact ⟨r,hr,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨a,ma,ar,down⟩ := ih
      by_cases e : g k ∈ A
      · obtain ⟨b,mb,ba,bk⟩ := hg.1.common ma ((selected _).mp e)
        exact ⟨b,mb,ba.trans ar,fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun h w => ba.trans (down i h w)) (fun h _ => h.symm ▸ bk)⟩
      refine ⟨a,ma,ar,fun i hi mi => down i ?_ mi⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right (fun h => e (h ▸ mi))
  obtain ⟨a,ma,ar,down⟩ := low n
  obtain ⟨j,rfl⟩ := D.onto a
  exact ⟨j,(selected _).mpr ma,(T.code_down _ _).mpr ⟨q,ar.trans rq,hit⟩,
    fun i hi e => (T.law _ _).mpr (down i hi e),
    D.ticket_mono (T := T) (ar.trans rp) ok⟩

theorem generic_of_checked (es : ∀ i, s i ∈ N.labels)
    (ok : ∀ n, ∃ j, D.Check (S.rebase hb hw sub) s g n j A) :
    let G := D.decoded g A
    S.GroundGeneric G ∧ (∀ i, i+i ∈ A ↔ i ∈ N.row G D.maskLabel) ∧
      (∀ i, i+i+1 ∈ A ↔ SampleNames.Hit S G N.yes (s i)) ∧
      ∀ n, D.ReturnAt univ G n := by
  intro G
  let T := S.rebase hb hw sub
  have up {p q : I} (hp : p ∈ G) (pq : p ≤ q) : q ∈ G := by
    obtain ⟨i,hi,e⟩ := hp
    exact ⟨i,hi,e.trans pq⟩
  have selected (j : ℕ) (e : g j ∈ A) : D.p j ∈ G := ⟨j,e,le_rfl⟩
  have gg : S.GroundGeneric G := by
    refine ⟨⟨?_,fun hp le => up hp le,?_⟩,?_⟩
    · obtain ⟨j,hj,_⟩ := ok 0
      exact ⟨_,selected _ hj⟩
    · rintro _ _ ⟨i,hi,ip⟩ ⟨j,hj,jq⟩
      obtain ⟨k,hk,_,f,_⟩ := ok (max i j + 1)
      exact ⟨_,selected _ hk,
        ((T.law _ _).mp (f i (Nat.lt_succ_of_le (le_max_left _ _)) hi)).trans ip,
        ((T.law _ _).mp (f j (Nat.lt_succ_of_le (le_max_right _ _)) hj)).trans jq⟩
    intro t mt hd
    obtain ⟨n,cover⟩ := D.refines t mt hd
    obtain ⟨j,hj,e,_⟩ := ok n
    obtain ⟨q,le,mq⟩ := (T.code_down _ _).mp e
    exact ⟨_,up (selected j hj) le,cover q mq⟩
  have tickets (n) : D.Prefixes s {A} G n ∧ D.ReturnAt univ G n := by
    obtain ⟨j,hj,_,_,ticket⟩ := ok n
    exact (D.ticket_iff hb hw sub es gg n).mp ⟨_,selected _ hj,ticket⟩
  have read (i) : (i ∈ N.row G D.maskLabel ↔ i+i ∈ A) ∧
      (SampleNames.Hit S G N.yes (s i) ↔ i+i+1 ∈ A) := by
    obtain ⟨a,ha,e⟩ := (tickets (i+1)).1
    rw [mem_singleton_iff.mp ha] at e
    exact e i (Nat.lt_succ_self i)
  exact ⟨gg,fun i => (read i).1.symm,fun i => (read i).2.symm,fun n => (tickets n).2⟩

end Idempotent_Ultrafilters.Universe.Sample.Board
