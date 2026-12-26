module

public import Idempotent_Ultrafilters.UniverseLayers
public import Idempotent_Ultrafilters.RawStep

/-!
# Definability of certificate-based atomic tests

The tests only quantify over the ground domain and the site carrier.
The two matching directions are instances of the same construction with
the arguments of the certificate interchanged. An actual certificate is
a set in the domain, so quantifying over certificates is first order.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
    {k : ℕ} {t p x y : Env k → V}

private def Test4 (M : Set V) (R : V → V → V → V → Prop) :=
  ∀ {l : ℕ} {a b c d : Env l → V}, Term M a → Term M b → Term M c → Term M d →
    Definable M fun v => R (a v) (b v) (c v) (d v)

private theorem encoded_def (h : TransitiveZF M) : Test4 M encoded :=
  fun ht hp hx hy => ht.relation hp (hx.pair hy h) h

private theorem replies_def (h : TransitiveZF M) {R : V → V → V → V → Prop}
    (hr : Test4 M R) (ht : Term M t) (hp : Term M p) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.replies (R (t v)) (p v) (x v) (y v) := by
  unfold replies
  apply Tower.bex h (Term.param S.inside)
  let r := first M k
  apply (S.test r hp.weaken).and
  apply Tower.bex h (Term.param S.inside)
  let b := first M (k+1)
  apply (S.test r.weaken b).and
  apply Hierarchy.exValue
  let z := first M (k+2)
  exact (hy.weaken.weaken.weaken.relation b.weaken z h).and
    (hr ht.weaken.weaken.weaken r.weaken.weaken hx.weaken.weaken.weaken z)

private theorem side_def (h : TransitiveZF M) {R : V → V → V → V → Prop}
    (hr : Test4 M R) (ht : Term M t) (hp : Term M p) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.matchSide (R (t v)) (p v) (x v) (y v) := by
  unfold matchSide
  apply Tower.ball h (Term.param S.inside)
  apply Hierarchy.allValue
  let a := (first M k).weaken
  let u := first M (k+1)
  apply (hx.weaken.weaken.relation a u h).imp
  apply Tower.ball h (Term.param S.inside)
  let q := first M (k+2)
  apply (S.test q hp.weaken.weaken.weaken).imp
  apply (S.test q a.weaken).imp
  exact S.replies_def h hr ht.weaken.weaken.weaken q u.weaken hy.weaken.weaken.weaken

theorem step_def (h : TransitiveZF M) (ht : Term M t) (hp : Term M p)
    (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.step (encoded (t v)) (p v) (x v) (y v) := by
  have hs : Test4 M (fun t p x y => encoded t p y x) :=
    fun a b c d => encoded_def h a b d c
  exact (S.side_def h (encoded_def h) ht hp hx hy).and
    (S.side_def h (R := fun t p x y => encoded t p y x) hs ht hp hy hx)

theorem correct_def (h : TransitiveZF M) (ht : Term M t) :
    Definable M fun v => S.correct (t v) := by
  unfold correct
  apply Tower.ball h (Term.param S.inside)
  apply Hierarchy.allValue
  apply Hierarchy.allValue
  let a := ht.weaken.weaken.weaken
  let b := (first M k).weaken.weaken
  let c := (first M (k+1)).weaken
  let d := first M (k+2)
  exact (encoded_def h a b c d).imp (S.step_def h a b c d)

theorem certified_def (h : TransitiveZF M) (hp : Term M p) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.certified (p v) (x v) (y v) := by
  unfold certified
  apply Hierarchy.exValue
  exact (S.correct_def h (first M k)).and
    (encoded_def h (first M k) hp.weaken hx.weaken hy.weaken)

def memberAt (p x y : V) :=
  ∀ q ∈ S.carrier, S.refines q p → S.replies S.certified q x y

theorem memberAt_def (h : TransitiveZF M) (hp : Term M p) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.memberAt (p v) (x v) (y v) := by
  unfold memberAt
  apply Tower.ball h (Term.param S.inside)
  let q := first M k
  apply (S.test q hp.weaken).imp
  have hr : Test4 M (fun _ => S.certified) := fun _ a b c => S.certified_def h a b c
  exact S.replies_def h (R := fun _ => S.certified) hr q q hx.weaken hy.weaken

theorem step_cert_def (h : TransitiveZF M) (hp : Term M p)
    (hx : Term M x) (hy : Term M y) :
    Definable M fun v => S.step S.certified (p v) (x v) (y v) := by
  have hs : Test4 M (fun _ p x y => S.certified p y x) :=
    fun _ b c d => S.certified_def h b d c
  have hr : Test4 M (fun _ => S.certified) := fun _ a b c => S.certified_def h a b c
  exact (S.side_def h (R := fun _ => S.certified) hr hp hp hx hy).and
    (S.side_def h (R := fun _ p x y => S.certified p y x) hs hp hp hy hx)

end Idempotent_Ultrafilters.Universe.Site
