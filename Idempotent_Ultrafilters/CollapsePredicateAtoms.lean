module

public import Idempotent_Ultrafilters.CollapsePredicateSite

/-!
# Uniform certificates for ground names and forcing atoms

The simulation and matching certificates are sets quantified over the
varying domain. The carrier, order and ordered pairs are supplied by
the preceding uniform term calculus.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Spec

open ForcingName

variable {k : ℕ} {t p x y : World → Env k → V}

theorem matches_test (ht : UTerm t) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.Matches (fun a b => ZFSet.pair a b ∈ t w v) (x w v) (y w v)) := by
  unfold Site.Matches
  apply Defn.and
  · apply ball carrier
    apply ball hx.weaken
    apply exValue
    let a := (top k).weaken.weaken
    let u := (top (k+1)).weaken
    let v := top (k+2)
    exact (ht.weaken.weaken.weaken.relation u v).and (hy.weaken.weaken.weaken.relation a v)
  · apply ball hy
    apply bex carrier
    apply bex hx.weaken.weaken
    apply exValue
    let z := (top k).weaken.weaken.weaken
    let a := (top (k+1)).weaken.weaken
    let u := (top (k+2)).weaken
    let v := top (k+3)
    exact (ht.weaken.weaken.weaken.weaken.relation u v).and ((a.pair v).eq z)

theorem simulation (ht : UTerm t) : Defn (fun w v => w.S.Simulation (t w v)) := by
  unfold Site.Simulation
  apply allValue
  apply allValue
  let a := (top k).weaken
  let b := top (k+1)
  exact (ht.weaken.weaken.relation a b).imp (matches_test ht.weaken.weaken a b)

theorem ground_test (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.Certified (x w v) (y w v)) := by
  unfold Site.Certified
  apply exValue
  exact ((top k).relation hx.weaken hy.weaken).and (simulation (top k))

theorem standard (hx : UTerm x) : UTerm (fun w v => w.S.standard (x w v)) := by
  refine ⟨fun w v hv => w.S.standard_mem w.zf (hx.closed w v hv),?_⟩
  apply (ground_test hx.weaken (top k)).congr
  intro w v hv
  have hm := hx.closed w (drop v) (fun i => hv i.succ)
  exact ⟨fun hc => w.S.certified_eq w.zf hc,
    fun e => e.symm ▸ (w.S.standard_certified w.zf hm).2⟩

private def Test4 (R : World → V → V → V → V → Prop) :=
  ∀ {n : ℕ} {a b c d : World → Env n → V}, UTerm a → UTerm b → UTerm c → UTerm d →
    Defn (fun w v => R w (a w v) (b w v) (c w v) (d w v))

private theorem encoded : Test4 (fun _ => Site.encoded) :=
  fun ht hp hx hy => ht.relation hp (hx.pair hy)

private theorem replies {R : World → V → V → V → V → Prop}
    (hr : Test4 R) (ht : UTerm t) (hp : UTerm p) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.replies (R w (t w v)) (p w v) (x w v) (y w v)) := by
  unfold Site.replies
  apply bex carrier
  let r := top k
  apply (refines r hp.weaken).and
  apply bex carrier
  let b := top (k+1)
  apply (refines r.weaken b).and
  apply exValue
  let z := top (k+2)
  exact (hy.weaken.weaken.weaken.relation b.weaken z).and
    (hr ht.weaken.weaken.weaken r.weaken.weaken hx.weaken.weaken.weaken z)

private theorem side {R : World → V → V → V → V → Prop}
    (hr : Test4 R) (ht : UTerm t) (hp : UTerm p) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.matchSide (R w (t w v)) (p w v) (x w v) (y w v)) := by
  unfold Site.matchSide
  apply ball carrier
  apply allValue
  let a := (top k).weaken
  let u := top (k+1)
  apply (hx.weaken.weaken.relation a u).imp
  apply ball carrier
  let q := top (k+2)
  apply (refines q hp.weaken.weaken.weaken).imp
  apply (refines q a.weaken).imp
  exact replies hr ht.weaken.weaken.weaken q u.weaken hy.weaken.weaken.weaken

theorem step (ht : UTerm t) (hp : UTerm p) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.step (Site.encoded (t w v)) (p w v) (x w v) (y w v)) := by
  have rev : Test4 (fun _ a b c d => Site.encoded a b d c) := fun a b c d => encoded a b d c
  exact (side encoded ht hp hx hy).and
    (side (R := fun _ a b c d => Site.encoded a b d c) rev ht hp hy hx)

theorem correct (ht : UTerm t) : Defn (fun w v => w.S.correct (t w v)) := by
  unfold Site.correct
  apply ball carrier
  apply allValue
  apply allValue
  let a := ht.weaken.weaken.weaken
  let b := (top k).weaken.weaken
  let c := (top (k+1)).weaken
  let d := top (k+2)
  exact (encoded a b c d).imp (step a b c d)

theorem equality (hp : UTerm p) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.certified (p w v) (x w v) (y w v)) := by
  unfold Site.certified
  apply exValue
  exact (correct (top k)).and (encoded (top k) hp.weaken hx.weaken hy.weaken)

theorem membership (hp : UTerm p) (hx : UTerm x) (hy : UTerm y) :
    Defn (fun w v => w.S.memberAt (p w v) (x w v) (y w v)) := by
  unfold Site.memberAt
  apply ball carrier
  let q := top k
  apply (refines q hp.weaken).imp
  have hr : Test4 (fun w _ => w.S.certified) := fun _ a b c => equality a b c
  exact replies (R := fun w _ => w.S.certified) hr q q hx.weaken hy.weaken

end Idempotent_Ultrafilters.Universe.Collapse.Spec
