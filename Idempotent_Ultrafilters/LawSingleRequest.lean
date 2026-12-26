module

public import Idempotent_Ultrafilters.LawSingleOpen
public import Idempotent_Ultrafilters.TransferExtraWeave

/-!
# Finite observations of two listings of labels

The first listing determines the compact constraint. The second covers
all labels and is used to preserve simultaneous returns in the reflection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  (D : Board N) (T : Site W I) {s : ℕ → V} {K : Mixed.Family} {X : Set ℕ}

def Ticket (s : ℕ → V) (K : Mixed.Family) (X : Set ℕ) (n : ℕ) (x : V) :=
  (∃ A ∈ K, ∀ i < n,
    T.Reports N.rows (ZFSet.pair D.maskLabel (nat i)) (i+i ∈ A) x ∧
    T.Reports N.yes (s i) (i+i+1 ∈ A) x) ∧
  ∃ m ∈ {m ∈ X | n ≤ m}, ∀ i < n, ∃ j : ℕ,
    T.Reports N.yes (D.label i) (j = 0) x ∧
    T.Reports N.rows (ZFSet.pair (D.label i) (nat m)) (j = 0) x

theorem ticket_def (hw : TransitiveZF W) (sub : B ⊆ W) (idx : D.Indexed W)
    (hb : TransitiveZF B) (ms : omegaGraph s ∈ W) (mk : family K ∈ W) (mx : X ∈ reals W)
    {k} {n : Env k → ℕ} {x : Env k → V} (hn : Number W n) (hx : Term W x) :
    Definable W fun v => D.Ticket T s K X (n v) (x v) := by
  unfold Ticket
  apply Definable.and
  · have a : Definable W fun v => ∃ A ∈ family K, ∀ i < n v,
        T.Reports N.rows (ZFSet.pair D.maskLabel (nat i)) (nat (i+i) ∈ A) (x v) ∧
        T.Reports N.yes (s i) (nat (i+i+1) ∈ A) (x v) := by
      apply Tower.bex hw (Term.param mk)
      apply allNat hw
      have i := (first W (k+1)).num hw
      have d := plus hw i i
      have a := (first W k).weaken
      have z := sub (hb.transitive N.labels_mem D.mask_mem)
      apply ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
      exact (T.reports_def hw (sub N.rows_mem) ((Term.param z).pair i hw) (d.mem a)
        hx.weaken.weaken).and (T.reports_def hw (sub N.yes_mem) (Diagonal.term hw ms i)
          ((d.succ hw).mem a) hx.weaken.weaken)
    apply a.congr
    intro v _
    constructor
    · rintro ⟨A,ha,e⟩
      obtain ⟨Z,mz,rfl⟩ := mem_family_iff.mp ha
      exact ⟨Z,mz,by simpa only [mem_real] using e⟩
    · rintro ⟨Z,mz,e⟩
      exact ⟨_,mem_family.mpr mz,by simpa only [mem_real] using e⟩
  apply exNat hw
  have m := (first W k).num hw
  apply ((FilterTest.digit m (A := fun _ => X) (Term.param mx)).and (Diagonal.le hn.lift m)).and
  apply allNat hw
  have i := (first W (k+1)).num hw
  apply ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
  apply exNat hw
  have eq := (((first W (k+2)).num hw).eq (Term.param (nat_mem_model hw 0))).congr
    (fun _ _ => nat_inj.eq_iff)
  have l := Diagonal.term hw idx.2.1 i.lift
  exact (T.reports_def hw (sub N.yes_mem) l eq hx.weaken.weaken.weaken).and
    (T.reports_def hw (sub N.rows_mem) (l.pair m.lift.lift hw) eq hx.weaken.weaken.weaken)

def Prefixes (s : ℕ → V) (K : Mixed.Family) (G : Set I) (n : ℕ) :=
  ∃ A ∈ K, ∀ i < n, (i ∈ N.row G D.maskLabel ↔ i+i ∈ A) ∧
    (SampleNames.Hit S G N.yes (s i) ↔ i+i+1 ∈ A)

def ReturnAt (X : Set ℕ) (G : Set I) (n : ℕ) :=
  ∃ m ∈ X, n ≤ m ∧ ∀ i < n, SampleNames.Hit S G N.yes (D.label i) ↔ m ∈ N.row G (D.label i)

theorem ticket_iff (hb : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)
    (es : ∀ i, s i ∈ N.labels) {G : Set I} (hg : S.GroundGeneric G) (n : ℕ) :
    (∃ p ∈ G, D.Ticket (S.rebase hb hw sub) s K X n (S.code p)) ↔
      D.Prefixes s K G n ∧ D.ReturnAt X G n := by
  let U := S.rebase hb hw sub
  have ff : U.Verifies G
      (fun x => ∃ A ∈ K, ∀ i < n,
        U.Reports N.rows (ZFSet.pair D.maskLabel (nat i)) (i+i ∈ A) x ∧
        U.Reports N.yes (s i) (i+i+1 ∈ A) x) (D.Prefixes s K G n) := by
    unfold Prefixes
    apply Site.Verifies.exists_mem
    intro A _
    apply Site.Verifies.below hg.1
    intro i
    exact (hg.reports hb hw sub N.rows_mem
      (ordered_mem hb (hb.transitive N.labels_mem D.mask_mem) (nat_mem_model hb i)) _).and
      (hg.reports hb hw sub N.yes_mem (hb.transitive N.labels_mem (es i)) _) hg.1
  let P (m i j : ℕ) := (SampleNames.Hit S G N.yes (D.label i) ↔ j = 0) ∧
    (m ∈ N.row G (D.label i) ↔ j = 0)
  have gg : U.Verifies G
      (fun x => ∃ m ∈ {m ∈ X | n ≤ m}, ∀ i < n, ∃ j : ℕ,
        U.Reports N.yes (D.label i) (j = 0) x ∧
        U.Reports N.rows (ZFSet.pair (D.label i) (nat m)) (j = 0) x)
      (∃ m ∈ {m ∈ X | n ≤ m}, ∀ i < n, ∃ j, P m i j) := by
    apply Site.Verifies.exists_mem
    intro m _
    apply Site.Verifies.below hg.1
    intro i
    apply Site.Verifies.exists_any
    intro j
    have ml := hb.transitive N.labels_mem (D.entry i)
    exact (hg.reports hb hw sub N.yes_mem ml (j = 0)).and
      (hg.reports hb hw sub N.rows_mem (ordered_mem hb ml (nat_mem_model hb m)) (j = 0)) hg.1
  apply (ff.and gg hg.1).hit.trans
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,⟨mx,le⟩,e⟩
    refine ⟨m,mx,le,fun i hi => ?_⟩
    obtain ⟨j,a,b⟩ := e i hi
    exact a.trans b.symm
  rintro ⟨m,mx,le,e⟩
  refine ⟨m,⟨mx,le⟩,fun i hi => ?_⟩
  by_cases yes : SampleNames.Hit S G N.yes (D.label i)
  · exact ⟨0,iff_of_true yes rfl,iff_of_true ((e i hi).mp yes) rfl⟩
  exact ⟨1,iff_of_false yes one_ne_zero,iff_of_false ((e i hi).not.mp yes) one_ne_zero⟩

end Idempotent_Ultrafilters.Universe.Sample.Board
