module

public import Idempotent_Ultrafilters.WirePair

/-!
# Lifting finite output extensions through an encoder

A prefix whose final selector state belongs to the filter can be
lifted one letter at a time. Previously specified input letters stay
unchanged throughout the construction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] {X : V} {S : Site M P}
  {T : Site N P} {G : Set P}

namespace Selector

theorem antitone (L : Selector S X) (p : P) (f : ℕ → V) : Antitone (L.state p f) :=
  antitone_nat_of_succ_le fun _ => L.mono _ _

theorem output_eq (L : Selector S X) (p : P) (f : ℕ → V) : L.output p f = f :=
  funext fun _ => L.same _ _

end Selector

namespace Encoder

variable {L : Selector S X} (E : Encoder S X T G L) {p : P}

theorem state_eq (p : P) (f : ℕ → V) (n : ℕ) :
    L.state p (E.output p f) n = E.state p f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.state,Machine.state,ih]
    exact (E.move _ _).symm

theorem state_mem (hp : p ∈ G) {f : ℕ → V} (hf : ∀ i, f i ∈ X) (n : ℕ) :
    E.state p f n ∈ G := by
  induction n with
  | zero => exact hp
  | succ n ih => exact E.allowed _ ih _ (hf n)

theorem lift (hg : IsFilter G) (hp : p ∈ G) {f g : ℕ → V}
    (hf : ∀ i, f i ∈ X) (hh : ∀ i, g i ∈ X) {n m : ℕ} (hn : n ≤ m)
    (e : ∀ i < n, g i = E.output p f i) (hm : L.state p g m ∈ G) :
    ∃ u : ℕ → V, (∀ i, u i ∈ X) ∧ (∀ i < n, u i = f i) ∧
      (∀ i < m, E.output p u i = g i) ∧ E.state p u m = L.state p g m := by
  induction m, hn using Nat.le_induction with
  | base =>
    exact ⟨f,hf,fun _ _ => rfl,fun i hi => (e i hi).symm,
      (E.state_eq p f n).symm.trans (L.agree p e).symm⟩
  | succ m hnm ih =>
    obtain ⟨u,hu,pre,out,st⟩ := ih (hg.upward hm (L.antitone p g (Nat.le_succ m)))
    have allowed : L.next (E.state p u m) (g m) ∈ G := by
      rw [st]
      exact hm
    obtain ⟨x,hx,ex⟩ := E.surj _ (E.state_mem hp hu m) _ (hh m) allowed
    let v (i : ℕ) := if i = m then x else u i
    have old : ∀ i < m, v i = u i := fun i hi => ite_eq_right hi.ne
    have cur : v m = x := ite_eq_left rfl
    have step : ∀ i < m+1, E.output p v i = g i := by
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
      · rw [Machine.output,E.agree p old,cur]
        exact ex
      · exact (E.agree_out p old _ hlt).trans (out _ hlt)
    refine ⟨v,?_,fun i hi => (old i (hi.trans_le hnm)).trans (pre i hi),step,?_⟩
    · intro i
      unfold v
      split
      · exact hx
      · exact hu _
    · exact (E.state_eq p v _).symm.trans (L.agree p step)

end Encoder

end Idempotent_Ultrafilters.Universe.Wire
