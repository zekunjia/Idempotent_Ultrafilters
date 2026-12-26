module

public import Idempotent_Ultrafilters.UniformBoard

/-! # Selecting the least viable extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board
variable {A B p U X H : V}


structure Schedule (M : Set V) where
  A : V
  B : V
  p : V
  U : V
  hA : A ∈ M
  hB : B ∈ M
  hp : p ∈ A
  hU : U ∈ M
  f : V
  g : V
  hf : f ∈ M
  hg : g ∈ M
  ff : Functional f
  fg : Functional g
  ea : ∀ r ∈ A, ∃ i : ℕ, applyGraph f (nat i) = r
  eb : ∀ d ∈ B, ∃ i : ℕ, applyGraph g (nat i) = d

namespace Schedule
variable (L : Schedule M) {r s : V} {n : ℕ}

def Good (X r : V) := ∃ J ∈ M, Covers L.A L.B L.p J ∧ Reads L.U J X ∧ r ∈ J

def OK (X : V) (n : ℕ) (r s : V) :=
  r ⊆ s ∧ L.Good X s ∧
    (applyGraph L.g (nat n) ∈ L.B → ∃ z ∈ applyGraph L.g (nat n), z ⊆ s)

def Step (X : V) (n : ℕ) (r s : V) :=
  ∃ i : ℕ, applyGraph L.f (nat i) = s ∧ L.OK X n r s ∧
    ∀ j : ℕ, j < i → ¬ L.OK X n r (applyGraph L.f (nat j))

theorem good_mem (hr : L.Good X r) : r ∈ L.A := by
  obtain ⟨_,_,hc,_,h⟩ := hr
  exact hc.1 h

theorem start (hx : Admits M L.A L.B L.p L.U X) : L.Good X L.p := by
  obtain ⟨J,hj,hc,ht⟩ := hx
  exact ⟨J,hj,hc,ht,hc.2.1⟩

theorem next (n : ℕ) (hr : L.Good X r) : ∃ s, L.Step X n r s := by
  classical
  have ex : ∃ s, L.OK X n r s := by
    by_cases hd : applyGraph L.g (nat n) ∈ L.B
    · obtain ⟨J,hj,hc,ht,hm⟩ := hr
      obtain ⟨z,hz,zd⟩ := hc.2.2.2.2 _ hd
      obtain ⟨s,hs,rs,zs⟩ := hc.2.2.2.1 _ hm _ hz
      exact ⟨s,rs,⟨J,hj,hc,ht,hs⟩,fun _ => ⟨z,zd,zs⟩⟩
    · exact ⟨r,fun _ t => t,hr,fun he => (hd he).elim⟩
  have e : ∃ i, L.OK X n r (applyGraph L.f (nat i)) := by
    obtain ⟨s,hs⟩ := ex
    obtain ⟨i,ei⟩ := L.ea _ (L.good_mem hs.2.1)
    exact ⟨i,ei.symm ▸ hs⟩
  exact ⟨_,Nat.find e,rfl,Nat.find_spec e,fun _ h => Nat.find_min e h⟩

theorem unique {t} (a : L.Step X n r s) (b : L.Step X n r t) : s = t := by
  obtain ⟨i,rfl,hi,ei⟩ := a
  obtain ⟨j,rfl,hj,ej⟩ := b
  rcases lt_trichotomy i j with h|rfl|h
  · exact (ej i h hi).elim
  · rfl
  · exact (ei j h hj).elim

theorem path (hx : Admits M L.A L.B L.p L.U X) :
    ∃ f : ℕ → V, f 0 = L.p ∧ (∀ i, L.Good X (f i)) ∧ ∀ i, L.Step X i (f i) (f (i+1)) := by
  let F := {r : V // L.Good X r}
  have step (i : ℕ) (x : F) : ∃ y : F, L.Step X i x.val y.val := by
    obtain ⟨y,hy⟩ := L.next i x.property
    have he : L.Good X y := by
      obtain ⟨_,_,ok,_⟩ := hy
      exact ok.2.1
    exact ⟨⟨y,he⟩,hy⟩
  let f : ℕ → F := Nat.rec ⟨L.p,L.start hx⟩ (fun i x => (step i x).choose)
  exact ⟨fun i => (f i).val,rfl,fun i => (f i).property,fun i => (step i (f i)).choose_spec⟩

end Schedule

end Board

end Idempotent_Ultrafilters.Universe
