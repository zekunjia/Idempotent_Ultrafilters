module

public import Idempotent_Ultrafilters.WireTarget

/-! # Pulling a dense requirement back along the encoding -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

open Collapse Machine

variable {D : V} {n : ℕ} {f : ℕ → V} {G : Set P}

namespace Encoder

variable {T : Site N P} {L : Selector S X} (E : Encoder S X T G L) {p q : P}

def Request (p q : P) (R D b : V) := ∃ m : ℕ, ∃ c ∈ R, ∃ r ∈ T.carrier,
  T.refines r (T.code q) ∧ Short X c m ∧ E.Runs p b c m r ∧ Hit R D c

theorem request_def (hn : TransitiveZF N) (hx : X ∈ N) {R : V} (hr : R ∈ N)
    (hd : D ∈ N) (p q : P) :
    Definable N (fun v : Env 1 => E.Request p q R D (v 0)) := by
  unfold Request
  apply exNat hn
  apply Tower.bex hn (Term.param hr)
  apply Tower.bex hn (Term.param T.inside)
  have b := (first N 0).weaken.weaken.weaken
  have i := ((first N 1).num hn).lift.lift
  have c := (first N 2).weaken
  have r := first N 3
  exact (T.test r (Term.param (T.internal hn q))).and ((short_def hn hx c i).and
    ((E.runs_def p hn hx b c i r).and (hit_def hn hr hd c)))

theorem request_dense (h : TransitiveZF M) (hx : X ∈ M) (hk : ({X} : V) ∈ M)
    (hg : S.GroundGeneric G) (hp : p ∈ G) (hq : q ∈ G)
    (hn : TransitiveZF N) (hk' : ({X} : V) ∈ N) (hD : D ∈ M)
    (hd : Dense {b : Collapse.P {X} | raw b ∈ D}) :
    Dense {b : Collapse.P {X} | E.Request p q (Collapse.site hn hk').carrier D (raw b)} := by
  intro a
  obtain ⟨x,hx',_⟩ := L.onto p p le_rfl
  obtain ⟨f,hf,n,fa⟩ := exists_block_le ⟨x,hx'⟩ a
  have e : L.state p (E.output p f) n ∈ G := (E.state_eq p f n).symm ▸ E.state_mem hp hf n
  obtain ⟨g,h',m,nm,ag,gm,gq,d,dD,gd⟩ :=
    L.reach p h hx hk hg hD hd (E.output_mem p hf) e hq
  obtain ⟨u,hu,pre,out,st⟩ := E.lift hg.1 hp hf h' nm ag gm
  let c := block X (E.output p u) (E.output_mem p hu) m
  have cd : c ≤ d := ((block_le (E.output_mem p hu) h' m m).mpr ⟨le_rfl,out⟩).trans gd
  exact ⟨block X u hu m,⟨m,_,(Collapse.site hn hk').point c,_,T.point (E.state p u m),
    (T.law _ _).mpr (st.symm ▸ gq),short_block (E.output_mem p hu) m,
    E.make p hn hu m,(hit_iff hn hk' c).mpr ⟨d,dD,cd⟩⟩,
    ((block_le hu hf m n).mpr ⟨nm,pre⟩).trans fa⟩

end Encoder

end Wire

end Idempotent_Ultrafilters.Universe
