module

public import Idempotent_Ultrafilters.FcTracked

/-! # Quantifying arbitrary numerical parameters by a single projection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Lambda.Henkin (Frame)

variable {C : Chain .elementary} {D : Lambda.Ctx} {d : C.Framed false}

theorem Tracks.poly {x : Frame.Args d.model D → C.Num} (h : Tracks d D x) :
    Frame.Poly d.model D x := fun s a => h s a

theorem replug (e : Assignment C.tower Γ) {p : Form (N::Γ)} (hp : Elementary p)
    {a b : Thread C.tower N} (e' : embed C a = embed C b) :
    C.Holds (Assignment.cons a e) p ↔ C.Holds (Assignment.cons b e) p :=
  Agree.form (Agree.cons (x := e) (y := e) (fun _ => rfl) e') hp

theorem Runs.formula {e : Frame.Args d.model D → Assignment C.tower Γ} (a : Runs d D e)
    (u : d.model.Projects) {p : Form Γ} (h : Elementary p) :
    Frame.Numeric d.model D (fun z => C.Holds (e z) p) := by
  induction h generalizing D with
  | eq h g =>
    exact (Frame.Numeric.eq (a.numeric h).poly (a.numeric g).poly).congr fun _ => holds_eq.symm
  | bot =>
    exact (Frame.Numeric.zero (Frame.Poly.const C.zero)).neg.congr
      fun _ => iff_of_false (fun f => f rfl) holds_bot
  | imp _ _ ih jh => exact ((ih a).imp (jh a)).congr fun _ => holds_imp.symm
  | and _ _ ih jh => exact ((ih a).and (jh a)).congr fun _ => holds_and.symm
  | @ex _ q h ih =>
    choose r hr using embed_surjective C N
    refine (Frame.Numeric.ex u (fun z n => C.Holds (Assignment.cons (r n) (e z)) q)
      (ih (a.more hr))).congr ?_
    intro z
    erw [holds_ex, (embed_surjective C N).exists]
    exact exists_congr fun i => replug (e z) h (hr _)
  | @all _ q h ih =>
    choose r hr using embed_surjective C N
    refine (Frame.Numeric.all u (fun z n => C.Holds (Assignment.cons (r n) (e z)) q)
      (ih (a.more hr))).congr ?_
    intro z
    erw [holds_all, (embed_surjective C N).forall]
    exact forall_congr' fun i => replug (e z) h (hr _)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
