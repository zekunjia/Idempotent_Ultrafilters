module

public import Idempotent_Ultrafilters.PurePath
public import Idempotent_Ultrafilters.PureMeet
public import Idempotent_Ultrafilters.UniversePatternFormula
public import Idempotent_Ultrafilters.RawFullChoice

/-!
# A single name for a branch on a basic neighbourhood

An external trace first yields a branch coded in the extension. The
forcing theorem for the uniform trace test supplies a condition under
which the very same name continues to give a trace.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName

variable {M : Set V} {w : Mixed.Family} {W L C bits u : V}

theorem trace_forcing (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w)
    (hW : W ∈ M) (hl : L ∈ M) (hC : C ∈ M) (hb : bits ∈ M) (hu : u ∈ M) :
    ∃ P : Cond M w → Prop, ∀ Y, Pseudo w Y →
      ((∃ g, (site h hw).value (through M w Y) u = omegaGraph g ∧ Traces W L C bits Y g)
        ↔ ∃ p ∈ through M w Y, P p) := by
  let S := site h hw
  obtain ⟨φ,hφ⟩ := trace_formula
  obtain ⟨d,hd,ed⟩ := path_name h hw hs.1
  let a : Env 6 := Fin.cons (S.standard W) (Fin.cons (S.standard L)
    (Fin.cons (S.standard C) (Fin.cons (S.standard bits) (Fin.cons d (fun _ : Fin 1 => u)))))
  have ha : ∀ i, a i ∈ M :=
    Definable.cons_mem (S.standard_mem h hW) (Definable.cons_mem (S.standard_mem h hl)
      (Definable.cons_mem (S.standard_mem h hC) (Definable.cons_mem (S.standard_mem h hb)
        (Definable.cons_mem hd (fun _ => hu)))))
  refine ⟨fun p => S.evaluate φ a (S.code p),fun Y hy => ?_⟩
  let G := through M w Y
  have hg := generic h hc hw hs hy
  have sub := S.includes h hg.1
  have yr : Y ∈ reals (S.ext G) := (S.mem_ext G _).mpr ⟨d,hd,ed Y hy.1⟩
  have heq : (fun i => S.value G (a i)) = traceEnv W L C bits Y (S.value G u) := by
    funext i
    have std := S.standard_value hg.1.inhabited
    refine Fin.cases (std W) (fun j => ?_) i
    refine Fin.cases (std L) (fun k => ?_) j
    refine Fin.cases (std C) (fun m => ?_) k
    refine Fin.cases (std bits) (fun n => ?_) m
    refine Fin.cases (ed Y hy.1) (fun b => ?_) n
    exact Fin.cases rfl (fun t => Fin.elim0 t) b
  have ht := S.truth h hg φ ha
  change (φ.sat (S.ext G) (fun i => S.value G (a i)) ↔ _) at ht
  rw [heq] at ht
  exact (hφ (S.generic_extension h hg) (sub hW) (sub hl) (sub hC) (sub hb) yr
    ((S.mem_ext G _).mpr ⟨u,hu,rfl⟩)).symm.trans ht

theorem trace_name (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w)
    (hW : W ∈ M) (hl : L ∈ M) (hC : C ∈ M) (hb : bits ∈ M)
    {X : Set ℕ} (hx : Pseudo w X) (he : ∃ f, Traces W L C bits X f) :
    ∃ u ∈ M, ∃ p ∈ through M w X, ∀ Y, Pseudo w Y → p ∈ through M w Y →
      ∃ g, (site h hw).value (through M w Y) u = omegaGraph g ∧ Traces W L C bits Y g := by
  let S := site h hw
  let G := through M w X
  have hg := generic h hc hw hs hx
  have hn := S.generic_extension h hg
  have dc := (S.full_choice h hg.1 hn hc).dependentChoice hn
  have sub := S.includes h hg.1
  obtain ⟨d,hd,ed⟩ := path_name h hw hs.1
  have xr : X ∈ reals (S.ext G) := (S.mem_ext G _).mpr ⟨d,hd,ed X hx.1⟩
  obtain ⟨g,hg',tr⟩ := internal_trace hn dc (sub hW) (sub hl) (sub hC) (sub hb) xr he
  obtain ⟨u,hu,eu⟩ := (S.mem_ext G _).mp hg'
  obtain ⟨P,hP⟩ := trace_forcing h hc hw hs hW hl hC hb hu
  obtain ⟨p,hp,ep⟩ := (hP X hx).mp ⟨g,eu,tr⟩
  exact ⟨u,hu,p,hp,fun Y hy py => (hP Y hy).mpr ⟨p,py,ep⟩⟩

end Idempotent_Ultrafilters.Universe.Pure
