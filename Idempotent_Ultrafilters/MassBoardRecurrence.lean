module

public import Idempotent_Ultrafilters.MassCircuitTruth

/-!
# Simultaneous return at finitely many translated labels

A finite collection of requests may involve arbitrarily many distinct
shifts. All of them are coded in the smaller model, even when selected
externally. The null exceptional set may depend on the requests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit

open scoped Classical Topology

set_option synthInstance.maxSize 512

variable {N W : Set V} {B : V} {v : Mixed.Family} {R U : Set ℕ}

def boardWindow (F : Finset (Member (masks N) × Member B)) (U : Set ℕ) (k n : ℕ) :
    Set (Board N B) :=
  {b | ∃ m ≤ n, k ≤ m ∧ m ∈ U ∧ ∀ p ∈ F, agrees p.2 m (side p.1 b)}

theorem boardWindow_clopen (F : Finset (Member (masks N) × Member B))
    (U : Set ℕ) (k n : ℕ) : IsClopen (boardWindow F U k n) := by
  let S := {m : ℕ | m ≤ n ∧ k ≤ m ∧ m ∈ U}
  have fs : S.Finite := (finite_Iic n).subset fun _ a => a.1
  have eq : boardWindow F U k n =
      ⋃ m ∈ S, ⋂ p ∈ F, {b : Board N B | agrees p.2 m (side p.1 b)} := by
    ext b
    simp only [boardWindow,mem_ofPred_eq,mem_iUnion,mem_iInter,S]
    exact ⟨fun ⟨m,mn,km,mu,t⟩ => ⟨m,⟨mn,km,mu⟩,t⟩,
      fun ⟨m,⟨mn,km,mu⟩,t⟩ => ⟨m,mn,km,mu,t⟩⟩
  rw [eq]
  refine fs.isClopen_biUnion fun m _ => F.finite_toSet.isClopen_biInter fun p _ => ?_
  have c : Continuous (fun b : Board N B =>
      (b (p.1,.inr (p.2,some m)),b (p.1,.inr (p.2,none)))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact (isClopen_discrete {a : Bool × Bool | a.1 = a.2}).preimage c

namespace System

variable (d : System N W v R)

theorem board_window (hu : U ∈ v) (F : Finset (Member (masks N) × Member d.B))
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, 1 - ε ≤ d.table.toMeasure.real (boardWindow F U k n) := by
  let code (p : Member (masks N) × Member d.B) := ZFSet.pair p.1.val p.2.val
  have fin := F.finite_toSet.image code
  have sub : code '' (F : Set _) ⊆ N := by
    rintro _ ⟨p,_,rfl⟩
    exact ordered_mem d.model (d.model.transitive (masks_mem d.model) p.1.property)
      (d.model.transitive d.labels_mem p.2.property)
  obtain ⟨E,_,e⟩ := finite_collection d.model fin sub
  have fe : FiniteV E := fin.subset fun _ a => (e _).mp a
  have inc : E ⊆ ZFSet.prod (masks N) d.B := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := (e _).mp hx
    exact ZFSet.pair_mem_prod.mpr ⟨p.1.property,p.2.property⟩
  obtain ⟨n,bound⟩ := d.valid.2.2 E fe inc _ (mem_family.mpr hu) k ε he
  have cl := boardWindow_clopen F U k n
  refine ⟨n,ge_of_tendsto (d.reads _ cl) ?_⟩
  filter_upwards [bound.filter_mono (Ultrafilter.of_le _)] with i hi
  have a := active_alg d.model d.universe_mem d.labels_mem
  have l := trial_active d.model d.universe_mem d.labels_mem d.sub d.valid.2.1 fe inc (real U) k n i
  have r := a.clopen _ (board_active d.model d.universe_mem d.labels_mem d.sub d.valid i) _ cl
  refine hi.le.trans (d.charge.mono d.model (d.model.transitive a.family l)
    (d.model.transitive a.family r) ?_)
  intro x hx
  obtain ⟨wx,m,mn,km,mu,eq⟩ := mem_trial.mp hx
  exact ZFSet.mem_sep.mpr ⟨wx,m,mn,km,mem_real.mp mu,fun p hp =>
    agrees_of_equation d.model d.sub p.1 p.2 m i (eq _ ((e _).mpr ⟨p,hp,rfl⟩))⟩

theorem recurrence (hu : U ∈ v) (F : Finset (Member (masks N) × Member d.B)) :
    ∀ᵐ b ∂d.table.toMeasure, {m ∈ U | ∀ p ∈ F, agrees p.2 m (side p.1 b)}.Infinite := by
  have later (k : ℕ) :
      ∀ᵐ b ∂d.table.toMeasure, ∃ m ≥ k, m ∈ U ∧ ∀ p ∈ F, agrees p.2 m (side p.1 b) := by
    let bad := {b : Board N d.B | ¬ ∃ m ≥ k, m ∈ U ∧ ∀ p ∈ F, agrees p.2 m (side p.1 b)}
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff).mp
    change d.table.toMeasure.real bad = 0
    by_contra ne
    have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
    obtain ⟨n,hn⟩ := d.board_window hu F k (half_pos pos)
    have sub : bad ⊆ (boardWindow F U k n)ᶜ := by
      rintro b hb ⟨m,_,km,mu,eq⟩
      exact hb ⟨m,km,mu,eq⟩
    have lim := measureReal_mono (μ := d.table.toMeasure) sub
    rw [measureReal_compl (Law.Cube.measurable (boardWindow_clopen F U k n))] at lim
    have one : d.table.toMeasure.real univ = 1 := by simp [measureReal_def]
    linarith
  filter_upwards [ae_all_iff.mpr later] with b hb
  intro fin
  obtain ⟨k,hk⟩ := fin.bddAbove
  obtain ⟨m,km,e⟩ := hb (k+1)
  exact (Nat.not_succ_le_self k) (km.trans (hk e))

variable {c : Word ↪ ℕ} {T : Law.Tests} {s : ℕ → Member d.B}

theorem recurrence_tests (hu : U ∈ v) (a : Interprets d.law c s T)
    (F : Finset (Member (masks N) × ℕ)) :
    ∀ᵐ b ∂d.table.toMeasure, {m ∈ U | ∀ p ∈ F, T p.2 (sample c s (side p.1 b)) m =
      (sample c s (side p.1 b)).2 p.2}.Infinite := by
  have each (p : Member (masks N) × ℕ) :
      ∀ᵐ b ∂d.table.toMeasure, ∀ i m,
        T i (sample c s (side p.1 b)) m = side p.1 b (.inr (s i,some m)) := by
    have same := d.reads.same d.model d.universe_mem d.labels_mem d.sub d.valid
      p.1 (origin d.model)
    have read : Interprets (d.table.map (side p.1)) c s T := same.symm ▸ a
    exact ae_of_ae_map (side_measurable p.1).aemeasurable read
  let f (p : Member (masks N) × ℕ) := (p.1,s p.2)
  have all := (ae_ball_iff F.finite_toSet.countable).mpr fun p _ => each p
  filter_upwards [d.recurrence hu (F.image f),all] with b recur bits
  refine Set.Infinite.mono ?_ recur
  intro m hm
  refine ⟨hm.1,fun p hp => ?_⟩
  exact (bits p hp p.2 m).trans (hm.2 _ (Finset.mem_image_of_mem f hp))

end System

/-- The same table works simultaneously for all presented tests.
No membership of the enumeration in the smaller model is needed. -/
theorem Circuit.Presentation.recurrence {c : Word ↪ ℕ} {C : Listing}
    (L : Circuit.Presentation N W c C) (d : System N W v R)
    (hu : U ∈ v) (F : Finset (Member (masks N) × ℕ)) :
    ∀ᵐ b ∂d.table.toMeasure, {m ∈ U | ∀ p ∈ F,
      C.tests p.2 (sample c (L.labels d) (side p.1 b)) m =
        (sample c (L.labels d) (side p.1 b)).2 p.2}.Infinite :=
  d.recurrence_tests hu (L.interprets d) F

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
