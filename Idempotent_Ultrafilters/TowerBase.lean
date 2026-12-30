module

public import Idempotent_Ultrafilters.TowerCofinal
public import Idempotent_Ultrafilters.UniverseBits

/-! # A canonical reservoir below every earlier stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

noncomputable section


variable {E F a b : V}

def base (E F : V) := diag (Fits E F)

theorem base_term {M : Set V} {k : ℕ} {e f : Env k → V} (h : TransitiveZF M)
    (he : Term M e) (hf : Term M f) : RealTerm M fun v => base (e v) (f v) :=
  diag_term h (Q := fun v => Fits (e v) (f v))
    fun ρ => fits_def h (he.reindex ρ) (hf.reindex ρ)

theorem base_mem {M : Set V} (h : TransitiveZF M) (he : E ∈ M) (hf : F ∈ M) :
    base E F ∈ reals M :=
  (base_term h (Term.param he) (Term.param hf)).closed Fin.elim0 (fun i => Fin.elim0 i)

structure Decreasing (F : V) : Prop where
  inf : ∀ a ∈ F, (pool a).Infinite
  dec : ∀ a ∈ F, ∀ b ∈ F, ht a ∈ ht b → (pool b \ pool a).Finite

theorem Decreasing.combine (t : Rows F) (s : Decreasing F) (ma : a ∈ F) (mb : b ∈ F)
    {A B : Set ℕ} (x : (pool a \ A).Finite) (y : (pool b \ B).Finite) :
    ∃ w ∈ F, (pool w \ (A ∩ B)).Finite := by
  rcases (t.ordinal _ ma).mem_trichotomous (t.ordinal _ mb) with e|e|e
  · exact ⟨b,mb,by rw [sdiff_inter]; exact (Bits.finite_trans (s.dec _ ma _ mb e) x).union y⟩
  · obtain rfl := t.rigid _ ma _ mb e
    exact ⟨a,ma,by rw [sdiff_inter]; exact x.union y⟩
  · exact ⟨a,ma,by rw [sdiff_inter]; exact x.union (Bits.finite_trans (s.dec _ mb _ ma e) y)⟩

theorem fits_infinite (pr : Proper E) (t : Rows F) (ready : Ready E F)
    (s : Decreasing F) (n : ℕ) : {m | ∀ j ≤ n, Fits E F j m}.Infinite := by
  by_cases ne : ∃ a, a ∈ F
  · obtain ⟨a,ma⟩ := ne
    have one (j : ℕ) : ∃ w ∈ F, (pool w \ {m | Fits E F j m}).Finite := by
      by_cases ex : ∃ b ∈ F, Request E F j b
      · obtain ⟨b,mb,r⟩ := ex
        refine ⟨b,mb,?_⟩
        rw [sdiff_eq_empty.mpr (show pool b ⊆ {m | Fits E F j m} from
          fun _ hm x mx r' => (Request.unique t pr ready mb mx r r') ▸ hm)]
        exact finite_empty
      · refine ⟨a,ma,?_⟩
        rw [sdiff_eq_empty.mpr (show pool a ⊆ {m | Fits E F j m} from
          fun _ _ x mx r => (ex ⟨x,mx,r⟩).elim)]
        exact finite_empty
    have many : ∃ w ∈ F, (pool w \ {m | ∀ j ≤ n, Fits E F j m}).Finite := by
      induction n with
      | zero => simpa using one 0
      | succ n ih =>
        obtain ⟨b,mb,p⟩ := ih
        obtain ⟨c,mc,q⟩ := one (n+1)
        have eq : {m | ∀ j ≤ n+1, Fits E F j m} =
            {m | ∀ j ≤ n, Fits E F j m} ∩ {m | Fits E F (n+1) m} := by
          ext m
          simp only [mem_ofPred_eq,mem_inter_iff]
          refine ⟨fun h => ⟨fun i hi => h i (by omega),h _ le_rfl⟩,?_⟩
          rintro ⟨h,h'⟩ j hj
          rcases eq_or_ne j (n+1) with rfl|e
          · exact h'
          exact h j (by omega)
        rw [eq]
        exact s.combine t mb mc p q
    obtain ⟨w,mw,fin⟩ := many
    intro small
    exact s.inf _ mw ((fin.union small).subset (by grind))
  · exact infinite_univ.mono fun _ _ _ _ x mx _ => (ne ⟨x,mx⟩).elim

theorem below (pr : Proper E) (t : Rows F) (ready : Ready E F) (s : Decreasing F) :
    (base E F).Infinite ∧ ∀ a ∈ F, (base E F \ pool a).Finite := by
  have e := fits_infinite pr t ready s
  refine ⟨diag_infinite e,fun a ma => ?_⟩
  obtain ⟨n,b,mb,r,ord⟩ := requested t ready ma
  have p : (base E F \ pool b).Finite :=
    (diag_almost e n).subset fun _ z => ⟨z.1,fun H => z.2 (H b mb r)⟩
  rcases ord with o | o
  · rwa [t.rigid _ ma _ mb o]
  · exact Bits.finite_trans p (s.dec _ ma _ mb o)

end

end Idempotent_Ultrafilters.Universe.Tower
