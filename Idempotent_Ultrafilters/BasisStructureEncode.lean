module

public import Idempotent_Ultrafilters.BasisStructureEncodeBase

/-!
# Coding an internal countable transitive set by a marked relation

The membership relation and the locations of all numerals are coded
inside the same universe. Transitivity ensures that the recorded
predecessors determine each element, including the two marked reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open ForcingName

variable {M : Set V} {D : V} {e : ℕ → V}

/-- The edge code is a real in the model containing the enumeration. -/
theorem edges (h : TransitiveZF M) (me : omegaGraph e ∈ M) :
    ∃ r ∈ reals M, ∀ i j, edge r i j ↔ e i ∈ e j := by
  let r := {n | ∃ i j, Bases.cell i j = n ∧ e i ∈ e j}
  have mr : r ∈ reals M := by
    have d : Definable M (fun v : Env 1 => num (v 0) ∈ r) := by
      apply exNat h
      apply exNat h
      have i := ((first M 1).num h).lift
      have j := (first M 2).num h
      exact (((numbered h i j).eq ((first M 0).num h).lift.lift).congr
        fun _ _ => nat_inj.eq_iff).and ((Diagonal.term h me i).mem (Diagonal.term h me j))
    exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ r) d).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨r,mr,fun i j => ⟨?_,fun p => ⟨i,j,rfl,p⟩⟩⟩
  rintro ⟨a,b,hc,p⟩
  obtain ⟨rfl,rfl⟩ := Bases.cell_injective hc
  exact p

theorem locations (h : TransitiveZF M) (me : omegaGraph e ∈ M)
    (hn : ∀ n, nat n ∈ Set.range e) :
    ∃ f, MapCode M f ∧ ∀ n, e (f n) = nat n := by
  let P (n i : ℕ) := e i = nat n
  have d : Diagonal.BinaryTest M P := fun i j => (Diagonal.term h me j).eq i
  have z : ∀ n, ∃ i, P n i := hn
  exact ⟨Diagonal.pick z,omegaGraph_of_term h (Diagonal.least h d z ((first M 0).num h)),
    Diagonal.pick_spec z⟩

private theorem extensional {r : Set ℕ} (tr : D.IsTransitive)
    (inj : Function.Injective e) (er : Set.range e = {z | z ∈ D})
    (edge_iff : ∀ i j, edge r i j ↔ e i ∈ e j) : Extensional r := by
  have inside (i : ℕ) : e i ∈ D := (Set.ext_iff.mp er _).mp (Set.mem_range_self i)
  intro i j same
  apply inj
  ext z
  have agree (hz : z ∈ D) : z ∈ e i ↔ z ∈ e j := by
    obtain ⟨k,rfl⟩ := (Set.ext_iff.mp er z).mpr hz
    exact (edge_iff k i).symm.trans ((same k).trans (edge_iff k j))
  exact ⟨fun m => (agree (tr.mem_trans m (inside i))).mp m,
    fun m => (agree (tr.mem_trans m (inside j))).mpr m⟩

/-- Encode a structure with two designated reals. No internal choice is
needed, and the marked reals may coincide with one another or with numerals. -/
theorem encode (h : TransitiveZF M) (md : D ∈ M) (tr : D.IsTransitive) (sd : SmallSet M D)
    (hn : ∀ n, nat n ∈ D) {X Y : Set ℕ} (hx : real X ∈ D) (hy : real Y ∈ D)
    (φ : Formula 2)
    (hp : φ.sat {z | z ∈ D} (Fin.cons (real X) (Fin.cons (real Y) Fin.elim0))) :
    Represents M φ X Y := by
  have inf : {z | z ∈ D}.Infinite := by
    apply (Set.infinite_range_of_injective nat_inj).mono
    rintro _ ⟨n,rfl⟩
    exact hn n
  obtain ⟨e,me,inj,er⟩ := enumerate_small h md sd inf
  have onto (z : V) (hz : z ∈ D) : ∃ i, e i = z := (Set.ext_iff.mp er z).mpr hz
  obtain ⟨r,mr,he⟩ := edges h me
  obtain ⟨f,mf,nf⟩ := locations h me fun n => onto _ (hn n)
  obtain ⟨x,ex⟩ := onto _ hx
  obtain ⟨y,ey⟩ := onto _ hy
  have wf : WellFounded (edge r) :=
    Subrelation.wf (fun p => (he _ _).mp p) (InvImage.wf e ZFSet.mem_wf)
  have addr (n i : ℕ) : nat n = e i ↔ f n = i := by rw [← nf,inj.eq_iff]
  have names (a : ℕ) (A : Set ℕ) (ea : e a = real A) : Names r f a A := by
    intro i
    simp only [he,ea,mem_real_iff,addr]
  refine ⟨r,mr,wf,extensional tr inj er he,f,mf,?_,x,y,names x X ex,names y Y ey,?_⟩
  · intro n i
    rw [he,nf,mem_nat_iff]
    simp only [addr]
  · rw [sat_map inj he,er,Fin.comp_cons,Fin.comp_cons,ex,ey]
    have empty : e ∘ (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 := funext fun i => i.elim0
    rwa [empty]

end Idempotent_Ultrafilters.Universe.BasisStructure
