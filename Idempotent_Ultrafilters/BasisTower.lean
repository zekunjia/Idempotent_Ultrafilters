module

public import Idempotent_Ultrafilters.BasisStep

/-! # Totality and agreement of the internally enumerated records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisOrder

open ForcingName Bases
open scoped Classical

variable {M : Set V} {R : OrderRel} {A d t X S : Set ℕ}

theorem Scheme.fresh_record (r : Scheme M R)
    (list : Listed R d A) (prev : ∀ X, R X A → Stage M R X) (least : Least M R A S) :
    Record R d (pack fun i => update M R A S (row d i)) A ∧
      Entry d (pack fun i => update M R A S (row d i)) A S := by
  let t := pack fun i => update M R A S (row d i)
  have read (Y U : Set ℕ) (e : Entry d t Y U) : U = update M R A S Y := by
    obtain ⟨i,rfl,rfl⟩ := e
    exact row_pack _ i
  have cover : Covers R d t A := by
    intro Y
    rw [list]
    exact ⟨fun ⟨i,e⟩ => ⟨_,i,e,rfl⟩,fun ⟨_,i,e,_⟩ => ⟨i,e⟩⟩
  have pick (Y U : Set ℕ) (e : Entry d t Y U) (lt : R Y A) : U = lookup M R Y := by
    have ne : Y ≠ A := fun eq => r.irrefl A (eq ▸ lt)
    rw [read Y U e,update,ite_eq_right ne]
  have finish (U : Set ℕ) (e : Entry d t A U) : U = S := by
    rw [read A U e,update,ite_eq_left rfl]
  obtain ⟨U,eu⟩ := (cover A).mp (Or.inr rfl)
  rw [finish U eu] at eu
  refine ⟨⟨cover,?_⟩,eu⟩
  intro Y T et
  have gy := (cover Y).mpr ⟨T,et⟩
  have check := eligible_iff r cover gy (fun Z l V e => pick Z V e (r.lower l gy))
  have sel : Least M R Y T := by
    rcases gy with l|rfl
    · rw [pick Y T et l]
      exact (prev Y l).least
    · rw [finish _ et]
      exact least
  exact ⟨(check _).mpr sel.1,fun V e => sel.2 V ((check _).mp e)⟩

theorem Scheme.agree (r : Scheme M R) (h : TransitiveZF M)
    (prev : ∀ X, R X A → Stage M R X) (ms : S ∈ reals M) (least : Least M R A S)
    {U : Set ℕ} (md : d ∈ reals M) (mt : t ∈ reals M) (rec : Record R d t X)
    (e : Entry d t A U) : U = S := by
  have check := eligible_iff r rec.1 ((rec.1 A).mpr ⟨U,e⟩)
    (fun Y lt _ et => (prev Y lt).unique md mt rec et)
  obtain ⟨valid,minimal⟩ := rec.2 A U e
  rcases r.tri (entry_mem h md mt e).2 ms with lt|eq|gt
  · exact (least.2 _ ((check _).mp valid) lt).elim
  · exact eq
  · exact (minimal _ ((check _).mpr least.1) gt).elim

theorem Scheme.stage (r : Scheme M R) (h : TransitiveZF M) (A : Set ℕ) :
    A ∈ reals M → Stage M R A := by
  induction A using r.wf.induction with
  | h A ih =>
    intro ma
    have prev (Y : Set ℕ) (e : R Y A) := ih Y e (r.restricted e).1
    obtain ⟨d,md,list⟩ := r.segment A ma
    obtain ⟨S,ms,least⟩ := r.step h ma md list prev
    have report : Reports M R A S :=
      ⟨d,md,_,update_mem h r ma md ms,r.fresh_record list prev least⟩
    have eq : lookup M R A = S := by
      ext i
      constructor
      · rintro ⟨U,_,⟨d,md,t,mt,rec,e⟩,hi⟩
        rwa [← r.agree h prev ms least md mt rec e]
      · exact fun hi => ⟨S,ms,report,hi⟩
    constructor
    · rwa [eq]
    · rwa [eq]
    · rwa [eq]
    · intro u v X T mu mv rec e
      exact (r.agree h prev ms least mu mv rec e).trans eq.symm

theorem Stage.member (s : Stage M R A) (ma : A ∈ reals M) :
    A ∈ accepts M R ↔ Positive (lookup M R A) A := by
  constructor
  · rintro ⟨_,S,_,⟨d,md,t,mt,rec,e⟩,p⟩
    rwa [← s.unique md mt rec e]
  · exact fun p => ⟨ma,_,s.inside,s.report,p⟩

end Idempotent_Ultrafilters.Universe.BasisOrder
