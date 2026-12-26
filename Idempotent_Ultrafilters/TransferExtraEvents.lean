module

public import Idempotent_Ultrafilters.SampleCardCodes
public import Idempotent_Ultrafilters.RelClosure
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.RawQuotient

/-! # Internally generated events of a forcing site -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {A B : V} {k : ℕ} {a : Env k → V}

/-- Conditions admitting no refinement in a given set. -/
def misses (A : V) := ZFSet.sep
  (fun u => ∀ z ∈ S.carrier, S.refines z u → z ∉ A) S.carrier

theorem misses_sub (A : V) : S.misses A ⊆ S.carrier :=
  fun _ e => (ZFSet.mem_sep.mp e).1

theorem misses_term (h : TransitiveZF M) (ta : Term M a) :
    Term M (fun v => S.misses (a v)) := by
  unfold misses
  apply (Term.param S.inside).comprehend h
  apply Tower.ball h (Term.param S.inside)
  exact (S.test (first M (k+1)) (first M k).weaken).imp
    ((first M (k+1)).mem ta.weaken.weaken).neg

theorem misses_mem (h : TransitiveZF M) (ma : A ∈ M) : S.misses A ∈ M :=
  (S.misses_term h (Term.param ma)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem code_misses (A : V) (p : P) :
    S.code p ∈ S.misses A ↔ ∀ q ≤ p, S.code q ∉ A := by
  rw [misses,ZFSet.mem_sep,and_iff_right (S.point p)]
  constructor
  · exact fun d q e => d _ (S.point q) ((S.law q p).mpr e)
  · intro d z hz e
    obtain ⟨q,rfl⟩ := (S.elements _).mp hz
    exact d q ((S.law q p).mp e)

theorem misses_down (A : V) : S.Downward (S.misses A) :=
  fun {_ _} e a => (S.code_misses _ _).mpr
    fun q l => (S.code_misses _ _).mp a q (l.trans e)

theorem misses_rebase (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (A : V) : (S.rebase h hn sub).misses A = S.misses A := by
  let T := S.rebase h hn sub
  ext x
  by_cases e : x ∈ S.carrier
  · obtain ⟨p,rfl⟩ := (S.elements _).mp e
    exact (T.code_misses A p).trans (S.code_misses A p).symm
  · exact iff_of_false (fun hx => e (T.misses_sub A hx)) (fun hx => e (S.misses_sub A hx))

theorem le_avoid_twice (da : S.Downward A) (sa : A ⊆ S.carrier) :
    A ⊆ S.misses (S.misses A) := by
  intro u hu
  obtain ⟨p,rfl⟩ := (S.elements _).mp (sa hu)
  exact (S.code_misses _ _).mpr fun q e d =>
    (S.code_misses _ _).mp d q le_rfl (da e hu)

theorem misses_anti (e : A ⊆ B) : S.misses B ⊆ S.misses A := by
  intro _ t
  obtain ⟨p,rfl⟩ := (S.elements _).mp (S.misses_sub _ t)
  exact (S.code_misses _ _).mpr fun q l b => (S.code_misses _ _).mp t q l (e b)

theorem misses_regular (da : S.Downward A) (sa : A ⊆ S.carrier) :
    S.misses (S.misses (S.misses A)) = S.misses A :=
  ZFSet.ext fun _ =>
    ⟨fun e => S.misses_anti (S.le_avoid_twice da sa) e,
     fun e => S.le_avoid_twice (S.misses_down A) (S.misses_sub A) e⟩

def occurs (G : Set P) (A : V) := ∃ p ∈ G, S.code p ∈ A

theorem occurs_misses (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (ma : A ∈ M) (da : S.Downward A) : S.occurs G (S.misses A) ↔ ¬ S.occurs G A := by
  constructor
  · rintro ⟨p,hp,x⟩ ⟨q,hq,y⟩
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    exact (S.code_misses _ _).mp x r rp (da rq y)
  · intro hn
    by_contra e
    apply hn
    apply S.hit_of_refinable h hg (F := fun x => x ∈ A) ((first M 0).mem (Term.param ma))
    intro p hp
    by_contra nr
    exact e ⟨p,hp,(S.code_misses _ _).mpr fun q l b => nr ⟨q,l,b⟩⟩

theorem occurs_union (G : Set P) (B : V) :
    S.occurs G (ZFSet.sUnion B) ↔ ∃ A ∈ B, S.occurs G A := by
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨A,hA,v⟩ := ZFSet.mem_sUnion.mp e
    exact ⟨A,hA,p,hp,v⟩
  · rintro ⟨A,hA,p,hp,v⟩
    exact ⟨p,hp,ZFSet.mem_sUnion.mpr ⟨A,hA,v⟩⟩

end Idempotent_Ultrafilters.Universe.Site
