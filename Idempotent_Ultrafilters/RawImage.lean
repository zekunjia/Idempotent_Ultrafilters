module

public import Idempotent_Ultrafilters.RawComplete
public import Idempotent_Ultrafilters.RawSep
public import Idempotent_Ultrafilters.RawPower
public import Idempotent_Ultrafilters.UniverseCollects

/-! # Collecting witnesses from a ground set of names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)


variable {n : ℕ} {G : Set P}

theorem atoms (h : TransitiveZF M) : S.Atoms :=
  ⟨fun p _ hx _ hy => ⟨S.sound h hx hy p,S.complete h hx hy p⟩,
    fun p _ hx _ hy => S.member_iff h hx hy p⟩

theorem graph_truth (h : TransitiveZF M) (hg : IsFilter G)
    (hm : Meets G (Formula.catalogue S.names)) (φ : Formula (n+2))
    {e a : Fin n → V} (he : ∀ i, e i ∈ M) (ha : ∀ i, S.value G (e i) = a i)
    {b z : V} (hb : b ∈ M) (hz : z ∈ M) :
    Graph (S.ext G) φ a (S.value G b) (S.value G z) ↔
      ∃ p ∈ G, S.evaluate φ (ForcingName.bind b z e) (S.code p) := by
  apply S.truth_cons (S.atoms h) hg hm φ (Definable.cons_mem hb he) _ hz
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp only [Fin.cons_succ, ha]

theorem graph_def (h : TransitiveZF M) (φ : Formula (n+2))
    {e : Fin n → V} (he : ∀ i, e i ∈ M) :
    Definable M fun v : Env 3 => S.evaluate φ (ForcingName.bind (v 1) (v 2) e) (v 0) := by
  apply S.evaluate_def (a := fun v : Env 3 => ForcingName.bind (v 1) (v 2) e) h φ (first M 2)
  intro i
  cases i using Fin.cases with
  | zero => exact Term.var M 2
  | succ j =>
    cases j using Fin.cases with
    | zero => exact Term.var M 1
    | succ k => simpa only [ForcingName.bind, Fin.cons_succ] using Term.param (n := 3) (he k)

theorem collects (h : TransitiveZF M) (hg : IsFilter G)
    (hm : Meets G (Formula.catalogue S.names)) : Collects (S.ext G) := by
  intro n φ a ha X hX htotal
  choose e he hv using fun i => (S.mem_ext G (a i)).mp (ha i)
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G X).mp hX
  have hs : subs x ∈ M := h.unions _ (h.unions _ hx)
  obtain ⟨B,hB,hbound⟩ := gather h S.inside hs
    (R := fun p b z => S.evaluate φ (ForcingName.bind b z e) p) (S.graph_def h φ he)
  obtain ⟨C,hc,heq⟩ := cross_mem h S.inside hB
  refine ⟨S.value G C,(S.mem_ext G _).mpr ⟨_,hc,rfl⟩,?_⟩
  intro u hu
  obtain ⟨v,hv',hsat⟩ := htotal u hu
  obtain ⟨_,_,b,hedge,rfl⟩ := (S.mem_value G _ _).mp hu
  obtain ⟨z,hz,rfl⟩ := (S.mem_ext G _).mp hv'
  have hb := child_inside h hx hedge
  obtain ⟨p,hp,ht⟩ := (S.graph_truth h hg hm φ he hv hb hz).mp hsat
  obtain ⟨y,hy,hy'⟩ := hbound _ (S.point p) _ (child hedge) ⟨z,hz,ht⟩
  exact ⟨_,(S.mem_value G _ _).mpr ⟨p,hp,y,(heq _).mpr ⟨_,S.point p,y,hy,rfl⟩,rfl⟩,
    (S.graph_truth h hg hm φ he hv hb (h.transitive hB hy)).mpr ⟨p,hp,hy'⟩⟩

end Idempotent_Ultrafilters.Universe.Site
