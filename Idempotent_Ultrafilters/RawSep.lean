module

public import Idempotent_Ultrafilters.RawFormula
public import Idempotent_Ultrafilters.RawGather

/-! # Separation for the extension by ground-coded names

Each surviving edge is labeled by a common strengthening of an original
edge label and a condition forcing the separating formula. Both tests
are definable over the ground domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {n : ℕ} {G : Set P}

def keep (x : V) (φ : Formula (n+1)) (e : Fin n → V) (p y : V) :=
  (∃ q ∈ S.carrier, S.refines p q ∧ ZFSet.pair q y ∈ x) ∧
    S.evaluate φ (Fin.cons y e) p

theorem keep_def (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    (φ : Formula (n+1)) {e : Fin n → V} (he : ∀ i, e i ∈ M) :
    Definable M (fun v : Env 2 => S.keep x φ e (v 0) (v 1)) := by
  unfold keep
  apply Definable.and
  · apply Tower.bex h (Term.param S.inside)
    have q := first M 2
    exact (S.test (first M 1).weaken q).and
      ((q.pair (Term.var M (1 : Fin 2)).weaken h).mem (Term.param hx))
  · apply S.evaluate_def h φ (a := fun v : Env 2 => Fin.cons (v 1) e) (first M 1)
    intro i
    cases i using Fin.cases with
    | zero => exact Term.var M 1
    | succ i => simpa only [Fin.cons_succ] using Term.param (n := 2) (he i)

/-- Interpret an instance with the candidate element in the leading slot. -/
theorem truth_cons (hat : S.Atoms) (hg : IsFilter G)
    (hm : Meets G (Formula.catalogue S.names)) (φ : Formula (n+1))
    {e a : Fin n → V} (he : ∀ i, e i ∈ M) (ha : ∀ i, S.value G (e i) = a i)
    {y : V} (hy : y ∈ M) :
    φ.sat (S.ext G) (Fin.cons (S.value G y) a) ↔
      ∃ p ∈ G, S.evaluate φ (Fin.cons y e) (S.code p) := by
  let u : Fin (n+1) → V := Fin.cons y e
  let v : Fin (n+1) → Name P := fun i => S.unpack (u i)
  have hu : ∀ i, u i ∈ M := Definable.cons_mem hy he
  have hv : ∀ i, v i ∈ S.names := fun i => ⟨_,hu i,rfl⟩
  have hval : Formula.eval G v = Fin.cons (S.value G y) a := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change S.value G ((Fin.cons y e : Fin (n+1) → V) i.succ) = _
      simp only [Fin.cons_succ,ha]
  have ht := Formula.truth (φ := φ) hg (Formula.catalogue_meets hm hv)
  rw [hval] at ht
  exact ht.trans (exists_congr fun p => and_congr_right
    fun _ => (S.evaluate_iff hat φ hu p).symm)

theorem separation (h : TransitiveZF M) (hat : S.Atoms) {G : Set P}
    (hg : IsFilter G) (hm : Meets G (Formula.catalogue S.names)) :
    Separate (S.ext G) := by
  intro n φ a ha X hX
  choose e he hv using fun i => (S.mem_ext G (a i)).mp (ha i)
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G X).mp hX
  have hsub : subs x ∈ M := h.unions _ (h.unions _ hx)
  obtain ⟨C,hc,hC⟩ := relation_set h S.inside hsub (R := S.keep x φ e)
    (S.keep_def h hx φ he)
  refine ⟨S.value G C,(S.mem_ext G _).mpr ⟨_,hc,rfl⟩,?_⟩
  intro z
  rw [S.mem_value,S.mem_value]
  constructor
  · rintro ⟨p,hp,y,hcy,rfl⟩
    obtain ⟨l,_,t,ht,hk,eq⟩ := (hC _).mp hcy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨⟨q,hq,hle,hxy⟩,hf⟩ := hk
    obtain ⟨r,rfl⟩ := (S.elements q).mp hq
    exact ⟨⟨r,hg.upward hp ((S.law p r).mp hle),t,hxy,rfl⟩,
      (S.truth_cons hat hg hm φ he hv (h.transitive hsub ht)).mpr ⟨p,hp,hf⟩⟩
  · rintro ⟨⟨q,hq,y,hxy,rfl⟩,hs⟩
    have hy := child_inside h hx hxy
    obtain ⟨p,hp,hf⟩ := (S.truth_cons hat hg hm φ he hv hy).mp hs
    obtain ⟨r,hr,hrp,hrq⟩ := hg.common hp hq
    have hu := Definable.cons_mem hy he
    have hfr := (S.evaluate_iff hat φ hu r).mpr
      ((φ.compile S.names (fun i => S.unpack ((Fin.cons y e : Fin (n+1) → V) i))).stronger
        hrp ((S.evaluate_iff hat φ hu p).mp hf))
    exact ⟨r,hr,y,(hC _).mpr ⟨_,S.point r,y,child hxy,
      ⟨⟨_,S.point q,(S.law r q).mpr hrq,hxy⟩,hfr⟩,rfl⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Site
