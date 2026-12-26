module

public import Idempotent_Ultrafilters.SampleRead
public import Idempotent_Ultrafilters.StageBook

/-!
# Reading profiles from a pair of ground tables

One table records affirmative labels, and another records individual
digits of the real at each label. The enumeration of the labels and the
sample need not be available in the forcing extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set
open Law (Tests Sample Realizes testSet)

variable {B : Set V} {I : Type} [Preorder I]

structure SampleNames (S : Site B I) where
  labels : V
  yes : V
  rows : V
  labels_mem : labels ∈ B
  yes_mem : yes ∈ B
  rows_mem : rows ∈ B

namespace SampleNames

variable {S : Site B I} (N : SampleNames S) {G : Set I} {F : Tests} {s : Sample}

def Hit (S : Site B I) (G : Set I) (T x : V) : Prop :=
  ∃ p ∈ G, ZFSet.pair (S.code p) x ∈ T

def row (G : Set I) (z : V) : Set ℕ :=
  {n | Hit S G N.rows (ZFSet.pair z (nat n))}

def Reads (G : Set I) (F : Tests) (s : Sample) : Prop :=
  ∃ ℓ : ℕ → V, (∀ i, ℓ i ∈ N.labels) ∧ (∀ z ∈ N.labels, ∃ i, ℓ i = z) ∧
    (∀ i, s.2 i = true ↔ Hit S G N.yes (ℓ i)) ∧
    ∀ i n, F i s n = true ↔ Hit S G N.rows (ZFSet.pair (ℓ i) (nat n))

/-- Each ground table has one label whose digits agree with the table
in every generic filter. The ground events need not be identical. -/
def Complete : Prop :=
  ∀ T ∈ B, (∀ x ∈ T, ∃ p ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair p i = x) →
    ∃ z ∈ N.labels, ∀ G, S.GroundGeneric G → ∀ n, n ∈ N.row G z ↔ Hit S G T (nat n)

theorem hit_iff (S : Site B I) (G : Set I) (T x : V) :
    Hit S G T x ↔ ∃ p ∈ S.labels G, ZFSet.pair p x ∈ T := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,e⟩
  · rintro ⟨u,hu,e⟩
    obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hu
    exact ⟨p,hp,e⟩

theorem hit_def (h : TransitiveZF B) (hg : S.GroundGeneric G)
    {T : V} (ht : T ∈ B) {k : ℕ} {x : Env k → V} (hx : Term (S.ext G) x) :
    Definable (S.ext G) fun v => Hit S G T (x v) := by
  have hn := S.generic_extension h hg
  simp only [hit_iff]
  apply Tower.bex hn (Term.param (S.generic_mem h hg.1))
  exact (Term.param (S.includes h hg.1 ht)).relation (first _ k) hx.weaken hn

theorem row_term (h : TransitiveZF B) (hg : S.GroundGeneric G)
    {k : ℕ} {z : Env k → V} (hz : Term (S.ext G) z) :
    RealTerm (S.ext G) fun v => N.row G (z v) := by
  have hn := S.generic_extension h hg
  exact realAbstraction hn (fun v n => Hit S G N.rows (ZFSet.pair (z v) (nat n)))
    (hit_def h hg N.rows_mem (hz.weaken.pair ((first _ k).num hn) hn))

theorem row_mem (h : TransitiveZF B) (hg : S.GroundGeneric G) {z : V} (hz : z ∈ N.labels) :
    N.row G z ∈ reals (S.ext G) :=
  (N.row_term h hg (Term.param (n := 0)
    (S.includes h hg.1 (h.transitive N.labels_mem hz)))).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem internal (h : TransitiveZF B) (hg : S.GroundGeneric G) (hr : N.Reads G F s) :
    family (answerFamily F s) ∈ S.ext G := by
  have hn := S.generic_extension h hg
  obtain ⟨D,hd,ed⟩ := (hit_def h hg N.yes_mem (first _ 0)).separate hn
    (S.includes h hg.1 N.labels_mem)
  obtain ⟨U,hu,eu⟩ := (N.row_term h hg (first _ 0)).image hn hd
  obtain ⟨ℓ,hℓ,surj,yes,row⟩ := hr
  have eq (i) : N.row G (ℓ i) = testSet F s i := Set.ext fun n => (row i n).symm
  suffices family (answerFamily F s) = U by rwa [this]
  apply ZFSet.ext
  intro x
  rw [mem_family_iff,eu]
  constructor
  · rintro ⟨X,⟨i,rfl,hi⟩,rfl⟩
    exact ⟨_,(ed _).mpr ⟨hℓ i,(yes i).mp hi⟩,congrArg real (eq i)⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,b⟩ := (ed _).mp hz
    obtain ⟨i,rfl⟩ := surj z a
    exact ⟨_,⟨i,(eq i).symm,(yes i).mpr b⟩,rfl⟩

theorem coverage (h : TransitiveZF B) (hg : S.GroundGeneric G) (hr : N.Reads G F s)
    (hc : N.Complete) : range (testSet F s) = reals (S.ext G) := by
  obtain ⟨ℓ,hℓ,surj,_,row⟩ := hr
  ext X
  constructor
  · rintro ⟨i,rfl⟩
    have e : testSet F s i = N.row G (ℓ i) := Set.ext fun n => row i n
    rw [e]
    exact N.row_mem h hg (hℓ i)
  · intro hx
    obtain ⟨T,ht,sub,read⟩ := S.ground_table h hg (mem_reals.mp hx)
    obtain ⟨z,hz,ev⟩ := hc T ht sub
    obtain ⟨i,rfl⟩ := surj _ hz
    refine ⟨i,Set.ext fun n => ?_⟩
    change F i s n = true ↔ n ∈ X
    rw [row,← mem_real,read _ (nat_mem_omega n),← hit_iff]
    exact ev G hg n

theorem realized (h : TransitiveZF B) (hg : S.GroundGeneric G) (hr : N.Reads G F s)
    (hc : N.Complete) {Y : Set ℕ} (hy : Realizes F s Y) :
    family (answerFamily F s) ∈ S.ext G ∧ Mixed.FreeOn (reals (S.ext G)) (answerFamily F s) ∧
      ListsFilter F s (answerFamily F s) :=
  ⟨N.internal h hg hr,answerFamily.free (S.generic_extension h hg)
    (N.coverage h hg hr hc) hy,answerFamily.lists F s⟩

end SampleNames

end Idempotent_Ultrafilters.Universe
