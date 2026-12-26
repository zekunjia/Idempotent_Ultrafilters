module

public import Idempotent_Ultrafilters.ArithPattern
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Free ultrafilters preserving arithmetical rows

Enumerate all arithmetic binary relations. At each step thin the
current reservoir to an arithmetic diagonal for the next relation.
A free ultrafilter containing all the diagonals agrees on every row
of that relation with its arithmetic bit test. The ultrafilter itself
need not have any arithmetical presentation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Set Filter

theorem Rows.extend {s : ℕ → Set ℕ} (hi : ∀ n, (s n).Infinite)
    (hd : ∀ n, s (n+1) ⊆ s n) :
    ∃ U : Ultrafilter ℕ, Free U ∧ ∀ n, s n ∈ U := by
  choose f hf hg using fun n => (hi n).exists_gt n
  have mono : Antitone s := antitone_nat_of_succ_le hd
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have tail (k : ℕ) : Ici k ∈ V := Ultrafilter.of_le _ (Ici_mem_atTop k)
  refine ⟨V.map f,?_,?_⟩
  · intro n
    apply Ultrafilter.compl_mem_iff_notMem.mp
    rw [Ultrafilter.mem_map]
    exact mem_of_superset (tail n) fun i h =>
      (lt_of_le_of_lt h (hg i)).ne'
  · intro n
    rw [Ultrafilter.mem_map]
    exact mem_of_superset (tail n) fun i h => mono h (hf i)

theorem Rows.enumerate :
    ∃ R : ℕ → (ℕ × ℕ → Prop), (∀ n, A (R n)) ∧ ∀ P, A P → ∃ n, R n = P := by
  let F := {P : ℕ × ℕ → Prop | A P}
  have ne : F.Nonempty := ⟨fun p => p.1 < p.2,A.prim (Primrec.nat_lt.comp Primrec.fst Primrec.snd)⟩
  obtain ⟨R,e⟩ := (A.countable (ℕ × ℕ)).exists_eq_range ne
  exact ⟨R,fun n => (Set.ext_iff.mp e _).mpr ⟨n,rfl⟩,fun P hp => (Set.ext_iff.mp e P).mp hp⟩

theorem row_ultrafilter_of {D : Set ℕ} (hd : A fun i => i ∈ D) (hi : D.Infinite) :
    ∃ U : Ultrafilter ℕ, Free U ∧ D ∈ U ∧
      ∀ P : ℕ × ℕ → Prop, A P → A fun n => {m | P (n,m)} ∈ U := by
  obtain ⟨R,hr,he⟩ := Rows.enumerate
  let s : ℕ → Set ℕ := Nat.rec D (fun i S => Rows.Diagonal S (R i))
  have si (i : ℕ) : (s i).Infinite := by
    induction i with
    | zero => exact hi
    | succ i ih => exact Rows.diagonal_inf (R i) ih
  have sa (i : ℕ) : A fun n => n ∈ s i := by
    induction i with
    | zero => exact hd
    | succ i ih => exact Rows.diagonal_test ih (hr i)
  obtain ⟨U,hu,hs⟩ := Rows.extend si fun n => Rows.diagonal_sub (s n) (R n)
  refine ⟨U,hu,hs 0,?_⟩
  intro P hp
  obtain ⟨i,rfl⟩ := he P hp
  exact (Rows.bit_test (sa i) (hr i)).congr (Rows.diagonal_rows (R i) (si i) hu (hs (i+1)))

theorem row_ultrafilter :
    ∃ U : Ultrafilter ℕ, Free U ∧
      ∀ P : ℕ × ℕ → Prop, A P → A fun n => {m | P (n,m)} ∈ U := by
  have hd : A fun n : ℕ => n ∈ (univ : Set ℕ) :=
    (A.prim (Primrec.nat_le.comp (Primrec.const 0) Primrec.id)).congr fun _ => by simp
  obtain ⟨U,hu,_,he⟩ := row_ultrafilter_of hd infinite_univ
  exact ⟨U,hu,he⟩

end Idempotent_Ultrafilters.Higher.Arith
