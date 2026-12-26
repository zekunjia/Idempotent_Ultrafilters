module

public import Idempotent_Ultrafilters.FragmentFiltersAddition
public import Idempotent_Ultrafilters.ReflectRelative

/-!
# Arithmetic graphs over a larger domain

A coded transitive fragment supplies the computations and quantifiers.
The larger domain need not itself satisfy any set-theoretic axioms.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open ForcingName Filter Fragment

private theorem graph (f : ℕ → ℕ → ℕ) (hf : NumExpr f) :
    ∀ᶠ N in fragments, ∀ Y : V, N ⊆ {z | z ∈ Y} → (∃ D ∈ Y, N = {z | z ∈ D}) →
      Definable {z | z ∈ Y} (fun v : Env 3 =>
        ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (f i j)) := by
  have t : Test fun _ (v : Env 3) =>
      ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (f i j) := by
    apply Fragment.exNat
    apply Fragment.exNat
    have i := (top 3).num.weaken
    have j := (top 4).num
    have w := fun k : Fin 3 => (Expr.var k).weaken.weaken
    exact ((w 0).eq i).and (((w 1).eq j).and ((w 2).eq (hf i j)))
  obtain ⟨φ, hφ⟩ := t
  filter_upwards [hφ, down, (Expr.omega (n := 0)).closed] with N e tr hw Y sub code
  have hω := hw Fin.elim0 (fun i => Fin.elim0 i)
  have hn (i : ℕ) : nat i ∈ N := tr hω (nat_mem_omega i)
  obtain ⟨D, hd, eq⟩ := code
  let M := {z | z ∈ Y}
  have internal : ∀ {k : ℕ} {x : Env k → V}, Term M x → Definable M fun v => x v ∈ N := by
    intro k x a
    rw [eq]
    exact a.mem (Term.param (show D ∈ M from hd))
  have rel : Definable M (fun v : Env 3 => φ.sat N v) :=
    Reflection.relative_sat sub internal φ (v := id) (Term.var M)
  have m := fun i : Fin 3 => internal (Term.var M i)
  have inside (v : Env 3) (a : v 0 ∈ N) (b : v 1 ∈ N) (c : v 2 ∈ N) : ∀ i, v i ∈ N := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  apply (((m 0).and ((m 1).and (m 2))).and rel).congr
  intro v _
  constructor
  · rintro ⟨⟨a, b, c⟩, p⟩
    exact (e v (inside v a b c)).mpr p
  · rintro ⟨i, j, a, b, c⟩
    have mem := inside v (a.symm ▸ hn i) (b.symm ▸ hn j) (c.symm ▸ hn (f i j))
    exact ⟨⟨mem 0, mem 1, mem 2⟩, (e v mem).mp ⟨i, j, a, b, c⟩⟩

theorem fragment_arithmetic :
    ∀ᶠ N in fragments, ∀ Y : V, N ⊆ {z | z ∈ Y} → (∃ D ∈ Y, N = {z | z ∈ D}) →
      Definable {z | z ∈ Y} (fun v : Env 3 =>
        ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i + j)) ∧
      Definable {z | z ∈ Y} (fun v : Env 3 =>
        ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i * j)) := by
  filter_upwards [graph (· + ·) Fragment.add, graph (· * ·) Fragment.mul] with
    N a b Y sub code using ⟨a Y sub code, b Y sub code⟩

end Idempotent_Ultrafilters.Universe.MixedDomain
