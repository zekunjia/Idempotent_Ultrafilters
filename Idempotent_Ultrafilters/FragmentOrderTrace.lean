module

public import Idempotent_Ultrafilters.FragmentOrderAgree

/-! # Certificates for the ordinal-tree order

Only the restriction of each stage relation to the container is relevant.
Requiring every recorded successor to match every recorded predecessor
makes decoding independent of both off-domain values and any aliases.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SeedOrder

open ForcingName

variable {M : Set V} {T A x y : V}

def Matches (T r : V) (R : Rel) :=
  ∀ x ∈ T, ∀ y ∈ T, Encoded r x y ↔ R x y

def Trace (M : Set V) (T A : V) :=
  (∀ n ∈ ZFSet.omega, ∃ r ∈ M, Encoded A n r) ∧
  (∀ r ∈ M, Encoded A (nat 0) r → Matches T r (Initial T)) ∧
  ∀ n ∈ ZFSet.omega, ∀ r ∈ M, Encoded A n r → ∀ s ∈ M,
    Encoded A (insert n n) s → Matches T s (Next T (Encoded r))

def Reads (M : Set V) (T A x y : V) :=
  x ∈ T ∧ y ∈ T ∧ ∃ n ∈ ZFSet.omega, ∃ r ∈ M, Encoded A n r ∧ Encoded r x y

theorem Trace.stage_eq (a : Trace M T A) (n : ℕ) {r : V} (mr : r ∈ M)
    (e : Encoded A (nat n) r) : Matches T r (stage T n) := by
  induction n generalizing r with
  | zero => exact a.2.1 r mr e
  | succ n ih =>
    obtain ⟨u,mu,eu⟩ := a.1 _ (nat_mem_omega n)
    have prev := ih mu eu
    have agree : Agree T T (Encoded u) (stage T n) :=
      fun _ _ a b _ _ => prev _ a _ b
    intro x hx y hy
    exact (a.2.2 _ (nat_mem_omega n) u mu eu r mr e x hx y hy).trans
      (agree.next_same hx hy hx hy)

theorem Trace.reads (a : Trace M T A) : Reads M T A x y ↔ Whole T x y := by
  constructor
  · rintro ⟨hx,hy,z,hz,r,mr,e,p⟩
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    exact ⟨n,(a.stage_eq n mr e x hx y hy).mp p⟩
  · rintro ⟨n,p⟩
    obtain ⟨hx,hy⟩ := (ordered T n).inside p
    obtain ⟨r,mr,e⟩ := a.1 _ (nat_mem_omega n)
    exact ⟨hx,hy,_,nat_mem_omega n,r,mr,e,(a.stage_eq n mr e x hx y hy).mpr p⟩

theorem trace_exists (h : TransitiveZF M) (mt : T ∈ M) : ∃ A ∈ M, Trace M T A := by
  obtain ⟨B,mb,bound⟩ := Fusion.bound h mt mt
  let s (n : ℕ) := code T B (stage T n)
  have eq (n) : Encoded (s n) = stage T n := decode bound (ordered T n)
  have step (n) : s (n+1) = advance T B (s n) := by
    rw [advance,eq]
    rfl
  have ms := orbit_mem h (advance_map h mt mb) (code_initial h mt mb) (s := s) rfl step
  have entry (n : ℕ) (r : V) : Encoded (omegaGraph s) (nat n) r ↔ s n = r :=
    pair_mem_omegaGraph
  refine ⟨_,ms,?_,?_,?_⟩
  · intro z hz
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    have m := (entry n _).mpr rfl
    exact ⟨_,(descend_pair h ms m).2,m⟩
  · intro r _ e
    obtain rfl := (entry 0 r).mp e
    unfold Matches
    rw [eq]
    exact fun _ _ _ _ => Iff.rfl
  · intro z hz r _ e u _ d
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    obtain rfl := (entry n r).mp e
    obtain rfl := (entry (n+1) u).mp d
    unfold Matches
    rw [eq,eq]
    exact fun _ _ _ _ => Iff.rfl

end Idempotent_Ultrafilters.Universe.SeedOrder
