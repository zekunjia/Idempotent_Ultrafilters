module

public import Idempotent_Ultrafilters.LevelDiagram
public import Idempotent_Ultrafilters.UniverseReals

/-!
# Natural numbers and reals in a relational diagram

A single table describes the finite ordinals by empty set and
successor. For a real, it is necessary to require that every digit
set to one has a representative, since a short hierarchy may not
contain all the finite ordinals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V nat real nat_zero nat_succ mem_real mem_real_iff)

variable {I : Type} [LinearOrder I]

def Successor (E R : Name I → Name I → Prop) (t u : Name I) :=
  ∀ v, v.Valid → (R v t ↔ E v u ∨ R v u)

def NatTable (E R : Name I → Name I → Prop) (P : ℕ → Name I → Prop) :=
  (∀ t, P 0 t ↔ t.Valid ∧ ∀ u, u.Valid → ¬R u t) ∧
  (∀ n t, P (n+1) t ↔ t.Valid ∧ ∃ u, P n u ∧ Successor E R t u)

def NatName (E R : Name I → Name I → Prop) (n : ℕ) (t : Name I) :=
  ∃ P, NatTable E R P ∧ P n t

def RealName (E R : Name I → Name I → Prop) (X : Set ℕ) (t : Name I) :=
  t.Valid ∧ (∀ u, u.Valid → (R u t ↔ ∃ n ∈ X, NatName E R n u)) ∧
    ∀ n ∈ X, ∃ u, u.Valid ∧ NatName E R n u

namespace Diagram

variable [WellFoundedLT I] {E R : Name I → Name I → Prop} {t u : Name I}
  {n : ℕ} {X : Set ℕ}

theorem empty_iff (hd : Diagram I E R) (ht : t.Valid) :
    (∀ u, u.Valid → ¬R u t) ↔ value t = nat 0 := by
  rw [nat_zero]
  constructor
  · intro he
    apply ZFSet.ext
    intro z
    refine ⟨fun hz => ?_,fun hz => (ZFSet.notMem_empty z hz).elim⟩
    obtain ⟨v,hv,_,rfl⟩ := ((mem_value ht z).mp hz).1
    exact (he _ hv ((hd.mem_iff hv ht).mpr hz)).elim
  · intro he v hv
    rw [hd.mem_iff hv ht,he]
    exact ZFSet.notMem_empty _

theorem successor_iff (hd : Diagram I E R) (ht : t.Valid) (hu : u.Valid) :
    Successor E R t u ↔ value t = insert (value u) (value u) := by
  constructor
  · intro he
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      obtain ⟨v,hv,_,rfl⟩ := ((mem_value ht z).mp hz).1
      have e := (he v hv).mp ((hd.mem_iff hv ht).mpr hz)
      exact e.imp (hd.eq_iff hv hu).mp (hd.mem_iff hv hu).mp
    · rintro (rfl | hz)
      · exact (hd.mem_iff hu ht).mp ((he u hu).mpr (Or.inl (hd.refl u hu)))
      · obtain ⟨v,hv,_,rfl⟩ := ((mem_value hu z).mp hz).1
        exact (hd.mem_iff hv ht).mp ((he v hv).mpr (Or.inr ((hd.mem_iff hv hu).mpr hz)))
  · intro he v hv
    rw [hd.mem_iff hv ht,hd.mem_iff hv hu,hd.eq_iff hv hu,he,ZFSet.mem_insert_iff]

theorem table (hd : Diagram I E R) : NatTable E R (fun n t => t.Valid ∧ value t = nat n) := by
  constructor
  · exact fun _ => and_congr_right fun ht => (hd.empty_iff ht).symm
  · intro n t
    apply and_congr_right
    intro ht
    rw [nat_succ]
    constructor
    · intro he
      have hm : nat n ∈ value t := by rw [he]; exact ZFSet.mem_insert _ _
      obtain ⟨u,hu,_,eu⟩ := ((mem_value ht _).mp hm).1
      exact ⟨u,⟨hu,eu⟩,(hd.successor_iff ht hu).mpr (by rw [eu,he])⟩
    · rintro ⟨u,⟨hu,eu⟩,es⟩
      rw [(hd.successor_iff ht hu).mp es,eu]

theorem table_unique (hd : Diagram I E R) {P : ℕ → Name I → Prop} (hp : NatTable E R P)
    (n : ℕ) (t : Name I) : P n t ↔ t.Valid ∧ value t = nat n := by
  induction n generalizing t with
  | zero => exact (hp.1 t).trans (hd.table.1 t).symm
  | succ n ih =>
    apply (hp.2 n t).trans
    apply Iff.trans _ (hd.table.2 n t).symm
    exact and_congr Iff.rfl (exists_congr fun u => and_congr (ih u) Iff.rfl)

theorem nat_spec (hd : Diagram I E R) : NatName E R n t ↔ t.Valid ∧ value t = nat n :=
  ⟨fun ⟨_,hp,he⟩ => (hd.table_unique hp n t).mp he,fun he => ⟨_,hd.table,he⟩⟩

theorem nat_iff (hd : Diagram I E R) (ht : t.Valid) : NatName E R n t ↔ value t = nat n :=
  hd.nat_spec.trans (and_iff_right ht)

theorem real_iff (hd : Diagram I E R) (ht : t.Valid) : RealName E R X t ↔ value t = real X := by
  constructor
  · rintro ⟨_,he,hx⟩
    apply ZFSet.ext
    intro z
    rw [mem_real_iff]
    constructor
    · intro hz
      obtain ⟨u,hu,_,rfl⟩ := ((mem_value ht _).mp hz).1
      obtain ⟨n,hn,en⟩ := (he u hu).mp ((hd.mem_iff hu ht).mpr hz)
      exact ⟨n,hn,((hd.nat_iff hu).mp en).symm⟩
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨u,hu,en⟩ := hx n hn
      rw [← (hd.nat_iff hu).mp en]
      exact (hd.mem_iff hu ht).mp ((he u hu).mpr ⟨n,hn,en⟩)
  · intro e
    refine ⟨ht,?_,?_⟩
    · intro u hu
      rw [hd.mem_iff hu ht,e,mem_real_iff]
      exact exists_congr fun n => and_congr Iff.rfl (eq_comm.trans (hd.nat_iff hu).symm)
    · intro n hn
      have hm : nat n ∈ value t := by rwa [e,mem_real]
      obtain ⟨u,hu,_,en⟩ := ((mem_value ht _).mp hm).1
      exact ⟨u,hu,(hd.nat_iff hu).mpr en⟩

theorem real_spec (hd : Diagram I E R) : RealName E R X t ↔ t.Valid ∧ value t = real X :=
  ⟨fun he => ⟨he.1,(hd.real_iff he.1).mp he⟩,fun ⟨ht,e⟩ => (hd.real_iff ht).mpr e⟩

end Diagram
end Idempotent_Ultrafilters.Constructible
