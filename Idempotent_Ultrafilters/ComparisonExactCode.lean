module

public import Idempotent_Ultrafilters.InternalIdealCheck
public import Idempotent_Ultrafilters.TransferExtraParameters

/-! # A real code for a recorded solution

The data tracks store all six fields of a record.  The redundant section
track lets an occurrence be checked without referring to an array family.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Words
open SeedCode (zip zip_inj zip_term)
open Bases (pack row row_pack)

variable {M : Set V} {R : Words.Family} {k : ℕ}

noncomputable def serial (z : V) : Set ℕ :=
  zip (zip (range (labels z)) {i | flag z i})
    (zip (zip (pack (listed z)) (pack (returns z)))
      (zip (source z) (zip (pack (fun i => {labels z i}))
        (pack (fun i => pack fun j => {triangle z i j})))))

def serials (R : Words.Family) : Mixed.Family :=
  {X | ∃ I : Instance, ∃ S : Solution I, R I S ∧ serial (record S) = X}

private theorem pack_eq {f g : ℕ → Set ℕ} (e : pack f = pack g) : f = g :=
  funext fun i => by rw [← row_pack f i, e, row_pack]

theorem serial_injective {I J : Instance} (s : Solution I) (t : Solution J)
    (e : serial (record s) = serial (record t)) : record s = record t := by
  obtain ⟨u,v⟩ := zip_inj e
  obtain ⟨_,bits⟩ := zip_inj u
  obtain ⟨tests,rest⟩ := zip_inj v
  have lines := pack_eq (zip_inj tests).1
  obtain ⟨src,arr⟩ := zip_inj rest
  obtain ⟨ys,ws⟩ := zip_inj arr
  have labels_eq : labels (record s) = labels (record t) := by
    funext i
    exact singleton_injective (congrFun (pack_eq ys) i)
  have tri : triangle (record s) = triangle (record t) := by
    funext i j
    exact singleton_injective (congrFun (pack_eq (congrFun (pack_eq ws) i)) j)
  have rs {I : Instance} (s : Solution I) : reprint (record s) = record s := by
    unfold reprint
    simp only [labels_record,listed_record,flag_eq,source_record,triangle_record]
    rfl
  exact (rs s).symm.trans ((show reprint (record s) = reprint (record t) from by
    unfold reprint
    rw [labels_eq,src,tri,lines,bits]).trans (rs t))

private theorem pack_real (h : TransitiveZF M) {f : Env k → ℕ → Set ℕ}
    (d : RealTerm M (fun v : Env (k+1) => f (drop v) (num (v 0)))) :
    RealTerm M fun v => pack (f v) := by
  apply realAbstraction h
  apply exNat h
  apply exNat h
  let u : Fin (k+1) → Fin (k+3) := Fin.cons 1 (fun i => i.succ.succ.succ)
  have a := ((first M k).num h).lift.lift
  have i := ((first M (k+1)).num h).lift
  have j := (first M (k+2)).num h
  exact (eqNat a (numbered h i j)).and (FilterTest.digit j (d.reindex u))

theorem serial_term (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    RealTerm M fun v => serial (x v) := by
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  have empty (l : ℕ) : RealTerm M (fun _ : Env l => ∅) := Term.param (empty_real h)
  unfold serial
  apply zip_term h
  · exact zip_term h (support_term h hx)
      (realAbstraction h (fun v n => flag (x v) n) (flag_test h hx.weaken i))
  apply zip_term h
  · apply zip_term h
    · apply pack_real h
      exact listed_term h hx.weaken i
    · apply pack_real h
      exact returns_term h hx.weaken i
  apply zip_term h (source_term h hx)
  apply zip_term h
  · apply pack_real h
    simpa only [insert_empty_eq] using Galvin.insert_term h (labels_term h hx.weaken i) (empty _)
  · apply pack_real h
    apply pack_real h
    simpa only [insert_empty_eq] using Galvin.insert_term h (triangle_term h hx.weaken.weaken i.lift j) (empty _)

theorem Internal.serials_mem (d : Internal M R) (h : TransitiveZF M) :
    family (serials R) ∈ M := by
  obtain ⟨x,mx,e⟩ := d
  obtain ⟨y,my,f⟩ := (serial_term h (first M 0)).image h mx
  suffices y = family (serials R) by rwa [← this]
  ext z
  rw [mem_family_iff,f]
  constructor
  · rintro ⟨a,ma,rfl⟩
    obtain ⟨I,S,r,rfl⟩ := (e a).mp ma
    exact ⟨_,⟨I,S,r,rfl⟩,rfl⟩
  · rintro ⟨_,⟨I,S,r,rfl⟩,rfl⟩
    exact ⟨_,(e _).mpr ⟨I,S,r,rfl⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Arrays
