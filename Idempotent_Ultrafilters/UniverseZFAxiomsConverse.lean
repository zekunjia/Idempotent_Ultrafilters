module

public import Idempotent_Ultrafilters.UniverseZFAxioms
public import Idempotent_Ultrafilters.FragmentNumbers

/-!
# Recovering transitive ZF closure from the first-order axioms

An arbitrary inductive set need not itself be ω. Separation cuts out the
elements whose predecessors stay in that set and are zero or successors.
The resulting natural-number domain is absolute by foundation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

namespace ZFSyntax

private structure Domain (M : Set V) : Prop where
  tr : ∀ {x y : V}, x ∈ M → y ∈ x → y ∈ M
  ax : zf.Holds M

namespace Domain

private theorem sentence (d : Domain M) {p : Formula 0} (a : Axiom p) :
    p.sat M Fin.elim0 := d.ax 0 p a _ (fun i => Fin.elim0 i)

/-- Upgrade an internal membership equivalence by checking the two
sets have no elements outside the domain. -/
private theorem ext (d : Domain M) {x y : V} (hx : x ∈ M)
    (hy : ∀ z ∈ y, z ∈ M) (e : ∀ z ∈ M, z ∈ x ↔ z ∈ y) : x = y :=
  ZFSet.ext fun z => ⟨fun h => (e z (d.tr hx h)).mp h,fun h => (e z (hy z h)).mpr h⟩

private theorem empty_eq (d : Domain M) {x : V} (hx : x ∈ M) (e : ∀ z ∈ M, z ∉ x) :
    x = ∅ :=
  ZFSet.ext fun z => ⟨fun h => (e z (d.tr hx h) h).elim,fun h => (ZFSet.notMem_empty _ h).elim⟩

private theorem succ_eq (d : Domain M) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (e : ∀ z ∈ M, z ∈ y ↔ z = x ∨ z ∈ x) : y = insert x x := by
  apply d.ext hy _ (fun z hz => (e z hz).trans ZFSet.mem_insert_iff.symm)
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl | h
  · exact hx
  exact d.tr hx h

private theorem pair_mem (d : Domain M) (x : V) (hx : x ∈ M) (y : V) (hy : y ∈ M) :
    ({x,y} : V) ∈ M := by
  obtain ⟨t,ht,e⟩ := (sat_pairing _).mp (d.sentence .pair) x hx y hy
  have eq : t = ({x,y} : V) := by
    apply d.ext ht _ (fun z hz => (e z hz).trans ZFSet.mem_pair.symm)
    intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact hx
    · exact hy
  rwa [← eq]

private theorem union_mem (d : Domain M) (x : V) (hx : x ∈ M) : ZFSet.sUnion x ∈ M := by
  obtain ⟨t,ht,e⟩ := (sat_union _).mp (d.sentence .unions) x hx
  have eq : t = ZFSet.sUnion x := by
    apply d.ext ht
    · intro z hz
      obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.mp hz
      exact d.tr (d.tr hx hy) hz
    intro z hz
    rw [e z hz,ZFSet.mem_sUnion]
    exact ⟨fun ⟨y,_,hy,f⟩ => ⟨y,hy,f⟩,fun ⟨y,hy,f⟩ => ⟨y,d.tr hx hy,hy,f⟩⟩
  rwa [← eq]

private theorem powers (d : Domain M) (x : V) (hx : x ∈ M) :
    ∃ t ∈ M, ∀ y, y ∈ t ↔ y ∈ M ∧ y ⊆ x := by
  obtain ⟨t,ht,e⟩ := (sat_power _).mp (d.sentence .powers) x hx
  refine ⟨t,ht,fun y => ?_⟩
  exact ⟨fun hy => ⟨d.tr ht hy,fun z hz =>
    (e y (d.tr ht hy)).mp hy z (d.tr (d.tr ht hy) hz) hz⟩,
    fun ⟨hy,s⟩ => (e y hy).mpr fun _ _ f => s f⟩

private theorem separates (d : Domain M) : Separate M := by
  intro n p a ha x hx
  obtain ⟨t,ht,e⟩ := (sat_separation p a).mp
    (d.ax n _ (Axiom.separate p) a ha) x hx
  refine ⟨t,ht,fun y => ?_⟩
  exact ⟨fun hy => (e y (d.tr ht hy)).mp hy,
    fun hy => (e y (d.tr hx hy.1)).mpr hy⟩

private theorem replaces (d : Domain M) : Replaces M := by
  intro n p a ha x hx f
  obtain ⟨t,ht,e⟩ := (sat_replacement p a).mp
    (d.ax n _ (Axiom.replace p) a ha) x hx (fun y _ hy => f y hy)
  refine ⟨t,ht,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨z,_,hz,g⟩ := (e y (d.tr ht hy)).mp hy
    exact ⟨d.tr ht hy,z,hz,g⟩
  · rintro ⟨hy,z,hz,g⟩
    exact (e y hy).mpr ⟨z,d.tr hx hz,hz,g⟩

private def part : Formula 2 :=
  all (implies (either (.eq 0 1) (.mem 0 1))
    (.and (.mem 0 2) (either (all (.neg (.mem 0 1)))
      (.ex (all (bicond (.mem 0 2) (either (.eq 0 1) (.mem 0 1))))))))

private theorem sat_part (d : Domain M) (t : V) {x : V} (hx : x ∈ M) :
    part.sat M (Fin.cons x (fun _ => t)) ↔
    ∀ y, y = x ∨ y ∈ x → y ∈ t ∧ (y = ∅ ∨ ∃ z : V, y = insert z z) := by
  simp only [part,sat_all,sat_implies,sat_either,sat_bicond,Formula.sat]
  change (∀ y ∈ M, y = x ∨ y ∈ x → y ∈ t ∧
    ((∀ z ∈ M, z ∉ y) ∨ ∃ z ∈ M, ∀ u ∈ M, u ∈ y ↔ u = z ∨ u ∈ z)) ↔ _
  constructor
  · intro f y hy
    have my := hy.elim (fun e => e.symm ▸ hx) (d.tr hx)
    obtain ⟨ht,h⟩ := f y my hy
    exact ⟨ht,h.imp (d.empty_eq my) (fun ⟨z,mz,e⟩ => ⟨z,d.succ_eq mz my e⟩)⟩
  · intro f y my hy
    obtain ⟨ht,h⟩ := f y hy
    refine ⟨ht,?_⟩
    rcases h with rfl | ⟨z,rfl⟩
    · exact Or.inl fun _ _ => ZFSet.notMem_empty _
    exact Or.inr ⟨z,d.tr my (ZFSet.mem_insert _ _),fun _ _ => ZFSet.mem_insert_iff⟩

private theorem omega_mem (d : Domain M) : ZFSet.omega ∈ M := by
  obtain ⟨t,mt,⟨x,mx,hx,e⟩,f⟩ := (sat_infinity _).mp (d.sentence .infinite)
  have hz : (∅ : V) ∈ t := d.empty_eq mx e ▸ hx
  have hs (a) (ha : a ∈ t) : insert a a ∈ t := by
    obtain ⟨y,my,hy,s⟩ := f a (d.tr mt ha) ha
    exact d.succ_eq (d.tr mt ha) my s ▸ hy
  obtain ⟨W,mw,g⟩ := d.separates 1 part (fun _ => t) (fun _ => mt) t mt
  have good (a) : a ∈ W ↔ ∀ y, y = a ∨ y ∈ a →
      y ∈ t ∧ (y = ∅ ∨ ∃ z : V, y = insert z z) := by
    rw [g]
    exact ⟨fun h => (d.sat_part t (d.tr mt h.1)).mp h.2,fun h =>
      ⟨(h a (.inl rfl)).1,(d.sat_part t (d.tr mt (h a (.inl rfl)).1)).mpr h⟩⟩
  have step : Fragment.NaturalDomain W := by
    refine ⟨(good _).mpr ?_,?_,?_⟩
    · rintro a (rfl | h)
      · exact ⟨hz,.inl rfl⟩
      · exact (ZFSet.notMem_empty _ h).elim
    · intro a ha
      apply (good _).mpr
      rintro y (rfl | h)
      · exact ⟨hs a ((g a).mp ha).1,.inr ⟨a,rfl⟩⟩
      exact (good a).mp ha _ (ZFSet.mem_insert_iff.mp h)
    · intro a ha
      rcases ((good a).mp ha a (.inl rfl)).2 with e | ⟨b,e⟩
      · exact .inl e
      refine .inr ⟨b,(good b).mpr ?_,e⟩
      intro y hy
      exact (good a).mp ha y (.inr (e.symm ▸ ZFSet.mem_insert_iff.mpr hy))
  rwa [← (Fragment.natural_iff W).mp step]

end Domain
end ZFSyntax

theorem transitiveZF_of_zf (tr : ∀ {x y : V}, x ∈ M → y ∈ x → y ∈ M)
    (h : zf.Holds M) : TransitiveZF M := by
  have d : ZFSyntax.Domain M := ⟨tr,h⟩
  exact ⟨tr,d.omega_mem,d.pair_mem,d.union_mem,d.powers,d.separates,d.replaces⟩

theorem zf_iff (tr : ∀ {x y : V}, x ∈ M → y ∈ x → y ∈ M) :
    zf.Holds M ↔ TransitiveZF M :=
  ⟨transitiveZF_of_zf tr,zf_holds⟩

end Idempotent_Ultrafilters.Universe
