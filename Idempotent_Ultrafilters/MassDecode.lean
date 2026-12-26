module

public import Idempotent_Ultrafilters.MassCylinder
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.UniverseHeredSmallClosure
public import Idempotent_Ultrafilters.SampleCardCCC

/-!
# Hereditarily countable codes for cylinders

A code records the support and the set of all accepting restrictions
to that support. The ambient set of coordinates need not be countable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {J A : V}

def decode (M : Set V) (J c : V) :=
  ZFSet.sep (fun x => x ∩ leftPart c ∈ rightPart c) (internalPower M J)

theorem decode_term (h : TransitiveZF M) {k : ℕ} {j c : Env k → V}
    (hj : Term M j) (hc : Term M c) : Term M fun v => decode M (j v) (c v) :=
  (hj.internalPower h).comprehend h (fun v x => x ∩ leftPart (c v) ∈ rightPart (c v))
    (((first M k).intersection (hc.leftPart h).weaken h).mem (hc.rightPart h).weaken)

theorem cylinder_code (h : TransitiveZF M) (hc : InternalChoice M) (mj : J ∈ M)
    (her : ∀ j ∈ J, HeredSmall M j) (ha : A ∈ cylinder M J) :
    ∃ c, HeredSmall M c ∧ decode M J c = A := by
  obtain ⟨ma,sa,F,sf,ff,df⟩ := mem_cylinder.mp ha
  have mf := finiteV_mem h ff fun _ e => h.transitive mj (sf e)
  have small := ff.small h mf
  have hf := HeredSmall.mk h hc mf small fun j ej => her j (sf ej)
  obtain ⟨T,mt,et⟩ := ((first M 0).intersection (Term.param mf) h).image h ma
  have sub (p) (hp : p ∈ T) : p ⊆ F := by
    obtain ⟨x,_,rfl⟩ := (et p).mp hp
    exact fun _ e => (ZFSet.mem_inter.mp e).2
  have st := SmallSet.finite_sets h mf small (B := T)
    fun p hp => ⟨ff.subset (sub p hp),sub p hp⟩
  have ht := HeredSmall.mk h hc mt st fun p hp =>
    HeredSmall.mk h hc (h.transitive mt hp) (small.subset (sub p hp))
      fun _ e => hf.down (sub p hp e)
  refine ⟨ZFSet.pair F T,HeredSmall.pair h hc hf ht,?_⟩
  ext x
  rw [decode,ZFSet.mem_sep,leftPart_pair,rightPart_pair,et]
  constructor
  · rintro ⟨hx,y,hy,eq⟩
    exact (df y (sa hy) x hx eq).mp hy
  · exact fun hx => ⟨sa hx,x,hx,rfl⟩

end Idempotent_Ultrafilters.Universe.Mass
