module

public import Idempotent_Ultrafilters.TowerClub
public import Idempotent_Ultrafilters.StrongConverse
public import Idempotent_Ultrafilters.CutReflection

/-! # A ground club of nonzero limit closure points

A function below the inaccessible height is bounded on each proper initial
segment. Iterate such bounds by dependent choice. The countable sequence
belongs to the closed core, so its limit is still below the height. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName InaccessibleCut.Reflection

variable {M D : Set V} {K F a b : V}

private theorem higher (e : InaccessibleCut M D K) (ha : a ∈ K) (hb : b ∈ K) :
    ∃ z ∈ K, a ∈ z ∧ b ∈ z := by
  have s (x) (hx : x ∈ K) : insert x x ∈ K := by
    obtain ⟨m,o⟩ := (e.ordinals _).mp hx
    exact (e.ordinals _).mpr ⟨insert_mem e.core m m,ZFSet.isOrdinal_succ o⟩
  by_cases l : a ∈ b
  · exact ⟨_,s b hb,ZFSet.mem_insert_of_mem _ l,ZFSet.mem_insert _ _⟩
  · have sub := ((e.ordinal.mem ha).notMem_iff_subset (e.ordinal.mem hb)).mp l
    rcases (e.ordinal.mem hb).eq_or_mem_of_subset (e.ordinal.mem ha) sub with eq | lt
    · subst b
      exact ⟨_,s a ha,ZFSet.mem_insert _ _,ZFSet.mem_insert _ _⟩
    · exact ⟨_,s a ha,ZFSet.mem_insert _ _,ZFSet.mem_insert_of_mem _ lt⟩

theorem nonzeroLimit_def (h : TransitiveZF M) {k : ℕ} {x : Env k → V} (t : Term M x) :
    Definable M (fun v => NonzeroLimit (x v)) := by
  apply (t.eq (Term.param h.empty)).neg.and
  apply ball h t
  apply bex h t.weaken
  exact (first M k).weaken.mem (first M (k+1))

def ClosedUnder (F b : V) := ∀ i ∈ b, applyGraph F i ∈ b

private def Advance (F a x y : V) :=
  x ∈ y ∧ a ∈ y ∧ ∀ i ∈ x, applyGraph F i ∈ y

private theorem climb (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (mf : F ∈ M) (hf : Functional F) (bf : ∀ i ∈ K, applyGraph F i ∈ K) (ha : a ∈ K)
    {x : V} (hx : x ∈ K) : ∃ y ∈ K, Advance F a x y := by
  have f : Endomap M (applyGraph F) := fun u => (Term.param mf).app u h (fun _ _ => hf)
  obtain ⟨g,mg,fg,d⟩ := f.graph h e.height
  obtain ⟨b,hb,u⟩ := e.regular_bound h hx mg fg
  obtain ⟨c,q,r,t⟩ := higher e ha hx
  obtain ⟨y,hy,cy,by'⟩ := higher e q hb
  have o := e.ordinal.mem hy
  refine ⟨y,hy,o.mem_trans t cy,o.mem_trans r cy,fun i hi => ?_⟩
  have m := e.ordinal.mem_trans hi hx
  exact o.mem_trans (u i hi _ (bf _ m) (d i m)) by'

private theorem exceed (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (mf : F ∈ M) (hf : Functional F)
    (bf : ∀ i ∈ K, applyGraph F i ∈ K) (ha : a ∈ K)
    {t : V} (ht : t ∈ K) :
    ∃ b ∈ K, t ∈ b ∧ a ∈ b ∧ NonzeroLimit b ∧ ClosedUnder F b := by
  have d : Definable M (fun v : Env 2 => Advance F a (v 0) (v 1)) := by
    have x := first M 1
    have y := (first M 0).weaken
    apply (x.mem y).and
    apply ((Term.param (h.transitive e.height ha)).mem y).and
    apply ball h x
    exact ((Term.param mf).app (first M 2) h (fun _ _ => hf)).mem y.weaken
  obtain ⟨R,mr,ar⟩ := relation_set h e.height e.height (R := Advance F a) d
  have sr : Serial K R := by
    intro x hx
    obtain ⟨y,hy,r⟩ := climb e h mf hf bf ha hx
    exact ⟨y,hy,(ar _).mpr ⟨x,hx,y,hy,r,rfl⟩⟩
  obtain ⟨s,ms,z,v,w⟩ := hc.dependentChoice h _ e.height _ mr sr t ht
  have q : omegaGraph s ∈ D := by
    apply e.closed _ e.core.infinity _ ms (Diagonal.functional s)
    intro u hu
    obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hu
    exact ⟨_,nat_mem_omega i,_,((e.ordinals _).mp (v i)).1,rfl⟩
  have step (n) : Advance F a (s n) (s (n+1)) := by
    obtain ⟨x,_,y,_,p,g⟩ := (ar _).mp (w n)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp g
    exact p
  have tb : t ∈ limit s := mem_limit.mpr ⟨1,z ▸ (step 0).1⟩
  refine ⟨limit s,limit_in e q v,tb,mem_limit.mpr ⟨1,(step 0).2.1⟩,⟨?_,?_⟩,?_⟩
  · exact fun eq => ZFSet.notMem_empty t (eq ▸ tb)
  · intro x hx
    obtain ⟨n,hn⟩ := mem_limit.mp hx
    exact ⟨s n,mem_limit.mpr ⟨n+1,(step n).1⟩,hn⟩
  · intro i hi
    obtain ⟨n,hn⟩ := mem_limit.mp hi
    exact mem_limit.mpr ⟨n+1,(step n).2.2 _ hn⟩

theorem closure_club (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (mf : F ∈ M) (hf : Functional F) (bf : ∀ i ∈ K, applyGraph F i ∈ K) (ha : a ∈ K) :
    ∃ C ∈ M, Club K C ∧
      ∀ b ∈ C, a ∈ b ∧ NonzeroLimit b ∧ ∀ i ∈ b, applyGraph F i ∈ b := by
  have d : Definable M (fun v : Env 1 => a ∈ v 0 ∧ NonzeroLimit (v 0) ∧ ClosedUnder F (v 0)) := by
    have y := first M 0
    apply ((Term.param (h.transitive e.height ha)).mem y).and
    apply (nonzeroLimit_def h y).and
    apply ball h y
    exact ((Term.param mf).app (first M 1) h (fun _ _ => hf)).mem y.weaken
  obtain ⟨C,mc,c⟩ := d.separate h e.height
  refine ⟨C,mc,⟨fun _ u => ((c _).mp u).1,?_,?_⟩,fun _ u => ((c _).mp u).2⟩
  · intro t ht
    obtain ⟨b,hb,tb,a⟩ := exceed e h hc mf hf bf ha ht
    exact ⟨b,(c _).mpr ⟨hb,a⟩,tb⟩
  · intro b hb l un
    have o := e.ordinal.mem hb
    apply (c _).mpr
    refine ⟨hb,?_,l,?_⟩
    · obtain ⟨t,ht⟩ := (ZFSet.eq_empty_or_nonempty b).resolve_left l.1
      obtain ⟨y,hy,yb,_⟩ := un t ht
      exact o.mem_trans ((c _).mp hy).2.1 yb
    · intro i hi
      obtain ⟨y,hy,yb,iy⟩ := un i hi
      exact o.mem_trans (((c _).mp hy).2.2.2 i iy) yb

end Idempotent_Ultrafilters.Universe.Tower
