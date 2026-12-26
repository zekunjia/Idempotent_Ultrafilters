module

public import Idempotent_Ultrafilters.TransferExtraPoles
public import Idempotent_Ultrafilters.CompareFamilies
public import Idempotent_Ultrafilters.ComparePseudo
public import Idempotent_Ultrafilters.ArrayTotal
public import Idempotent_Ultrafilters.WordObstruction

/-! # One common comparison bit at every pseudo-intersection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL Set Words

namespace Arrays

variable {R : Words.Family} {M B W : Set V} {A : Set ℕ} {w : Mixed.Family}

theorem uniform_bit (h : TransitiveZF M) (int : Internal M R) (co : Coherent R)
    (tot : Total M R) (ma : A ∈ reals M)
    (ex : ∃ X ∈ reals M, Pseudo w X)
    (inc : ∀ X ∈ reals M, ∀ Y ∈ reals M, Pseudo w X → Pseudo w Y →
      Pole M R false A X → Pole M R true A Y → False) :
    ∃! b : Bool, ∀ X ∈ reals M, Pseudo w X → SoundOn R (mask A) b X := by
  have present {X Y b} (mx : X ∈ reals M) (px : Pseudo w X)
      (o : Occurs R (mask A) b Y) (inf : (X ∩ Y).Infinite) :
      ∃ S ∈ reals M, Pseudo w S ∧ Pole M R b A S := by
    have my : Y ∈ reals M := by
      obtain ⟨I,s,t,rfl,_⟩ := o
      exact int.support h I s t
    refine ⟨_,inter_mem_reals h mx my,⟨inf,fun Z hz =>
      (px.2 _ hz).subset (sdiff_subset_sdiff_left inter_subset_left)⟩,?_⟩
    cases b
    · intro Z _ oz hi
      exact (hi.mono (Set.inter_subset_inter inter_subset_right Subset.rfl)) (co _ _ _ o oz)
    · exact ⟨Y,my,o,inter_subset_right⟩
  obtain ⟨X,mx,px⟩ := ex
  let p : Reservoir M := ⟨X,mx,px.1⟩
  obtain ⟨q,⟨I,s,t,eq,⟨i,ti⟩,_⟩,qp⟩ := tot.rich h (int.support h) A ma A ma A ma p
  have o : Occurs R (mask A) (s.bit i) q.val := ⟨I,s,t,eq,i,rfl,Or.inl ti.symm⟩
  have inf : (X ∩ q.val).Infinite :=
    (q.inf.sdiff (Reservoir.finite qp)).mono fun n (u : n ∈ q.val \ (q.val \ X)) =>
      ⟨of_not_not (fun nx => u.2 ⟨u.1,nx⟩),u.1⟩
  refine ⟨_,?_,fun _ h => h _ mx px _ _ o inf⟩
  intro Y my py b Z oz iz
  obtain ⟨T,mt,pt,a⟩ := present mx px o inf
  obtain ⟨S,ms,ps,c⟩ := present my py oz iz
  cases f : s.bit i <;> cases b <;> rw [f] at a
  · exact (inc T mt S ms pt ps a c).elim
  · exact (inc S ms T mt ps pt c a).elim

end Arrays

namespace Collapse

open Arrays

variable {M D : Set V} {K : V} {G : Set (P K)}

/-- The comparison works for coherent records directly, without an
endpoint ideal, and even for intermediates not presented by a bounded
parameter. Only the positive occurrence predicate needs to be defined. -/
theorem array_comparison (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := overReals W
    ∀ R : Words.Family, Internal N R → Coherent R → Arrays.Total N R →
      ∃ z ∈ reals W, ∀ B, Intermediate e h G B → z ∈ reals B →
        ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
          ∃! b : Bool, ∀ X ∈ reals W, Pseudo w X → SoundOn R (mask A) b X := by
  intro W N R int co tot
  have hw : TransitiveZF W := (site h e.height).generic_extension h hg
  have n := least_reals hw
  have d := int.recorded n.zf
  obtain ⟨F,mf,f⟩ := d.poles n.zf false
  obtain ⟨T,mt,t⟩ := d.poles n.zf true
  obtain ⟨x,mx,s⟩ := sections hw mf
  obtain ⟨y,my,r⟩ := sections hw mt
  refine ⟨_,SeedCode.zip_mem hw mx my,fun B m bz A ba w wb wf => ?_⟩
  obtain ⟨bx,by'⟩ := SeedCode.unzip_mem m.zf bz
  have sub := m.sub hg
  have ord (δ) (md : δ ∈ W) (od : δ.IsOrdinal) : δ ∈ B :=
    m.base (((site h e.height).ordinals h hg.1 δ od).mp md)
  obtain ⟨x',mx',φ,fn⟩ := s B m.zf sub ord bx _ ba
  obtain ⟨y',my',ψ,tn⟩ := r B m.zf sub ord by' _ ba
  obtain ⟨a,ha,below⟩ := m.below
  have ne := pseudo_below e h hc hg ha m.zf below w wb wf
  have same : reals N = reals W := n.same
  have na : A ∈ reals N := same.symm ▸ (show A ∈ reals W from sub ba)
  have back (X) (u : X ∈ reals N) : X ∈ reals W := n.sub u
  rw [← same] at ne ⊢
  refine uniform_bit n.zf int co tot na ne ?_
  intro X nx Y ny px py fx ty
  obtain ⟨P,wp,Q,wq,ep,eq,inf⟩ := m.compare_formula hm hc hg w wb wf _ mx' _ my'
    φ ψ X (back X nx) Y (back Y ny) px py
    ((fn _ (back X nx)).mp ((f _ na _ nx).mpr fx))
    ((tn _ (back Y ny)).mp ((t _ na _ ny).mpr ty))
  have np : P ∈ reals N := same.symm ▸ wp
  have nq : Q ∈ reals N := same.symm ▸ wq
  have fp := (f _ na _ np).mp ((fn _ wp).mpr ep)
  obtain ⟨Z,nz,oz,qz⟩ := (t _ na _ nq).mp ((tn _ wq).mpr eq)
  exact fp Z nz oz (inf.mono (Set.inter_subset_inter Subset.rfl qz))

end Collapse
end Idempotent_Ultrafilters.Universe
