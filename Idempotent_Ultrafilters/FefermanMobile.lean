module

public import Idempotent_Ultrafilters.FefermanBlocks

/-!
# Moving one real label into the next available region

A state need only have a name stable below one condition. This weak
invariant is preserved by applying a fixed partial function to the old
state and the newly chosen label. In contrast to the states, labels admit
uniform names whose values lie in the indicated finite subextensions
in every presentation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G : Set (P rows)} {h : TransitiveZF M}
    {A D g x y c : V} {E : Agreement} {R : Labels} {n : ℕ}

theorem mobile (hg : (cohen h).GroundGeneric G) {Z : Set ℕ}
    (hz : Z ∈ reals (model h G)) :
    ∃ a, ∃ fa : FiniteV a, ∃ sa : a ⊆ rows, ∃ u ∈ M,
      (cohen h).value G u = real Z ∧ ∀ J, View h G J →
        ∃ Y ∈ reals (stage h J fa sa), (cohen h).value J u = real Y := by
  have ms := mem_family.mpr hz
  rw [real_domain hg] at ms
  obtain ⟨sz,a,fa,sa,mz⟩ := (mem_seed h).mp ms
  have ma := stage_mem h fa sa
  let T := site h ma
  let S := cohen h
  have ag := stage_generic h hg fa sa
  obtain ⟨t,mt,_,e⟩ := T.ground_table h ag mz
  obtain ⟨u,mu,eu⟩ := read_name h (rows_mem h) ma mt
  obtain ⟨v,mv,ev⟩ := read_name h ma ma mt
  refine ⟨a,fa,sa,u,mu,?_,?_⟩
  · apply ZFSet.ext
    intro i
    rw [eu G hg.1.inhabited,← trace_read]
    constructor
    · rintro ⟨p,hp,_,hi,r⟩
      exact (e _ hi).mpr ⟨_,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,r⟩
    · intro iz
      obtain ⟨p,hp,r⟩ := (e i (sz iz)).mp iz
      obtain ⟨⟨q,hq⟩,rfl⟩ := ZFSet.mem_range.mp hp
      exact ⟨q,hq,(Collapse.decode a q).row,sz iz,r⟩
  · intro J j
    have eq : T.value (trace a J) v = S.value J u := by
      have ja := stage_generic h j.generic fa sa
      apply ZFSet.ext
      intro i
      rw [ev _ ja.1.inhabited,eu J j.generic.1.inhabited,trace_read]
    have sub : S.value J u ⊆ ZFSet.omega := by
      intro i hi
      obtain ⟨_,_,_,m,_⟩ := (eu _ j.generic.1.inhabited _).mp hi
      exact m
    obtain ⟨Y,ey⟩ := subset_omega_iff.mp sub
    exact ⟨Y,(T.mem_ext _ _).mpr ⟨_,mv,eq.trans ey.symm⟩,ey.symm⟩

def State (h : TransitiveZF M) (G : Set (P rows)) (c : V)
    (E : Agreement) (n : ℕ) (x : V) :=
  ∃ u ∈ M, (cohen h).value G u = x ∧ ∃ p ∈ G,
    ∀ J, View h G J → p ∈ J → trace c J = trace c G → E n J → (cohen h).value J u = x

def Constant (h : TransitiveZF M) (G : Set (P rows)) (c x : V) :=
  ∃ u ∈ M, Fixed h G c u ∧ (cohen h).value G u = x

theorem Constant.mono {a : V} (k : Constant h G a x) (e : a ⊆ c) : Constant h G c x := by
  obtain ⟨u,mu,fu,eu⟩ := k
  exact ⟨_,mu,fu.mono e,eu⟩

theorem Constant.state (k : Constant h G c x) (hg : (cohen h).GroundGeneric G) :
    State h G c E n x := by
  obtain ⟨u,mu,fu,eu⟩ := k
  obtain ⟨p,hp⟩ := hg.1.inhabited
  exact ⟨_,mu,eu,p,hp,fun _ j _ e _ => (fu j (View.start hg) e).trans eu⟩

private theorem ordered {Q : Type} [Preorder Q] (S : Site M Q) (h : TransitiveZF M)
    {u v : V} (mu : u ∈ M) (mv : v ∈ M) : S.orderedName u v ∈ M :=
  (S.orderedName_term h (Term.param (n := 0) mu) (Term.param mv)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem State.step (w : State h G c E n x) (hg : (cohen h).GroundGeneric G)
    (mono : ∀ n J, E (n+1) J → E n J)
    (fixed : StableLabels h G c R E) (cg : Constant h G c g) (funG : Functional g)
    {Y : Set ℕ} (hr : Y ∈ R (n+1)) (my : y ∈ model h G)
    (edge : ZFSet.pair (ZFSet.pair x (real Y)) y ∈ g) : State h G c E (n+1) y := by
  let S := cohen h
  obtain ⟨u,mu,eu,p,hp,keep⟩ := w
  obtain ⟨t,mt,et,fix⟩ := fixed _ _ hr
  obtain ⟨L,ml,fl,el⟩ := cg
  obtain ⟨v,mv,ev⟩ := (S.mem_ext G y).mp (upper h hg my)
  have pair := ordered S h (ordered S h mu mt) mv
  have hit : S.value G (S.orderedName (S.orderedName u t) v) ∈ S.value G L := by
    rwa [S.orderedName_value hg.1.inhabited,S.orderedName_value hg.1.inhabited,eu,et,ev,el]
  obtain ⟨q,hq,yes⟩ := (S.atomic_mem_truth hg.1 (S.meets h hg) pair ml).mp hit
  obtain ⟨r,mr,rp,rq⟩ := hg.1.common hp hq
  refine ⟨v,mv,ev,r,mr,fun J j jr eq ok => ?_⟩
  have hj := j.generic
  have hit' := (S.atomic_mem_truth hj.1 (S.meets h hj) pair ml).mpr
    ⟨q,hj.1.upward jr rq,yes⟩
  rw [S.orderedName_value hj.1.inhabited,S.orderedName_value hj.1.inhabited,
    keep J j (hj.1.upward jr rp) eq (mono _ _ ok),fix J j eq ok,
    (fl j (View.start hg) eq).trans el] at hit'
  exact funG hit' edge

/-- Transfer one edge, preserving the old state and its fixed data.
The new label is a single real from the enlarged reservoir. -/
theorem State.next (w : State h G c E n x) (hg : (cohen h).GroundGeneric G)
    (fresh : Fresh h G c R E) (ca : Constant h G c A)
    (cd : Constant h G c D) (cg : Constant h G c g)
    (ma : A ∈ model h G) {Z : Set ℕ} (mz : Z ∈ reals (model h G))
    (ok : usable A D g x (real Z)) : ∃ Y ∈ R (n+1), usable A D g x (real Y) := by
  let S := cohen h
  obtain ⟨u,mu,eu,p,hp,keep⟩ := w
  obtain ⟨X,mX,fX,eX⟩ := ca
  obtain ⟨L,mL,fL,eL⟩ := cd
  obtain ⟨T,mT,fT,eT⟩ := cg
  obtain ⟨y,ay,dy,gy⟩ := ok
  obtain ⟨v,mv,ev⟩ := (S.mem_ext G y).mp ((S.generic_extension h hg).transitive (upper h hg ma) ay)
  obtain ⟨a,fa,sa,z,mz',ez,shift⟩ := mobile hg mz
  have edge : S.value G (S.orderedName (S.orderedName u z) v) ∈ S.value G T := by
    rwa [S.orderedName_value hg.1.inhabited,S.orderedName_value hg.1.inhabited,eu,ez,ev,eT]
  have pair := ordered S h (ordered S h mu mz') mv
  obtain ⟨q,hq,yes⟩ := (S.atomic_mem_truth hg.1 (S.meets h hg) pair mT).mp edge
  obtain ⟨r,hr,ret⟩ := retain (View.start hg) mX mL mu mv
    (by rwa [ev,eX]) (by rwa [eu,ev,eL])
  obtain ⟨s,ms,sp,sq⟩ := hg.1.common hp hq
  obtain ⟨t,mt,ts,tr⟩ := hg.1.common ms hr
  obtain ⟨J,j,jt,eq,match',sub⟩ := fresh n a fa sa t mt
  obtain ⟨Y,my,ey⟩ := shift J j
  have hj := j.generic
  have fix := keep J j (hj.1.upward jt (ts.trans sp)) eq match'
  have hit := (S.atomic_mem_truth hj.1 (S.meets h hj) pair mT).mpr
    ⟨q,hj.1.upward jt (ts.trans sq),yes⟩
  rw [S.orderedName_value hj.1.inhabited,S.orderedName_value hj.1.inhabited,
    fix,ey,(fT j (View.start hg) eq).trans eT] at hit
  obtain ⟨ax,dx⟩ := ret J j (hj.1.upward jt tr)
  rw [(fX j (View.start hg) eq).trans eX] at ax
  rw [fix,(fL j (View.start hg) eq).trans eL] at dx
  exact ⟨Y,sub my,_,ax,dx,hit⟩

end Idempotent_Ultrafilters.Universe.Feferman
