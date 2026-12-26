module

public import Idempotent_Ultrafilters.UniformChoose
public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.LeastRealModel

/-! # Uniform internal reading of a pair of tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board
variable {A B p U X H : V}


theorem select_pair (h : TransitiveZF M) (n : RealModel M N) (ha : A ∈ N) (sa : SmallSet N A)
    (hb : B ∈ N) (sb : SmallSet N B) (sub : ∀ d ∈ B, d ⊆ A)
    (hp : p ∈ A) (hu : U ∈ N) {Z : V} (hz : Z ∈ N)
    (hc : Closed N A B p U) :
    ∃ k ∈ N, Functional k ∧ ∀ X ∈ reals N, Admits M A B p U (real X) →
      ∃ Y ∈ reals N, ZFSet.pair (real X) (real Y) ∈ k ∧
        ∃ H ∈ M, Covers A B p H ∧ Reads U H (real X) ∧ Reads Z H (real Y) := by
  have hn := n.zf
  have sa' := sa
  obtain ⟨f,hf,ff,ea⟩ := sa
  obtain ⟨g,hg,fg,eb⟩ := sb
  let L : Schedule N :=
    ⟨A,B,p,U,ha,hb,hp,hu,f,g,hf,hg,ff,fg,
      fun r hr => (ea r hr).imp fun _ e => ff.apply_eq e,
      fun d hd => (eb d hd).imp fun _ e => fg.apply_eq e⟩
  obtain ⟨j,hj,fj,ej⟩ := L.graph hn
  obtain ⟨k,hk,fk,ek⟩ := output hn ha hz hj fj
  refine ⟨k,hk,fk,?_⟩
  intro X hx hx'
  obtain ⟨F,hF,hcF,read⟩ := hx'
  have ht : Admits N A B p U (real X) :=
    ⟨F,subset_down h hn n.sub n.same ha sa' hF hcF.1,hcF,read⟩
  obtain ⟨H,hH,he,hm⟩ := ej X hx
  obtain ⟨cov,r⟩ := L.succeeds hn hc hx (real_subset_omega X) ht sub hH he
  obtain ⟨Y,hy,ry,yk⟩ := ek X hx H hH cov.1 hm
  exact ⟨Y,hy,yk,H,n.sub hH,cov,r,ry⟩

end Board

end Idempotent_Ultrafilters.Universe
