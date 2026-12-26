module

public import Idempotent_Ultrafilters.RelProfileClosed
public import Idempotent_Ultrafilters.RelAnalyticObstruction
public import Idempotent_Ultrafilters.PinnedProfile

/-! # An internal obstruction to simultaneous hits in closed signed cores -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open Analytic Binary
open scoped symmDiff

variable {K : Bool → V} {J : Mixed.Family} {D A X Y : Set ℕ}

/-- The soundness assertion concerns internal realizers only. -/
def Sound (M : Set V) (K : Bool → V) (J : Mixed.Family) :=
  ∀ b, ∀ B ∈ reals M, ∀ R ∈ reals M, RelWitness K b B R → Supports J M b B R

/-- A simultaneous hit: the shared support need only settle each row eventually. -/
def Hit (M : Set V) (K : Bool → V) (A X : Set ℕ) :=
  ∃ b c, ∃ B ∈ reals M, ∃ C ∈ reals M, ∃ R ∈ reals M, ∃ S ∈ reals M,
    RelWitness K b B R ∧ RelWitness K c C S ∧ B ∆ C = A ∧
    ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧
      ∀ i : ℕ, ∃ n : ℕ, ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ R ∧ Bases.cell i m ∈ S

private theorem signed {b c : Bool} {B C R S : Set ℕ} {k : ℕ → ℕ}
    (h : TransitiveZF M) (hj : EndpointIdeal M J) (hs : Sound M K J)
    (mb : B ∈ reals M) (mc : C ∈ reals M) (mr : R ∈ reals M) (ms : S ∈ reals M)
    (eb : RelWitness K b B R) (ec : RelWitness K c C S)
    (hy : Y ∈ reals M) (yi : Y.Infinite) (cv : Covers R S Y k) :
    SignedCylinder J (B ∆ C) Y (b ^^ c) :=
  (hs b B mb R mr eb Y hy yi (fun i => ⟨k i,fun m hm e => (cv i m hm e).1⟩)).xor
    (hs c C mc S ms ec Y hy yi (fun i => ⟨k i,fun m hm e => (cv i m hm e).2⟩))
    h hj mb mc hy

theorem join_sound (h : TransitiveZF M) (hj : EndpointIdeal M J) (hs : Sound M K J)
    (hy : Y ∈ reals M) (yi : Y.Infinite) (e : Projects M (Join K) A Y) :
    (high ⁻¹' Y) \ A ∈ J := by
  obtain ⟨z,mz,a,b,rfl,cv⟩ := e
  have t := track_mem h mz
  exact signed h hj hs (t 0) (t 1) (t 2) (t 3) a b hy yi cv

private theorem project {B C R S : Set ℕ} {k : ℕ → ℕ}
    (h : TransitiveZF M) (mb : B ∈ reals M) (mc : C ∈ reals M)
    (mr : R ∈ reals M) (ms : S ∈ reals M) (mk : MapCode M k)
    (eb : RelWitness K false B R) (ec : RelWitness K true C S)
    (cv : Covers R S Y k) : Projects M (Join K) (B ∆ C) Y := by
  obtain ⟨z,hz,a,b,r,s,e⟩ := pack h mb mc mr ms mk
  exact ⟨z,hz,by simpa only [Join,a,b,r,s,e,and_true,true_and] using And.intro eb (And.intro ec cv)⟩

theorem Hit.decision (hit : Hit M K A X) (h : TransitiveZF M)
    (hj : EndpointIdeal M J) (hs : Sound M K J) :
    ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧
      (Projects M (Join K) A Y ∨ (high ⁻¹' Y) ∩ A ∈ J) := by
  obtain ⟨b,c,B,mb,C,mc,R,mr,S,ms,eb,ec,rfl,Y,my,yx,yi,e⟩ := hit
  obtain ⟨k,mk,cv⟩ := cutoff_exists h mr ms my e
  refine ⟨Y,my,yx,yi,?_⟩
  cases b <;> cases c
  · exact .inr (signed h hj hs mb mc mr ms eb ec my yi cv)
  · exact .inl (project h mb mc mr ms mk eb ec cv)
  · rw [symmDiff_comm B C]
    exact .inl (project h mc mb ms mr mk ec eb fun i m hm hle => (cv i m hm hle).symm)
  · exact .inr (signed h hj hs mb mc mr ms eb ec my yi cv)

theorem no_dense_hits (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hj : EndpointIdeal M J) (hd : D ∈ reals M) (hi : D.Infinite)
    (wk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b) (hs : Sound M K J)
    (hit : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite → Hit M K A X) : False := by
  apply no_analytic_witness h hm hc hj hd hi (join_internal h wk) (join_closed h cl)
    (fun _ _ _ hy yi => join_sound h hj hs hy yi)
  intro A ma X mx sub xi
  exact (hit A ma X mx sub xi).decision h hj hs

end Profile

end Idempotent_Ultrafilters.Universe.Rel
