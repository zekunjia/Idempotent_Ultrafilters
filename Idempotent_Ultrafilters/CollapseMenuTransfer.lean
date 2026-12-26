module

public import Idempotent_Ultrafilters.CollapseSearch
public import Idempotent_Ultrafilters.SampleMenuDoubled
public import Idempotent_Ultrafilters.SampleMenuMark
public import Idempotent_Ultrafilters.SampleMenuSearchCode
public import Idempotent_Ultrafilters.SampleMenuSearchLocal

/-! # Transferring paired menu solutions to the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Track Sample Sample.MenuTable

theorem menu_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {w : Mixed.Family} {R : Set ℕ} (r : BranchReflection N w R)
    (hn : TransitiveZF N) (hk : K ∈ N) (sub : N ⊆ (site h e.height).ext G)
    {U : V} (hu : U ∈ N) {Q : Rule} (d : Track.Internal N Q) (l : Local Q)
    {T : MenuTable} (ht : T.Internal N)
    (solve : ∀ Y ∈ w, ∀ t, omegaGraph t ∈ N → (∀ i, t i ∈ U) → (∀ n, Q n Y t) →
      ∀ B ∈ reals N, ∃ f g, Solution (T.menu t) B Y f g)
    {s : ℕ → V} (ms : omegaGraph s ∈ (site h e.height).ext G)
    (hs : ∀ i, s i ∈ U)
    {A X : Set ℕ} (ha : A ∈ reals ((site h e.height).ext G))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite)
    (q : ∀ n, Q n X s) :
    let W := (site h e.height).ext G
    ∃ f g, MapCode W f ∧ MapCode W g ∧ Solution (T.menu s) A X f g := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨Z,mZ,a,ma,L,mL,ez,el⟩ := doubled hn ht hu
  have ok (i) : mark s A i ∈ Z :=
    (ez _).mpr ⟨_,hs i,_,nat_mem_omega _,rfl⟩
  have fs : firsts (mark s A) = s := by ext1; simp [firsts,mark]
  have wl : L.Internal W := ⟨sub mL.compat,sub mL.mask,sub mL.bit,sub mL.row⟩
  have qq : ∀ n, Q n X (firsts (mark s A)) := by rwa [fs]
  have inner : ∀ Y ∈ w, ∀ t, omegaGraph t ∈ N → (∀ i, t i ∈ Z) →
      (∀ n, Q n Y (firsts t)) → ∃ u, ∀ n, L.Check a n Y t u := by
    intro Y hy t mt tz qt
    have tu (i) : firsts t i ∈ U := by
      obtain ⟨x,hu,_,_,eq⟩ := (ez _).mp (tz i)
      simpa only [firsts,← eq,leftPart_pair] using hu
    obtain ⟨f,g,p⟩ := solve Y hy _ (firsts_mem hn mt) tu qt _ (marks_mem hn ma mt)
    rw [← (el t tz).1] at p
    exact p.check
  obtain ⟨u,mu,checks⟩ := query_transfer e h hc hg r hn hk mZ
    (project_internal hn d) (project_local l) (finite_test L a)
    (check_coded hn mL ma) (check_coded hw wl (sub ma)) inner hx sx xi
    (mark_mem hw ms ha) ok qq
  obtain ⟨eq,bit⟩ := el _ ok
  have ea : {i | mark s A i ∈ a} = A := by
    ext i
    change mark s A i ∈ a ↔ i ∈ A
    rw [bit,seconds,mark,rightPart_pair,nat_inj.eq_iff]
    by_cases e : i ∈ A <;> simp [e]
  have sol := solved checks
  rw [eq,fs,ea] at sol
  exact ⟨_,_,Menu.slot_code hw mu 0,Menu.slot_code hw mu 1,sol⟩

end Idempotent_Ultrafilters.Universe.Collapse
