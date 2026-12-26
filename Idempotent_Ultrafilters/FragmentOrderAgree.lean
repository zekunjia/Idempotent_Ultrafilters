module

public import Idempotent_Ultrafilters.SeedOrder

/-! # Coherence of the finite ordinal-tree orders

The order of two elements of a transitive container cannot be affected by
the presence of unrelated objects. This holds already at each finite stage.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SeedOrder

variable {T U x y : V} {R S : Rel}

/-- Agreement of two relations on the intersection of their domains. -/
def Agree (T U : V) (R S : Rel) :=
  ∀ ⦃x y⦄, x ∈ T → y ∈ T → x ∈ U → y ∈ U → (R x y ↔ S x y)

theorem Agree.symm (h : Agree T U R S) : Agree U T S R :=
  fun _ _ xu yu xt yt => (h xt yt xu yu).symm

private def Parts (T U : V) :=
  ∀ ⦃a b⦄, a ∈ T → b ∈ T → ZFSet.pair a b ∈ U → a ∈ U ∧ b ∈ U

private theorem parts (h : U.IsTransitive) : Parts T U := by
  intro a b _ _ he
  have m : ({a,b} : V) ∈ U := h.subset_of_mem he (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨h.subset_of_mem m (ZFSet.mem_pair.mpr (Or.inl rfl)),
    h.subset_of_mem m (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

private theorem Agree.fresh (h : Agree T U R S) (p : Parts T U)
    (xu : x ∈ U) (e : Fresh T R x) : Fresh U S x := by
  obtain ⟨xt,ne,a,at',b,bt,rfl,ra,rb⟩ := e
  obtain ⟨au,bu⟩ := p at' bt xu
  exact ⟨xu,fun d => ne ((h xt xt xu xu).mpr d),a,au,b,bu,rfl,
    (h at' at' au au).mp ra,(h bt bt bu bu).mp rb⟩

private theorem Agree.lex (h : Agree T U R S) (p : Parts T U)
    (xu : x ∈ U) (yu : y ∈ U)
    (e : Lex T R x y) : Lex U S x y := by
  obtain ⟨a,ta,b,tb,c,tc,d,td,rfl,rfl,q,r⟩ := e
  obtain ⟨ua,ub⟩ := p ta tb xu
  obtain ⟨uc,ud⟩ := p tc td yu
  exact ⟨a,ua,b,ub,c,uc,d,ud,rfl,rfl,(h ta tc ua uc).mp q,
    fun he => (h tb td ub ud).mp (r he)⟩

private theorem Agree.step (h : Agree T U R S) (p : Parts T U)
    (xt : x ∈ T) (yt : y ∈ T) (xu : x ∈ U) (yu : y ∈ U)
    (e : Next T R x y) : Next U S x y :=
  e.imp (h xt yt xu yu).mp fun d => ⟨h.fresh p yu d.1,
    d.2.imp (h xt xt xu xu).mp fun z => ⟨h.fresh p xu z.1,h.lex p xu yu z.2⟩⟩

theorem Agree.next_same (h : Agree T T R S) : Agree T T (Next T R) (Next T S) := by
  have p : Parts T T := fun _ _ a b _ => ⟨a,b⟩
  exact fun _ _ xt yt xu yu => ⟨h.step p xt yt xu yu,h.symm.step p xu yu xt yt⟩

theorem stage_agree (ht : T.IsTransitive) (hu : U.IsTransitive) (n : ℕ) :
    Agree T U (stage T n) (stage U n) := by
  induction n with
  | zero =>
    intro x y xt yt xu yu
    simp [stage,Initial,xt,yt,xu,yu]
  | succ n ih =>
    intro x y xt yt xu yu
    exact ⟨ih.step (parts hu) xt yt xu yu,ih.symm.step (parts ht) xu yu xt yt⟩

theorem whole_agree (ht : T.IsTransitive) (hu : U.IsTransitive)
    (xt : x ∈ T) (yt : y ∈ T) (xu : x ∈ U) (yu : y ∈ U) :
    Whole T x y ↔ Whole U x y :=
  exists_congr fun n => stage_agree ht hu n xt yt xu yu

end Idempotent_Ultrafilters.Universe.SeedOrder
