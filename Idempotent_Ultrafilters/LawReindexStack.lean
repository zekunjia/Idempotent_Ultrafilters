module

public import Idempotent_Ultrafilters.LawReindexPrograms

/-!
# Stacking a ground sequence of programs

Rows zero and one are the oracle and NOR of the same list of inputs.
Every other used row lies in a disjoint copy of one of the supplied
programs. Atom coordinates are literals, not references to other rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName
open scoped Classical

variable {N : Set V} {l : ℕ} {a b c : Env l → ℕ}

private def slot (i j : ℕ) := Bases.cell i j + 2

private theorem slot_eq {i j u v : ℕ} (e : slot i j = slot u v) : i = u ∧ j = v :=
  Bases.cell_injective (Nat.add_right_cancel e)

private theorem slot_term (h : TransitiveZF N) (ha : Number N a) (hb : Number N b) :
    Number N fun v => slot (a v) (b v) :=
  ((numbered h ha hb).succ h).succ h

private theorem prev_term (h : TransitiveZF N) (ha : Number N a) :
    Number N fun v => a v - 1 := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have z : Number N (fun _ : Env (l+1) => 0) := Term.param (nat_mem_model h 0)
  have t := (first N l).num h
  apply (((first N l).mem (Term.param h.infinity)).and
    ((eqNat (t.succ h) ha.lift).or ((eqNat t z).and (eqNat ha.lift z)))).congr
  intro v _
  change (v 0 ∈ ZFSet.omega ∧ (num (v 0) + 1 = a (drop v) ∨
    num (v 0) = 0 ∧ a (drop v) = 0)) ↔ v 0 = nat (a (drop v) - 1)
  constructor
  · rintro ⟨m,e⟩
    exact (nat_num m).symm.trans (congrArg nat (by omega))
  · intro e
    rw [e,num_nat]
    exact ⟨nat_mem_omega _,by omega⟩

private theorem branch_term (h : TransitiveZF N) (ha : Number N a) (i : ℕ)
    (hb : Number N b) (hc : Number N c) :
    Number N fun v => if a v = i then b v else c v := by
  simpa only [Number,apply_ite nat] using switch_term h ha i hb hc

private noncomputable def unpack (g : ℕ → ℕ → ℕ → ℕ) (x m : ℕ) : ℕ :=
  if e : ∃ i j, slot i j = x then g e.choose e.choose_spec.choose m else 0

private theorem unpack_slot (g : ℕ → ℕ → ℕ → ℕ) (i j m : ℕ) :
    unpack g (slot i j) m = g i j m := by
  have e : ∃ u v, slot u v = slot i j := ⟨i,j,rfl⟩
  obtain ⟨a,b⟩ := slot_eq e.choose_spec.choose_spec
  rw [unpack,dite_eq_left e,b,a]

private theorem unpack_term (h : TransitiveZF N) (ha : Number N a) (hb : Number N b)
    (g : ℕ → ℕ → ℕ → ℕ)
    (hg : ∀ {s : ℕ} {i j m : Env s → ℕ}, Number N i → Number N j → Number N m →
      Number N (fun v => g (i v) (j v) (m v))) :
    Number N (fun v => unpack g (a v) (b v)) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have i := ((first N (l+1)).num h).lift
  have j := (first N (l+2)).num h
  have e := eqNat (slot_term h i j) ha.lift.lift.lift
  have onSlot : Definable N fun v : Env (l+1) =>
      ∃ p q, slot p q = a (drop v) ∧ v 0 = nat (g p q (b (drop v))) := by
    apply exNat h
    apply exNat h
    exact e.and ((first N l).weaken.weaken.eq (hg i j hb.lift.lift.lift))
  have used : Definable N fun v : Env (l+1) => ∃ p q, slot p q = a (drop v) := by
    apply exNat h
    apply exNat h
    exact e
  apply (onSlot.or (used.neg.and ((first N l).eq (Term.param (nat_mem_model h 0))))).congr
  intro v _
  change _ ↔ v 0 = nat (unpack g (a (drop v)) (b (drop v)))
  constructor
  · rintro (⟨p,q,e,r⟩|⟨e,r⟩)
    · rw [← e,unpack_slot]
      exact r
    · rw [unpack,dite_eq_right e]
      exact r
  · intro r
    by_cases e : ∃ p q, slot p q = a (drop v)
    · obtain ⟨p,q,eq⟩ := e
      exact Or.inl ⟨p,q,eq,by rwa [← eq,unpack_slot] at r⟩
    · exact Or.inr ⟨e,by rwa [unpack,dite_eq_right e] at r⟩

variable (f : ℕ → Program N) (k : ℕ → ℕ)

private noncomputable def copied (i j m : ℕ) : ℕ :=
  if m = 0 then opcode (f i).raw j else
    if opcode (f i).raw j = 1 then port (f i).raw j (m - 1) else
      slot i (port (f i).raw j (m - 1))

private noncomputable def stacked (x m : ℕ) : ℕ :=
  if x = 0 then (if m = 0 then 3 else slot (m - 1) (k (m - 1))) else
  if x = 1 then (if m = 0 then 2 else slot (m - 1) (k (m - 1))) else
    unpack (copied f) x m

private theorem stacked_mem (h : TransitiveZF N)
    (mf : omegaGraph (fun i => (f i).raw) ∈ N) (mk : MapCode N k) :
    code (stacked f k) ∈ N := by
  apply omegaGraph_of_term h
  apply Term.graph_by h
  have x := ((first N 0).num h).lift
  have m := (first N 1).num h
  have p := prev_term h m
  have z := slot_term h p (apply_number h mk p)
  refine branch_term h x 0 (branch_term h m 0 (b := fun _ => 3) (Term.param
    (nat_mem_model h 3)) z) (branch_term h x 1 (branch_term h m 0 (b := fun _ => 2)
      (Term.param (nat_mem_model h 2)) z) (unpack_term h x m (copied f) ?_))
  intro s i j u hi hj hu
  have pr : Term N fun v => (f (i v)).raw := by
    simpa only [readAt_graph] using (Term.param mf).readAt hi h
  have op := opcode_term h pr hj
  have arg := port_term h pr hj (prev_term h hu)
  exact branch_term h hu 0 op (branch_term h op 1 arg (slot_term h hi arg))

private theorem stacked_slot (i j m : ℕ) :
    stacked f k (slot i j) m = copied f i j m := by
  have z : slot i j ≠ 0 := by unfold slot; omega
  have o : slot i j ≠ 1 := by unfold slot; omega
  rw [stacked,ite_eq_right z,ite_eq_right o,unpack_slot]

private theorem slot_opcode (i j : ℕ) :
    opcode (code (stacked f k)) (slot i j) = opcode (f i).raw j := by
  simp only [opcode,code,readAt_graph,num_nat,stacked_slot,copied,ite_true]

private theorem slot_port (i j m : ℕ) :
    port (code (stacked f k)) (slot i j) m =
      if opcode (f i).raw j = 1 then port (f i).raw j m else
        slot i (port (f i).raw j m) := by
  simp only [port,code,readAt_graph,num_nat,stacked_slot,copied,Nat.succ_ne_zero,
    ite_false,Nat.add_sub_cancel]

private theorem root_port (i : ℕ) :
    port (code (stacked f k)) 0 i = slot i (k i) ∧
    port (code (stacked f k)) 1 i = slot i (k i) := by
  simp [port,code,stacked]

private theorem slot_acc (i j : ℕ) :
    Acc (edge (code (stacked f k))) (slot i j) := by
  induction j using (f i).founded.induction with
  | h j ih =>
    constructor
    rintro _ ⟨op,m,rfl⟩
    rw [slot_opcode] at op
    rw [slot_port,ite_eq_right (by omega)]
    exact ih _ ⟨op,m,rfl⟩

private theorem stacked_founded : WellFounded (edge (code (stacked f k))) := by
  constructor
  intro x
  by_cases e : ∃ i j, slot i j = x
  · obtain ⟨i,j,rfl⟩ := e
    exact slot_acc f k i j
  constructor
  rintro _ ⟨op,m,rfl⟩
  by_cases z : x = 0
  · rw [z,(root_port f k m).1]
    exact slot_acc f k _ _
  by_cases o : x = 1
  · rw [o,(root_port f k m).2]
    exact slot_acc f k _ _
  simp only [opcode,code,readAt_graph,num_nat,stacked,ite_eq_right z,ite_eq_right o,
    unpack,dite_eq_right e] at op
  omega

private theorem stacked_matches (i t : ℕ) :
    Matches (code (stacked f k)) (f i).raw (slot i t) t := by
  refine ⟨fun a b => slot i b = a,rfl,?_⟩
  rintro _ j rfl
  rw [slot_opcode]
  refine ⟨rfl,fun eq => ?_,fun ge m => ?_⟩
  · rw [slot_port,ite_eq_left eq]
  · rw [slot_port,ite_eq_right (by omega)]

/-- Stack the selected instructions of a sequence of internal programs,
sharing all ports between a fresh oracle and a fresh NOR. -/
theorem stack (h : TransitiveZF N) (f : ℕ → Program N) (k : ℕ → ℕ)
    (mf : omegaGraph (fun i => (f i).raw) ∈ N) (mk : MapCode N k) :
    ∃ Q : Program N, opcode Q.raw 1 = 2 ∧
      (∀ i, port Q.raw 0 i = port Q.raw 1 i) ∧
      ∀ i, Matches Q.raw (f i).raw (port Q.raw 0 i) (k i) := by
  have rt : 3 ≤ opcode (code (stacked f k)) 0 := by simp [opcode,code,stacked]
  refine ⟨⟨stacked f k,stacked_mem f k h mf mk,stacked_founded f k,rt⟩,?_,?_,?_⟩
  · simp [raw,opcode,code,stacked]
  · exact fun i => (root_port f k i).1.trans (root_port f k i).2.symm
  · intro i
    exact (root_port f k i).1.symm ▸ stacked_matches f k i (k i)

/-- Stack the dictionaries in the same disjoint slots as the instructions.
The root ports select the designated instructions, and the only ports
which are not moved into the copy are literal atom coordinates. -/
theorem stack_layout (h : TransitiveZF N) (f : ℕ → Program N) (k : ℕ → ℕ) (b : ℕ → V)
    (mf : omegaGraph (fun i => (f i).raw) ∈ N) (mk : MapCode N k) (mb : omegaGraph b ∈ N) :
    ∃ (Q : Program N) (r : V) (u : ℕ → ℕ → ℕ), r ∈ N ∧ opcode Q.raw 1 = 2 ∧
      (∀ i, port Q.raw 0 i = u i (k i) ∧ port Q.raw 1 i = u i (k i)) ∧
      (∀ i j, readAt r (u i j) = readAt (b i) j) ∧
      (∀ i j, opcode Q.raw (u i j) = opcode (f i).raw j) ∧
      ∀ i j m, port Q.raw (u i j) m =
        if opcode (f i).raw j = 1 then port (f i).raw j m else u i (port (f i).raw j m) := by
  let r := omegaGraph fun x => readAt (b (unpack (fun i _ _ => i) x 0))
    (unpack (fun _ j _ => j) x 0)
  have mr : r ∈ N := by
    apply omegaGraph_of_term h
    have x := (first N 0).num h
    have z : Number N (fun _ : Env 1 => 0) := Term.param (nat_mem_model h 0)
    have i := unpack_term h x z (fun i _ _ => i) (fun a _ _ => a)
    have j := unpack_term h x z (fun _ j _ => j) (fun _ a _ => a)
    exact (Diagonal.term h mb i).readAt j h
  have rt : 3 ≤ opcode (code (stacked f k)) 0 := by simp [opcode,code,stacked]
  refine ⟨⟨stacked f k,stacked_mem f k h mf mk,stacked_founded f k,rt⟩,r,slot,mr,?_,
    root_port f k,?_,slot_opcode f k,slot_port f k⟩
  · simp [raw,opcode,code,stacked]
  · intro i j
    simp only [r,readAt_graph,unpack_slot]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
