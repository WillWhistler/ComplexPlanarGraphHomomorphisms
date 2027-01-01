module

public import SymPlGH.Paper.Section14RecordProgramSelectBound

/-!
# The shape of the records of the run (proof of Lemma 14.23)

A machine reads a record in time polynomial in its bits; its number of darts is written in binary, so a machine
can only run over the darts when their number is bounded by the length of the tables. On a record of the run it is:
the rotation is a permutation of the darts (`Denotes`), so at most one dart lies beyond the rotation table (where
the rotation reads `0`), and `count ≤ |left| + 1` (`Holds.count_le`). The moves are computed by their machines on
records of this shape (`opShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The shape of a record for the machines of the moves**: at most one dart beyond the rotation table. -/
def opShape (r : Record) : Bool := decide (r.graph.count ≤ r.graph.left.length + 1)

/-- A rotation injective on the darts leaves at most one dart beyond its table. -/
theorem DartCode.count_le_of_L_inj (c : DartCode)
    (hinj : ∀ i < c.count, ∀ j < c.count, c.L i = c.L j → i = j) : c.count ≤ c.left.length + 1 := by
  by_contra h
  push_neg at h
  have h0 : c.L c.left.length = 0 := c.L_beyond (le_refl _)
  have h1 : c.L (c.left.length + 1) = 0 := c.L_beyond (by omega)
  have := hinj _ (by omega) _ (by omega) (h0.trans h1.symm)
  omega

/-- **On a record of the run the rotation leaves at most one dart beyond its table.** -/
theorem Holds.count_le {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record}
    (h : Holds D K Kt letters decs PM x r) : r.graph.count ≤ r.graph.left.length + 1 := by
  obtain ⟨nm, Dt, _, _, st, dn, -⟩ := h.2.2.2.2.2.2.2.2.2
  obtain ⟨e, hL, -⟩ := dn.darts
  apply r.graph.count_le_of_L_inj
  intro i hi j hj hij
  have hL' : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
  have ei : (e (e.symm ⟨i, hi⟩)).val = i := by simp
  have ej : (e (e.symm ⟨j, hj⟩)).val = j := by simp
  rw [← ei, ← ej, hL', hL'] at hij
  have := st.S.left.injective (e.injective (Fin.ext hij))
  rw [← ei, ← ej, this]

theorem Holds.opShape {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record}
    (h : Holds D K Kt letters decs PM x r) : opShape r = true := decide_eq_true h.count_le

/-- **A move guarded by the shape**: the move on a record of the shape, nothing otherwise. -/
def shapedOp (op : Record → ℕ → Option Record) (r : Record) (d : ℕ) : Option Record :=
  if opShape r then op r d else none

/-- On a record of the run the guarded move is the move. -/
theorem Holds.shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record}
    (h : Holds D K Kt letters decs PM x r) (op : Record → ℕ → Option Record) (d : ℕ) :
    shapedOp op r d = op r d := by
  simp [Section14Record.shapedOp, h.opShape]

/-- **A move specification holds for the guarded move.** -/
theorem moveSpec_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpec D K Kt letters decs PM kind op) : MoveSpec D K Kt letters decs PM kind (shapedOp op) := by
  intro x r d hr ha
  rw [hr.shapedOp op d]
  exact h x r d hr ha

/-- **The detached trees stay small under the guarded move.** -/
theorem moveSpecDetached_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : MoveSpecDetached D K Kt letters decs PM kind op) :
    MoveSpecDetached D K Kt letters decs PM kind (shapedOp op) := by
  intro x r d hr ha hs r' h'
  rw [hr.shapedOp op d] at h'
  exact h x r d hr ha hs r' h'

end SymPlGH.Paper.Section14Record
