module

public import SymPlGH.Paper.Section13LabelTablesInstances
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays

/-!
# The family of planar maps with free code legs as a label-table scheme

The family of a record datum with code legs (`planarFamily`), the family of the evaluators of the
odd and of the even weighted problems, is an instance of the label-table scheme of 13.20
(`planarScheme`, `planarScheme_functions`). Given a physical frame of the datum with its closure
and top wiring, and finitely many rays of palette diagrams between physical words:

* the diagrams of `n` legs are the planar maps with free code legs that are central at every leg
  tuple, the members of the family being their readings;
* the boundary is one product, over the finitely many choices of at most `n` top legs with their
  sorts and positions, of the spaces of tensors from the empty word to the top block of those legs;
* the reading is the sum of the top readings of the factors (`topReading`);
* the value of a diagram is zero or a multiple of the reading of one palette diagram placed at one
  factor (`member_reading`), so the values lie on finitely many lines.

The family of tables of the scheme is `planarFamily` itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.LabelTables

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.Shape
  SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Record.PhysicalFrame SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ}
variable {PF : PhysicalFrame R q} {laws : R.Laws} {CL : RecordCodeLegs R laws q}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

namespace Planar

variable (PF) in
/-- The choices of at most `n` top legs: their number, their sorts and their positions. -/
abbrev TopChoice (n : ℕ) : Type := Σ n' : Fin (n + 1), (Fin n' → PF.LegSort) × (Fin n' → Fin n)

variable (PF) in
/-- **The fixed boundary of `n` legs**: a tensor from the empty word to the top block of every
choice of top legs. -/
abbrev Boundary (n : ℕ) : Type :=
  (k : TopChoice PF n) → Mat PF.B.dim (PF.physWord (.word []) ()) (PF.blockWord (PF.top k.2.1))

variable (PF) in
/-- **The fixed reading of the boundary**: the sum of the top readings of the factors. -/
def boundaryRead (n : ℕ) : Boundary PF n →ₗ[ℂ] ((Fin n → Fin q) → ℂ) :=
  ∑ k : TopChoice PF n, (topReading PF k.2.1 k.2.2).comp (LinearMap.proj k)

theorem boundaryRead_single (n : ℕ) (k : TopChoice PF n) (c : ℂ)
    (N : Mat PF.B.dim (PF.physWord (.word []) ()) (PF.blockWord (PF.top k.2.1))) :
    boundaryRead PF n (c • Pi.single k N) = c • topReading PF k.2.1 k.2.2 N := by
  classical
  rw [map_smul]
  congr 1
  unfold boundaryRead
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

variable (PF) in
/-- **The values at the boundary**: zero and the multiples of the reading of one palette diagram
at one factor. -/
def boundaryValues (n : ℕ) : Set (Boundary PF n) :=
  {v | v = 0 ∨ ∃ (c : ℂ) (w : Boundary PF n), w ∈ (⋃ k : TopChoice PF n,
      (LinearMap.single ℂ (fun k : TopChoice PF n =>
        Mat PF.B.dim (PF.physWord (.word []) ()) (PF.blockWord (PF.top k.2.1))) k) ''
        Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord (.word []) ())
          (PF.blockWord (PF.top k.2.1)) → _)) ∧ v = c • w}

theorem boundaryValues_finite
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a)
        (PF.physWord t b) → _)).Finite)
    (n : ℕ) : (projectiveRay ℂ '' boundaryValues PF n).Finite := by
  refine rays_finite_multiples ?_
  rw [Set.image_iUnion]
  exact Set.finite_iUnion fun k => finite_rays_image _
    (finite (.word []) .ref () ⟨k.1, PF.top k.2.1⟩)

variable (R laws CL) in
/-- **The diagrams of `n` legs**: the planar maps with free code legs that are central at every leg
tuple. -/
def PlanarDiagram (X : LegGens R q) (n : ℕ) : Type :=
  {Y : (Fin n → Fin q) → Matrix ⟦.ref⟧ ⟦.word []⟧ L.K //
    PlanarHolds R laws CL X (s := .word []) (t := .ref) Y ∧ ∀ t, R.IsCentral fun i => Y t i ()}

end Planar

open Planar

/-- **The family of planar maps with free code legs as a label-table scheme** (13.20): its diagrams
are the central planar maps with free code legs, read at one fixed boundary by the top readings. -/
def planarScheme (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a)
        (PF.physWord t b) → _)).Finite)
    {X : LegGens R q} (hX : PhysicalGens PF X) : LabelTableScheme q :=
  LabelTableScheme.ofReadings (planarFamily R laws CL X) L.complexEmbedding
    (PlanarDiagram R laws CL X)
    (fun _ Y t => R.readVec (Y.1 t)) (fun _ Y => ⟨Y.1, Y.2.1, Y.2.2, rfl⟩)
    (fun _ _ ⟨Y, hY, cY, e⟩ => ⟨⟨Y, hY, cY⟩, e.symm⟩)
    (Boundary PF) (boundaryRead PF) (boundaryValues PF) (boundaryValues_finite finite)
    (fun n Y => by
      rcases member_reading C top hX Y.2.1 with h0 | ⟨n', τ', pos, G, c, hn', hG⟩
      · exact ⟨0, Or.inl rfl, by rw [map_zero]; exact h0.symm⟩
      · let k : TopChoice PF n := ⟨⟨n', Nat.lt_succ_of_le hn'⟩, τ', pos⟩
        refine ⟨c • Pi.single k (PF.B.read' G),
          Or.inr ⟨c, _, Set.mem_iUnion.mpr ⟨k, PF.B.read' G, ⟨G, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [boundaryRead_single]
        exact hG.symm)

/-- **The family of tables of `planarScheme` is the family of planar maps with free code legs.** -/
theorem planarScheme_functions (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a)
        (PF.physWord t b) → _)).Finite)
    {X : LegGens R q} (hX : PhysicalGens PF X) (n : ℕ) :
    ((planarScheme C top finite hX).family (L.toMatrixValuePresentation q)
      L.complexEmbedding).functions n =
      (planarFamily R laws CL X).functions n :=
  LabelTableScheme.ofReadings_functions _ _ _ _ _ _ _ _ _ _ _ n

/-- **The family of a record datum with code legs is covered by the label-table scheme** (13.20,
the instance of the odd evaluator): its members are exactly the tables of a label-table scheme, so
its finite type is that of the scheme. -/
theorem planarFamily_eq_labelTables (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a)
        (PF.physWord t b) → _)).Finite)
    {X : LegGens R q} (hX : PhysicalGens PF X) :
    ∃ S : LabelTableScheme q, ∀ n,
      (S.family (L.toMatrixValuePresentation q) L.complexEmbedding).functions n =
        (planarFamily R laws CL X).functions n :=
  ⟨planarScheme C top finite hX, planarScheme_functions C top finite hX⟩

end SymPlGH.Paper.LabelTables
