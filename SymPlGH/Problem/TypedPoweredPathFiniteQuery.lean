module

public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.ColoredGadgetReindex
public import PlanarHom.PlanarFaces

/-!
# Typed series paths with two parallel edge bundles

The two bundles share one private vertex with its own declared
domain. Exact ordered endpoint policies are checked independently
for each bundle. The path has one actual planar template and one
private colour sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedIncidence

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open SymPlGH.Reduction.Exact

abbrev junctionIndex : PUnit ⊕ (Empty ⊕ Empty) ≃ Fin 1 :=
  (Equiv.sumEmpty PUnit (Empty ⊕ Empty)).trans (Equiv.ofUnique PUnit (Fin 1))

/-- The ordered series of the two edge bundles. -/
def poweredPath (m n : ℕ) : TwoTerminal (Fin 1) (Fin (m + n)) :=
  ((TwoTerminal.parallelEdges m).series (TwoTerminal.parallelEdges n)).reindexInternal
    junctionIndex finSumFinEquiv

/-- The powered path gadget is a planar edge gadget. -/
theorem poweredPath_planar (m n : ℕ) : TwoTerminal.PlanarEdgeGadget (poweredPath m n) :=
  TwoTerminal.reindexInternal_planar _ _ _
    ((TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget m).series
      (TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget n))

/-- The first `m` edges of the powered path start at the left terminal. -/
@[simp] theorem poweredPath_leftSrc {m n : ℕ} (i : Fin m) :
    (poweredPath m n).src (Fin.castAdd n i) = Sum.inl false := by
  change (poweredPath m n).src (finSumFinEquiv (Sum.inl i)) = _
  simp [poweredPath, TwoTerminal.reindexInternal, TwoTerminal.series, TwoTerminal.parallelEdges,
    MultiGraph.reindex, TwoTerminal.seriesLeft]

/-- The first `m` edges of the powered path end at the middle vertex. -/
@[simp] theorem poweredPath_leftDst {m n : ℕ} (i : Fin m) :
    (poweredPath m n).dst (Fin.castAdd n i) = Sum.inr 0 := by
  change (poweredPath m n).dst (finSumFinEquiv (Sum.inl i)) = _
  simp [poweredPath, TwoTerminal.reindexInternal, TwoTerminal.series, TwoTerminal.parallelEdges,
    MultiGraph.reindex, TwoTerminal.seriesLeft, junctionIndex, Equiv.sumEmpty, Equiv.ofUnique]

/-- The last `n` edges of the powered path start at the middle vertex. -/
@[simp] theorem poweredPath_rightSrc {m n : ℕ} (i : Fin n) :
    (poweredPath m n).src (Fin.natAdd m i) = Sum.inr 0 := by
  change (poweredPath m n).src (finSumFinEquiv (Sum.inr i)) = _
  simp [poweredPath, TwoTerminal.reindexInternal, TwoTerminal.series, TwoTerminal.parallelEdges,
    MultiGraph.reindex, TwoTerminal.seriesRight, junctionIndex, Equiv.sumEmpty, Equiv.ofUnique]

/-- The last `n` edges of the powered path end at the right terminal. -/
@[simp] theorem poweredPath_rightDst {m n : ℕ} (i : Fin n) :
    (poweredPath m n).dst (Fin.natAdd m i) = Sum.inl true := by
  change (poweredPath m n).dst (finSumFinEquiv (Sum.inr i)) = _
  simp [poweredPath, TwoTerminal.reindexInternal, TwoTerminal.series, TwoTerminal.parallelEdges,
    MultiGraph.reindex, TwoTerminal.seriesRight]

/-- Each bundle uses its own fixed binary label. -/
def bundleLabels {b : ℕ} (m n : ℕ) (first second : Fin b) : Fin (m + n) → Fin b :=
  Fin.addCases (fun _ : Fin m => first) (fun _ : Fin n => second)

/-- Exact value of the path through the prescribed middle domain. -/
def restrictedPoweredPathTable {C K : Type} [Fintype C] [CommSemiring K]
    (A B : Matrix C C K) (middle : Set C) (m n : ℕ) : Matrix C C K :=
  fun i j => ∑ c : C, indicator middle c * (A i c ^ m * B c j ^ n)

/-- The coloured domain interaction of the powered path is the restricted powered path table. -/
theorem poweredPath_value {C K : Type} [Fintype C] [Field K] {b dt : ℕ}
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (first second : Fin b) (tag : Fin dt) (m n : ℕ) (i j : C) :
    coloredDomainInteraction (poweredPath m n) (bundleLabels m n first second)
      (fun _ : Fin 1 => tag) M D i j =
      restrictedPoweredPathTable (M first) (M second) (D tag) m n i j := by
  classical
  unfold coloredDomainInteraction restrictedPoweredPathTable
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  rw [Fin.prod_univ_add]
  simp [bundleLabels, TwoTerminal.extend, Equiv.funUnique, Equiv.piUnique, mul_comm]

/-- Append the two-bundle path with the selected tags on its ends
and the declared private domain at the junction. -/
def poweredPathAppendStructuredFiniteQuery
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {b u dt dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (first second : Fin b) (left middle right : Fin dt) (m n : ℕ)
    (hLeft : B first left middle) (hRight : B second middle right) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = left ∧ y = right)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
          EncodedGraph (appendOne B (fun x y => x = left ∧ y = right)) T g} =>
        totalEvaluation (appendOne M
          (restrictedPoweredPathTable (M first) (M second) (D middle) m n))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    (poweredPath m n) (bundleLabels m n first second) (fun _ => middle)
    (poweredPath_planar m n) M U D B T
      (fun x y => x = left ∧ y = right) left ?_
      (restrictedPoweredPathTable (M first) (M second) (D middle) m n) ?_
  · intro x y hh e
    obtain ⟨rfl, rfl⟩ := hh
    refine Fin.addCases ?_ ?_ e
    · intro i
      simpa [bundleLabels, TwoTerminal.extend] using hLeft
    · intro i
      simpa [bundleLabels, TwoTerminal.extend] using hRight
  · intro x y _ i _ j _
    exact poweredPath_value M D first second middle m n i j

end SymPlGH.TypedIncidence
