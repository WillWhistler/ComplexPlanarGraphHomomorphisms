module

public import SymPlGH.Paper.Statement.LibGraph
public import SymPlGH.FiniteType.Basic

/-!
# Finite type in the statement vocabulary is finite raw type

The gadgets of `Defs` are the ordered boundary graphs of the library, drawn
with the multigraphs and plane drawings of the public statement; the two
notions of drawing have the same fields. The values agree (`gadgetValue` is
`boundaryGraphValue` with unit weights, `blockGadgetValue` is
`typedBoundaryGraphValue` with the double table), and so do the
identifications of repeated terminals and the lines.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement

section Values

variable {K : Type} [Field K] {n : ℕ} {V E : Type} [Fintype V] [Fintype E]

/-- A gadget value is the library's boundary graph value with one table and
unit weights. -/
private theorem gadgetValue_eq_boundaryGraphValue {C : Type} [Fintype C] (M : Matrix C C K)
    (G : MultiGraph (Fin n ⊕ V) E) :
    gadgetValue M G = SymPlGH.boundaryGraphValue (toLibGraph G) (fun _ => M) (fun _ => 1) := by
  funext x
  simp only [gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one, one_mul]
  rfl

/-- A gadget value of a bipartite block is the library's typed boundary graph
value with the double table. -/
private theorem blockGadgetValue_eq_typed {L R : Type} [Fintype L] [Fintype R]
    (B : Matrix L R K) (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue B G sort = SymPlGH.typedBoundaryGraphValue (toLibGraph G)
      (fun _ => SymPlGH.FiniteType.doubleTable B) SymPlGH.FiniteType.shoreOf sort := by
  funext x
  rw [SymPlGH.typedBoundaryGraphValue_eq_taggedSum]
  unfold blockGadgetValue
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases same : f.val (.inl i) = x i <;> simp [same]

end Values

section Sets

variable {K : Type} [Field K]

private theorem gadgetValues_eq {C : Type} [Fintype C] (M : Matrix C C K) (m : ℕ) :
    gadgetValues M m = SymPlGH.FiniteType.ordinaryMarkedTensors M m := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, ⟨d⟩, rfl⟩
    exact ⟨V, E, _, _, toLibGraph G, ⟨TerminalDrawing.toOrdered d⟩, fun _ => M, fun _ => rfl,
      gadgetValue_eq_boundaryGraphValue M G⟩
  · rintro ⟨V, E, _, _, G, ⟨d⟩, A, hA, rfl⟩
    obtain rfl : A = fun _ => M := funext hA
    exact ⟨V, E, _, _, ofLibGraph G, ⟨TerminalDrawing.ofOrdered d⟩,
      (gadgetValue_eq_boundaryGraphValue M (ofLibGraph G)).symm⟩

private theorem blockGadgetValues_eq {L R : Type} [Fintype L] [Fintype R] (B : Matrix L R K)
    {m : ℕ} (word : Fin m → Fin 2) :
    blockGadgetValues B word = SymPlGH.FiniteType.sortedMarkedTensors B word := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, ⟨d⟩, sort, rfl⟩
    exact ⟨V, E, _, _, toLibGraph G, ⟨TerminalDrawing.toOrdered d⟩, sort,
      blockGadgetValue_eq_typed B G _⟩
  · rintro ⟨V, E, _, _, G, ⟨d⟩, sort, rfl⟩
    exact ⟨V, E, _, _, ofLibGraph G, ⟨TerminalDrawing.ofOrdered d⟩, sort,
      (blockGadgetValue_eq_typed B (ofLibGraph G) _).symm⟩

/-- The identification of repeated terminals is the library's equality
pullback. -/
private theorem identifyTerminals_eq {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m) :
    (identifyTerminals occ : ((Fin m → D) → K) → _) =
      SymPlGH.FiniteType.equalityPullback occ := rfl

end Sets

/-- Finite type of a matrix is finite raw type in ordinary mode
(Section 2). -/
theorem finiteType_iff_ordinaryFRT {K C : Type} [Field K] [Fintype C] (M : Matrix C C K) :
    FiniteType M ↔ SymPlGH.FiniteType.OrdinaryFRT M := by
  simp only [FiniteType, SymPlGH.FiniteType.OrdinaryFRT, gadgetValues_eq, identifyTerminals_eq]
  rfl

/-- Finite type of a bipartite block is finite raw type in sorted mode
(Section 2). -/
theorem finiteTypeBlock_iff_sortedFRT {K L R : Type} [Field K] [Fintype L] [Fintype R]
    (B : Matrix L R K) : FiniteTypeBlock B ↔ SymPlGH.FiniteType.SortedFRT B := by
  simp only [FiniteTypeBlock, SymPlGH.FiniteType.SortedFRT, blockGadgetValues_eq,
    identifyTerminals_eq]
  rfl

end SymPlGH.Paper
