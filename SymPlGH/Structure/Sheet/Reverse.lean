module

public import SymPlGH.Structure.Sheet.Forward
public import SymPlGH.Problem.SheetProbeClosure
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# The reverse reduction to the zero sheet, ordinary mode, from a word probe

Corollary 4.6 and Theorem 25.5, ordinary mode. A positive rational
table `base ^ dist(x, y)` in the binary graph closure of the edge, whose
distance vanishes exactly on pairs of colours with equal words, pays the
matched-word mask; putting the mask in parallel with the edge and
extracting the component of a colour of word zero gives the zero sheet
(`nonempty_selectedSheetQuery_of_sheetProbeClosure`). The
selected component is the zero sheet up to the order of its colours, so the
two have the same value (`value_selectedSheet_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.SheetSelector

/-- Two presentations over the same field with the same value function
have the same hardness. -/
theorem isTuringHard_of_value_eq {q m : ℕ} (P : Presentation q) (Q : Presentation m)
    (field : Q.field = P.field) (same : ∀ input, HEq (value Q input) (value P input))
    (hard : IsTuringHard P) : IsTuringHard Q := by
  obtain ⟨fQ, iQ⟩ := Q
  obtain ⟨fP, iP⟩ := P
  dsimp only at field
  subst field
  have equal : value ⟨fQ, iQ⟩ = value ⟨fQ, iP⟩ := funext fun input => eq_of_heq (same input)
  unfold SymPlGH.GHStatement.IsTuringHard at hard ⊢
  rw [equal]
  exact hard

/-- **(for Theorem 25.5), reverse reduction, ordinary mode, from a word probe.**
For a presentation of a zero-free ordinary edge and any enumeration `row`
of the colours of word zero, a positive rational word probe in the binary
graph closure transfers hardness of the restriction to word zero to the
edge. -/
theorem isTuringHard_of_wordZero_ordinary_of_probe {q m : ℕ} (P : Presentation q)
    {A : Fin q → Fin q → ℂ} (G : GridPresentation A)
    (live : ∀ i j, P.interaction.table i j ≠ 0) (row : Fin m → Fin q)
    (injective : Function.Injective row) (word : ∀ i, G.leftWord (row i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x) (i0 : Fin m)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1) (distance : Fin q → Fin q → ℕ)
    (zero : ∀ i j, distance i j = 0 ↔ G.leftWord i = G.leftWord j)
    (member : (fun ij : Fin q × Fin q => ((base ^ distance ij.1 ij.2 : ℚ) : ℂ)) ∈
      P.binaryGraphClosure)
    (hard : IsTuringHard (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m)) :
    IsTuringHard P := by
  classical
  let root := row i0
  let S := sheetColours P G.leftWord root
  have mem (x : Fin q) : x ∈ S ↔ G.leftWord x = fun _ => false := by
    rw [mem_sheetColours P G.leftWord root live x, word i0]
  obtain ⟨query⟩ := nonempty_selectedSheetQuery_of_sheetProbeClosure P G.leftWord live root
    distance zero base positive active member
  apply isTuringHard_of_publicFiniteQuery _ _ query
  let e : Fin m ≃ Fin (Fintype.card (SubsetColour q S)) :=
    (Equiv.ofBijective (fun i => (⟨row i, (mem _).mpr (word i)⟩ : SubsetColour q S))
      ⟨fun i j h => injective (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := onto x.1 ((mem _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩).trans (subsetIndexEquiv S).symm
  have embed (i : Fin m) : subsetColourEmbedding S (e i) = row i := by
    change ((subsetIndexEquiv S) ((subsetIndexEquiv S).symm _)).val = row i
    rw [Equiv.apply_symm_apply]
    rfl
  refine isTuringHard_of_value_eq (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m) (selectedSheet P G.leftWord root)
    rfl (fun input => heq_of_eq ?_) hard
  let g := input.val.toGraph (Classical.choose input.property)
  change Grid.homSum g (fun a b => P.interaction.table (subsetColourEmbedding S a)
      (subsetColourEmbedding S b)) = Grid.homSum g (fun i j => P.interaction.table (row i) (row j))
  rw [← Grid.homSum_equiv g e]
  simp only [embed]

end SymPlGH.Structure
