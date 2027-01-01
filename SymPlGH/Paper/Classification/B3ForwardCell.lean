module

public import SymPlGH.Structure.Sheet.ForwardSorted
public import SymPlGH.Paper.NormalForm.ForwardFPBipartite
public import SymPlGH.Paper.Classification.B3ForwardScaled

/-!
# Theorem B (3): the block without magnitudes reduces to the cell at zero

The forward half of Theorem 25.5, read as a reduction. At a presentation of
the lifted edge the value of the edge is the value of its cell `(0, 0)` (the
zero sheet) times one Ising sum with sign insertions per word axis,

  `Z_D(G) = Z_{D₀}(G) ∏_j I(G, {v : b(deg v)_j = 1}; κ_j)`,

read in an exact field containing the field of the edge and the data of the
presentation, with the Ising sums computed in polynomial time (Theorem 5.1).
One query to the cell on the same graph, multiplied by the Ising product,
gives the value of the edge; in sorted mode the left character is read at the
left vertices and the right one at the right vertices, and the problem of a
block is that of its symmetric block (Theorem 2.3).

* `nonempty_wordZeroQuery_ordinary`, `nonempty_zeroSheetQuery_ordinary`;
* `nonempty_wordZeroQuery_sorted`, `nonempty_zeroSheetQuery_sorted`;
* `nonempty_zeroSheetQuery`: both modes at once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open scoped BigOperators

/-- **Theorem 25.5, forward reduction, ordinary mode**, for a presentation of
the complex table of an ordinary edge and any enumeration `row` of the colours
of word zero: the problem of the edge reduces to that of its restriction to
those colours. -/
theorem nonempty_wordZeroQuery_ordinary {q m : ℕ} (P : Presentation q)
    {A : Fin q → Fin q → ℂ} (G : GridPresentation A)
    (read : ∀ x y, A x y = P.field.complexEmbedding (P.interaction.table x y)) (x0 : Fin q)
    (ordinary : G.IsOrdinary) (row : Fin m → Fin q) (injective : Function.Injective row)
    (word : ∀ i, G.leftWord (row i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x) :
    Nonempty (PublicFiniteQuery P (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m)) := by
  classical
  let P₀ : Presentation m := ⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩
  obtain ⟨E⟩ := G.exists_exact P.field P.interaction.table read x0
  obtain ⟨N, positive, left, -, periodic, -, law, -⟩ := E.exists_periodic_laws
  let D := E.gridForm P.interaction.table read ordinary
  let character : ℕ → Fin D.bits → Bool := fun d ν => left d ((Fintype.equivFin G.Axis).symm ν)
  have momentLaw : D.MomentLaw character :=
    E.gridForm_momentLaw P.interaction.table read ordinary left law
  let rows : Fin m ≃ {x : Fin q // D.word x = 0} :=
    Equiv.ofBijective (fun i => ⟨row i, (finWord_eq_zero_iff _).mpr (word i)⟩)
      ⟨fun i j h => injective (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := onto x.1 ((finWord_eq_zero_iff _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩
  have identity : ∀ input : PlaneGraphInput, E.ι (value P input) =
      E.ι (value P₀ input) * ∏ ν, requestedSpinIsingValue E.L (D.coupling ν) input
        (fun v => character ((input.val.toGraph
          (Classical.choose input.property)).degree v) ν) := by
    intro input
    let g := input.val.toGraph (Classical.choose input.property)
    have h₀ : value P input = Grid.homSum g P.interaction.table := rfl
    have h₁ : value P₀ input = Grid.homSum g P₀.interaction.table := rfl
    rw [h₀, h₁, Grid.map_homSum, Grid.map_homSum,
      Grid.homSum_gridForm_factor D momentLaw g]
    congr 1
    exact (Grid.homSum_equiv g rows
      (fun x y : {x // D.word x = 0} => E.ι (P.interaction.table x y))).symm
  have hising := fp_isingProduct E.L D.coupling character N positive
    (fun d => funext fun ν => congrFun (periodic d) _)
  exact SymPlGH.Classification.nonempty_scaledQuery P P₀ E.L E.ι E.ι _ hising fun input => by
    rw [identity input, mul_comm]

open SymPlGH.Assembly in
/-- **Theorem 25.5, forward reduction, ordinary mode**: the problem of the
edge reduces to that of its cell `(0, 0)`. -/
theorem nonempty_zeroSheetQuery_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) (x0 : Fin q)
    (ordinary : G.IsOrdinary) :
    Nonempty (PublicFiniteQuery P (EdgeProblem.zeroSheet (.ordinary P) G).member.2) :=
  nonempty_wordZeroQuery_ordinary P G (fun _ _ => rfl) x0 ordinary
    (EdgeProblem.zeroRow (S := .ordinary P) G) (EdgeProblem.zeroRow_injective (S := .ordinary P) G)
    (EdgeProblem.zeroRow_word (S := .ordinary P) G) (EdgeProblem.zeroRow_onto (S := .ordinary P) G)

section Sorted

open SymPlGH.TwoSorted

/-- **Theorem 25.5, forward reduction, sorted mode**, for a presentation of the
complex table of a sorted edge and any enumerations of the rows and columns of
word zero: the problem of the symmetric block of the edge reduces to that of
the symmetric block of its restriction to them. -/
theorem nonempty_wordZeroQuery_sorted {l r l₀ r₀ : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) {A : Fin l → Fin r → ℂ}
    (G : GridPresentation A) (read : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (row : Fin l₀ → Fin l) (rowInjective : Function.Injective row)
    (rowWord : ∀ i, G.leftWord (row i) = fun _ => false)
    (rowOnto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x)
    (col : Fin r₀ → Fin r) (colInjective : Function.Injective col)
    (colWord : ∀ j, G.rightWord (col j) = fun _ => false)
    (colOnto : ∀ y, G.rightWord y = (fun _ => false) → ∃ j, col j = y) :
    Nonempty (PublicFiniteQuery (unmarkedPresentation F B).symmetricBlockPresentation
      (unmarkedPresentation F fun i j => B (row i) (col j)).symmetricBlockPresentation) := by
  classical
  obtain ⟨E⟩ := G.exists_exact F B read x0
  obtain ⟨N, positive, left, right, leftPeriodic, rightPeriodic, leftLaw, rightLaw⟩ :=
    E.exists_periodic_laws
  let D := E.sortedGridForm B read
  let leftCharacter : ℕ → Fin D.bits → Bool := fun d ν => left d ((Fintype.equivFin G.Axis).symm ν)
  let rightCharacter : ℕ → Fin D.bits → Bool :=
    fun d ν => right d ((Fintype.equivFin G.Axis).symm ν)
  have momentLaw : D.MomentLaw leftCharacter rightCharacter :=
    E.sortedGridForm_momentLaw B read left right leftLaw rightLaw
  let leftTable := periodicInsertionTable N positive left
  let rightTable := periodicInsertionTable N positive right
  let P := unmarkedPresentation E.L fun x y => E.ι (B x y)
  let P₀ := unmarkedPresentation E.L fun i j => E.ι (B (row i) (col j))
  let rows : Fin l₀ ≃ {x : Fin l // D.leftWord x = 0} :=
    Equiv.ofBijective (fun i => ⟨row i, (finWord_eq_zero_iff _).mpr (rowWord i)⟩)
      ⟨fun i j h => rowInjective (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := rowOnto x.1 ((finWord_eq_zero_iff _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩
  let cols : Fin r₀ ≃ {y : Fin r // D.rightWord y = 0} :=
    Equiv.ofBijective (fun j => ⟨col j, (finWord_eq_zero_iff _).mpr (colWord j)⟩)
      ⟨fun i j h => colInjective (congrArg Subtype.val h), fun y => by
        obtain ⟨j, hj⟩ := colOnto y.1 ((finWord_eq_zero_iff _).mp y.2)
        exact ⟨j, Subtype.ext hj⟩⟩
  let sites (input : PlaneInput) (ν : Fin D.bits) := input.joinVertexFunction
    (fun v => leftTable.insertionAt (input.val.leftDegree v) ν)
    (fun v => rightTable.insertionAt (input.val.rightDegree v) ν)
  have identity : ∀ input : PlaneInput, (show E.L.K from bareValue P input) =
      (show E.L.K from bareValue P₀ input) * ∏ ν, requestedSpinIsingValue E.L (D.coupling ν)
        input.toOrdinaryInput (sites input ν) := by
    intro input
    change Grid.sortedSum input (fun x y => E.ι (B x y)) =
      Grid.sortedSum input (fun i j => E.ι (B (row i) (col j))) * _
    rw [Grid.sortedSum_gridForm_factor D momentLaw input]
    congr 1
    · exact (sortedSum_equiv input rows cols
        (fun (x : {x // D.leftWord x = 0}) (y : {y // D.rightWord y = 0}) =>
          E.ι (B x y))).symm
    · refine Finset.prod_congr rfl fun ν _ => ?_
      rw [← siteInsertedIsingSum_sortedGraph]
      congr 1
      funext v
      rcases v with v | v
      · change leftCharacter ((Grid.sortedGraph input).degree (Sum.inl v)) ν = _
        rw [sortedGraph_degree_inl]
        exact (periodicInsertionTable_insertionAt N positive left leftPeriodic _ ν).symm
      · change rightCharacter ((Grid.sortedGraph input).degree (Sum.inr v)) ν = _
        rw [sortedGraph_degree_inr]
        exact (periodicInsertionTable_insertionAt N positive right rightPeriodic _ ν).symm
  have hgraph : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput :=
    PlaneInput.toOrdinaryBitized_polytime
  have hising : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding E.L.planarHomBasis) (fun input => ∏ ν,
        requestedSpinIsingValue E.L (D.coupling ν) input.toOrdinaryInput (sites input ν)) :=
    fp_fixedFieldProduct _ E.L Finset.univ _ fun ν =>
      fp_requestedSpinIsingValue_of_siteWriters _ E.L (D.coupling ν) PlaneInput.toOrdinaryInput
        (fun input => sites input ν) (hgraph.comp fp_publicPlanarHomGraphCode)
        (fp_splitSiteList leftTable rightTable ν)
  exact SymPlGH.Classification.nonempty_sortedScaledQuery (unmarkedPresentation F B)
    (unmarkedPresentation F fun i j => B (row i) (col j)) E.L E.ι E.ι _ hising fun input => by
      have h := identity input
      change Grid.sortedSum input (fun x y => E.ι (B x y)) =
        Grid.sortedSum input (fun i j => E.ι (B (row i) (col j))) * _ at h
      change E.ι (Grid.sortedSum input B) =
        _ * E.ι (Grid.sortedSum input fun i j => B (row i) (col j))
      exact (SymPlGH.Paper.map_sortedSum E.ι.toRingHom input B).trans
        (h.trans ((mul_comm _ _).trans (congrArg (fun t => _ * t)
          (SymPlGH.Paper.map_sortedSum E.ι.toRingHom input fun i j => B (row i) (col j)).symm)))

open SymPlGH.Assembly in
/-- **Theorem 25.5, forward reduction, sorted mode**: the problem of the edge
reduces to that of its cell `(0, 0)`. -/
theorem nonempty_zeroSheetQuery_sorted {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (x0 : Fin l) :
    Nonempty (PublicFiniteQuery (EdgeProblem.sorted F B).member.2
      (EdgeProblem.zeroSheet (.sorted F B) G).member.2) :=
  nonempty_wordZeroQuery_sorted F B G (fun _ _ => rfl) x0
    (EdgeProblem.zeroRow (S := .sorted F B) G) (EdgeProblem.zeroRow_injective (S := .sorted F B) G)
    (EdgeProblem.zeroRow_word (S := .sorted F B) G) (EdgeProblem.zeroRow_onto (S := .sorted F B) G)
    (EdgeProblem.zeroCol (S := .sorted F B) G) (EdgeProblem.zeroCol_injective (S := .sorted F B) G)
    (EdgeProblem.zeroCol_word (S := .sorted F B) G) (EdgeProblem.zeroCol_onto (S := .sorted F B) G)

end Sorted

open SymPlGH.Assembly in
/-- **Theorem 25.5, forward reduction**, both modes: for a presentation of the
lifted edge in its mode, the problem of the edge reduces to that of its cell
`(0, 0)`. -/
theorem nonempty_zeroSheetQuery (D : EdgeProblem) (G : GridPresentation D.entry)
    (lifted : D.Lifted) (mode : D.InMode G) :
    Nonempty (PublicFiniteQuery D.member.2 (D.zeroSheet G).member.2) := by
  cases D with
  | ordinary P => exact nonempty_zeroSheetQuery_ordinary P G ⟨0, lifted.1⟩ mode
  | sorted F B => exact nonempty_zeroSheetQuery_sorted F B G ⟨0, lifted.1⟩

end SymPlGH.Structure
