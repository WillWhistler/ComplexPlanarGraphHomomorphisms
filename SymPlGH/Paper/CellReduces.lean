module

public import SymPlGH.Structure.Sheet.ReverseTheorem
public import SymPlGH.Structure.Sheet.ReverseSorted
public import SymPlGH.Structure.Sheet.WordProbeTheorem
public import SymPlGH.Problem.Public.PublicFiniteQueryAlgorithmTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cell at zero reduces to the block (Theorem 25.5)

Theorem 25.5 of the paper: the problem of the cell `(0, 0)` of a block
without magnitudes reduces to that of the block, so the problem of the cell
is in `FP` if that of the block is, and the block is `#P`-hard if the cell is.
The cell `(0, 0)` is the zero sheet of a reduced presentation of the lifted
edge (`EdgeProblem.zeroSheet`). Both consequences are proved in both modes:
the bipartite problem (sorted mode) and the problem `Pl-GH` of a symmetric
block (ordinary mode).

The reductions are the queries of the reverse direction: the matched-word
mask and the extraction of one component, followed in sorted mode by the
translation formula between the cells `(0, b)` and `(0, 0)`. Each query
carries a polynomial-time algorithm from the block to the cell.

* `fp_zeroSheet_sorted`, `cell_reduces_sorted`;
* `fp_zeroSheet_ordinary`, `cell_reduces_ordinary`;
* `cell_reduces`: both modes at once, for every lifted edge.
-/

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.SheetSelector
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Assembly (EdgeProblem)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (leftDomainEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- Two presentations over the same field with the same value function: a
polynomial-time algorithm for one is one for the other. -/
theorem hasPolynomialTimeAlgorithm_of_value_eq' {q m : ℕ} (P : Presentation q) (Q : Presentation m)
    (field : Q.field = P.field) (same : ∀ input, HEq (value Q input) (value P input))
    (fp : HasPolynomialTimeAlgorithm P) : HasPolynomialTimeAlgorithm Q := by
  obtain ⟨fQ, iQ⟩ := Q
  obtain ⟨fP, iP⟩ := P
  dsimp only at field
  subst field
  have equal : value ⟨fQ, iQ⟩ = value ⟨fQ, iP⟩ := funext fun input => eq_of_heq (same input)
  unfold SymPlGH.GHStatement.HasPolynomialTimeAlgorithm at fp ⊢
  rw [equal]
  exact fp

set_option backward.isDefEq.respectTransparency false in
/-- The translation formula, read for algorithms: a polynomial-time algorithm
for the block on the rows of word `0` and the columns of word `b` gives one
for the block on the rows and columns of word `0`. -/
theorem fp_translatedBlock (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (readA : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (b : G.Axis → Bool) {m n0 nb : ℕ} (rows : Fin m ≃ {x // G.leftWord x = fun _ => false})
    (cols0 : Fin n0 ≃ {y // G.rightWord y = fun _ => false})
    (colsb : Fin nb ≃ {y // G.rightWord y = b})
    (fp : HasPolynomialTimeAlgorithm
      (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation) :
    HasPolynomialTimeAlgorithm
      (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation := by
  obtain ⟨E⟩ := G.exists_exact F B readA x0
  obtain ⟨N, Npos, -, right, -, rp, -, rl⟩ := E.exists_periodic_laws
  let ι := E.ι
  let κ : E.L.K := ∏ j, if b j then E.axis j else 1
  have axisne (j : G.Axis) : E.axis j ≠ 0 := by
    intro h
    apply G.axis_ne_zero j
    rw [← E.axis_read j, h, map_zero]
  have κne : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact axisne j
    · exact one_ne_zero
  let ε (d : ℕ) : E.L.K := exactSign (right d) b
  let eq := Fintype.equivFin G.Core
  let core' (a c : Fin (Fintype.card G.Core)) : E.L.K := E.core (eq.symm a) (eq.symm c)
  let P00 := unmarkedPresentation E.L fun i j => ι (B (rows i).val (cols0 j).val)
  let P0b := unmarkedPresentation E.L fun i j => ι (B (rows i).val (colsb j).val)
  have entry0b : (fun i j => ι (B (rows i).val (colsb j).val)) = fun i j =>
      E.scale * κ * E.leftPhase (rows i).val * E.rightPhase (colsb j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (colsb j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (colsb j).property]
    simp only [core', Equiv.symm_apply_apply, κ]
    have word : (∏ k, if false = b k then (1 : E.L.K) else E.axis k) =
        ∏ k, if b k then E.axis k else 1 :=
      Finset.prod_congr rfl fun k _ => by cases b k <;> simp
    rw [word]
    ring
  have entry00 : (fun i j => ι (B (rows i).val (cols0 j).val)) = fun i j =>
      E.scale * E.leftPhase (rows i).val * E.rightPhase (cols0 j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (cols0 j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (cols0 j).property]
    simp only [core', Equiv.symm_apply_apply, ↓reduceIte, Finset.prod_const_one, mul_one]
  have identity (input : PlaneInput) : (show E.L.K from bareValue P0b input) =
      leftDegreeProduct (fun d => κ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P00 input) := by
    change Grid.sortedSum input (fun i j => ι (B (rows i).val (colsb j).val)) = _ *
      Grid.sortedSum input (fun i j => ι (B (rows i).val (cols0 j).val))
    rw [entry0b, entry00]
    refine sortedSum_translate input (fun i => eq (G.leftCore (rows i).val))
      (fun j => eq (G.rightCore (cols0 j).val)) (fun j => eq (G.rightCore (colsb j).val))
      (fun i => E.leftPhase (rows i).val) (fun j => E.rightPhase (cols0 j).val)
      (fun j => E.rightPhase (colsb j).val) E.scale κ core' ε fun a d => ?_
    have label (y : Fin r) : eq (G.rightCore y) = a ↔ G.rightCore y = eq.symm a :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp only [label]
    rw [sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase b colsb,
      sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase _ cols0, rl d, mul_comm]
  have hvalue (input : PlaneInput) : (show E.L.K from bareValue P00 input) =
      leftDegreeProduct (fun d => κ⁻¹ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P0b input) := by
    rw [identity]
    have left : leftDegreeProduct (fun d => κ⁻¹ ^ d) input *
        leftDegreeProduct (fun d => κ ^ d) input = 1 := by
      unfold leftDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ => by
        show κ⁻¹ ^ _ * κ ^ _ = 1
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ κne)]
    have rightSq : rightDegreeProduct ε input * rightDegreeProduct ε input = 1 := by
      unfold rightDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ => exactSign_mul_self _ _
    linear_combination (-((show E.L.K from bareValue P00 input) * rightDegreeProduct ε input *
      rightDegreeProduct ε input)) * left - (show E.L.K from bareValue P00 input) * rightSq
  have hs : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) (fun d => κ⁻¹ ^ d) :=
    (residueProfileScalar_polytime E.L.planarHomBasis 1 Nat.one_pos (fun _ : Fin 1 => κ⁻¹)
      (fun _ _ => 1)).congr fun d => by
        simp [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor]
  have hu : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) ε :=
    (residueProfileScalar_polytime E.L.planarHomBasis N Npos (fun _ : Fin 1 => (1 : E.L.K))
      (fun r _ => exactSign (right r.val) b)).congr fun d => by
        simp only [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor,
          Finset.univ_unique, Finset.sum_singleton, one_pow, mul_one, ε]
        rw [← rp d]
  let query := twoShoreDegreeFactorFiniteQuery E.L _ _ hs hu (bareValue P00) (bareValue P0b) hvalue
  let pub : PublicFiniteQuery P00.symmetricBlockPresentation P0b.symmetricBlockPresentation :=
    ((publicBlockForwardFiniteQuery P0b).comp (query.comp (publicBlockReverseFiniteQuery P00))).recodeValues
      (ghPublicAnswerReader E.L) (ghFieldAnswerToPublic E.L)
      (ghPublicAnswerReader_run E.L) (ghFieldAnswerToPublic_run E.L)
  have fpL := Presentation.mapField_hasPolynomialTimeAlgorithm _ E.L ι fp
  rw [symmetricBlockPresentation_mapField] at fpL
  have fpL' := hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ pub fpL
  apply Presentation.hasPolynomialTimeAlgorithm_of_mapField _ E.L ι
  rw [symmetricBlockPresentation_mapField]
  exact fpL'

set_option backward.isDefEq.respectTransparency false in
/-- With no word axes, polynomial time passes from the edge to its zero sheet. -/
theorem fp_zeroSheet_sorted_noAxis (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (empty : IsEmpty G.Axis)
    (fp : HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) :
    HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.sorted F B) G).member.2 := by
  let S : EdgeProblem := .sorted F B
  have leftAll (x : Fin l) : G.leftWord x = fun _ => false := funext fun j => empty.elim j
  have rightAll (y : Fin r) : G.rightWord y = fun _ => false := funext fun j => empty.elim j
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ Fin l :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv leftAll)
  let cols : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ Fin r :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv rightAll)
  let Q := (unmarkedPresentation F fun i j =>
    B (EdgeProblem.zeroRow (S := S) G i) (EdgeProblem.zeroCol (S := S) G j)).symmetricBlockPresentation
  let P := (unmarkedPresentation F B).symmetricBlockPresentation
  let rename := finSumFinEquiv.symm.trans ((rows.sumCongr cols).trans finSumFinEquiv)
  have table (i j : Fin (EdgeProblem.zeroRowCount (S := S) G + EdgeProblem.zeroColCount (S := S) G)) :
      Q.field.intoQbar (Q.interaction.table i j) =
        P.field.intoQbar (P.interaction.table (rename i) (rename j)) := by
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective j
    change F.intoQbar (symmetricBlock _ (finSumFinEquiv u) (finSumFinEquiv v)) =
      F.intoQbar (symmetricBlock B (rename (finSumFinEquiv u)) (rename (finSumFinEquiv v)))
    simp only [rename, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, symmetricBlock,
        Equiv.symm_apply_apply, map_zero] <;> rfl
  obtain ⟨query⟩ := Presentation.nonempty_fieldRelabelFiniteQuery Q P rename table
  exact hasPolynomialTimeAlgorithm_of_publicFiniteQuery Q P query fp


set_option backward.isDefEq.respectTransparency false in
/-- Sorted mode: polynomial time passes from a lifted edge to the zero sheet of
a reduced presentation. -/
theorem fp_zeroSheet_sorted (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced)
    (fp : HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) :
    HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.sorted F B) G).member.2 := by
  let S : EdgeProblem := .sorted F B
  by_cases empty : IsEmpty G.Axis
  · exact fp_zeroSheet_sorted_noAxis F B G empty fp
  obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
  obtain ⟨hl, hr, live, rowUniform, colUniform, -⟩ := lifted
  let x0 : Fin l := ⟨0, hl⟩
  let y0 : Fin r := ⟨0, hr⟩
  have zeroFree (i : Fin l) (j : Fin r) : B i j ≠ 0 := fun h =>
    live i j (by simp [EdgeProblem.entry, h])
  have left_fibre := leftFibre_card G rowUniform x0
  have rightFibre := rightFibre_card G colUniform y0
  have tLpos : rowClassSize (EdgeProblem.entry S) x0 ≠ 0 := by
    rw [← left_fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have tRpos : rowClassSize (transposeTable (EdgeProblem.entry S)) y0 ≠ 0 := by
    rw [← rightFibre (G.rightCore y0) (G.rightWord y0)]
    exact (Finset.card_pos.mpr ⟨y0, by simp⟩).ne'
  have large : 1 < Fintype.card (crossDomains l r 0) := by
    rw [Fintype.card_congr (leftDomainEquiv l r).symm, Fintype.card_fin]
    obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
    obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x0) (fun _ => true)
    have ne : x ≠ x' := by
      intro e
      have := congrFun (hx.symm.trans ((congrArg G.leftWord e).trans hx')) j0
      exact Bool.false_ne_true this
    have hxl : (x : ℕ) < l := x.isLt
    have hxl' : (x' : ℕ) < l := x'.isLt
    by_contra small
    exact ne (Fin.ext (by omega))
  obtain ⟨b, dist, hdist, member⟩ := exists_crossProbe F B G (fun _ _ => rfl) reduced hl _ _
    left_fibre rightFibre tLpos tRpos
  obtain ⟨E, block, read, ⟨masked⟩⟩ := exists_paidCrossMask F B large dist member
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ {x // G.leftWord x = fun _ => false} :=
    (Fintype.equivFin _).symm
  let cols0 : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ {y // G.rightWord y = fun _ => false} :=
    (Fintype.equivFin _).symm
  let colsb : Fin (Fintype.card {y // G.rightWord y = b}) ≃ {y // G.rightWord y = b} :=
    (Fintype.equivFin _).symm
  obtain ⟨component⟩ := nonempty_matchedBlockQuery F B G x0 zeroFree b dist hdist E block read
    rows colsb
  have fpMasked := hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ masked fp
  have fpb := hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ component fpMasked
  exact fp_translatedBlock F B G (fun _ _ => rfl) x0 b rows cols0 colsb fpb

/-- Ordinary mode, from a word probe: polynomial time passes from the edge to
its restriction to the colours of word zero. -/
theorem fp_wordZero_ordinary_of_probe {q m : ℕ} (P : Presentation q)
    {A : Fin q → Fin q → ℂ} (G : GridPresentation A)
    (live : ∀ i j, P.interaction.table i j ≠ 0) (row : Fin m → Fin q)
    (injective : Function.Injective row) (word : ∀ i, G.leftWord (row i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x) (i0 : Fin m)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1) (distance : Fin q → Fin q → ℕ)
    (zero : ∀ i j, distance i j = 0 ↔ G.leftWord i = G.leftWord j)
    (member : (fun ij : Fin q × Fin q => ((base ^ distance ij.1 ij.2 : ℚ) : ℂ)) ∈
      P.binaryGraphClosure)
    (fp : HasPolynomialTimeAlgorithm P) :
    HasPolynomialTimeAlgorithm (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m) := by
  classical
  let root := row i0
  let S := sheetColours P G.leftWord root
  have mem (x : Fin q) : x ∈ S ↔ G.leftWord x = fun _ => false := by
    rw [mem_sheetColours P G.leftWord root live x, word i0]
  obtain ⟨query⟩ := nonempty_selectedSheetQuery_of_sheetProbeClosure P G.leftWord live root
    distance zero base positive active member
  have fpS := hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ query fp
  let e : Fin m ≃ Fin (Fintype.card (SubsetColour q S)) :=
    (Equiv.ofBijective (fun i => (⟨row i, (mem _).mpr (word i)⟩ : SubsetColour q S))
      ⟨fun i j h => injective (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := onto x.1 ((mem _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩).trans (subsetIndexEquiv S).symm
  have embed (i : Fin m) : subsetColourEmbedding S (e i) = row i := by
    change ((subsetIndexEquiv S) ((subsetIndexEquiv S).symm _)).val = row i
    rw [Equiv.apply_symm_apply]
    rfl
  refine hasPolynomialTimeAlgorithm_of_value_eq' (selectedSheet P G.leftWord root)
    (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m)
    rfl (fun input => (heq_of_eq ?_).symm) fpS
  let g := input.val.toGraph (Classical.choose input.property)
  change Grid.homSum g (fun a b => P.interaction.table (subsetColourEmbedding S a)
      (subsetColourEmbedding S b)) = Grid.homSum g (fun i j => P.interaction.table (row i) (row j))
  rw [← Grid.homSum_equiv g e]
  simp only [embed]

/-- **Theorem 25.5, sorted mode.** The bipartite problem of the cell `(0, 0)` of
a lifted edge with a reduced presentation reduces to that of the edge: it is in
`FP` if that of the edge is, and the edge is `#P`-hard if the cell is. -/
theorem cell_reduces_sorted (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.sorted F B) G).member.2) ∧
      (IsTuringHard (EdgeProblem.zeroSheet (.sorted F B) G).member.2 →
        IsTuringHard (EdgeProblem.sorted F B).member.2) :=
  ⟨fp_zeroSheet_sorted F B G lifted reduced, sortedZeroSheetReverse F B G lifted reduced⟩

/-- Ordinary mode: polynomial time passes from a lifted symmetric edge to the
zero sheet of a reduced ordinary presentation. -/
theorem fp_zeroSheet_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced)
    (fp : HasPolynomialTimeAlgorithm P) :
    HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.ordinary P) G).member.2 := by
  obtain ⟨base, positive, active, distance, zero, member⟩ :=
    SymPlGH.Assembly.ordinaryWordProbe P G lifted ordinary reduced
  have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
    lifted.2.2.1 i j (by simp [EdgeProblem.entry, h])
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore ⟨0, lifted.1⟩) (fun _ => false)
  obtain ⟨i0, -⟩ := EdgeProblem.zeroRow_onto (S := .ordinary P) G x hx
  exact fp_wordZero_ordinary_of_probe P G live
    (EdgeProblem.zeroRow (S := .ordinary P) G) (EdgeProblem.zeroRow_injective (S := .ordinary P) G)
    (EdgeProblem.zeroRow_word (S := .ordinary P) G) (EdgeProblem.zeroRow_onto (S := .ordinary P) G)
    i0 base positive active distance zero member fp

/-- **Theorem 25.5, ordinary mode.** For a symmetric lifted edge with a reduced
ordinary presentation, the problem `Pl-GH` of the cell `(0, 0)` reduces to that
of the edge: it is in `FP` if that of the edge is, and the edge is `#P`-hard if
the cell is. -/
theorem cell_reduces_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    (HasPolynomialTimeAlgorithm P →
        HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.ordinary P) G).member.2) ∧
      (IsTuringHard (EdgeProblem.zeroSheet (.ordinary P) G).member.2 → IsTuringHard P) :=
  ⟨fp_zeroSheet_ordinary P G lifted ordinary reduced,
    SymPlGH.Assembly.isTuringHard_of_zeroSheet_ordinary SymPlGH.Assembly.ordinaryWordProbe P G
      lifted ordinary reduced⟩

/-- **Theorem 25.5**, both modes: for a lifted edge and a reduced presentation in
its mode, the problem of the cell `(0, 0)` (the zero sheet) is in `FP` if that of
the edge is, and the edge is `#P`-hard if the cell is. -/
theorem cell_reduces (D : EdgeProblem) (G : GridPresentation D.entry) (lifted : D.Lifted)
    (mode : D.InMode G) (reduced : G.Reduced) :
    (HasPolynomialTimeAlgorithm D.member.2 → HasPolynomialTimeAlgorithm (D.zeroSheet G).member.2) ∧
      (IsTuringHard (D.zeroSheet G).member.2 → IsTuringHard D.member.2) := by
  cases D with
  | ordinary P => exact cell_reduces_ordinary P G lifted mode reduced
  | sorted F B => exact cell_reduces_sorted F B G lifted reduced

end SymPlGH.Structure
