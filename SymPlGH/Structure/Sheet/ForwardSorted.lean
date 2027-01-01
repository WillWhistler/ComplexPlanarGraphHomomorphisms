module

public import SymPlGH.Structure.Sheet.Forward
public import SymPlGH.Problem.OneClassIsingGrid
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardEvaluator

/-!
# The forward reduction to the zero sheet, sorted mode

Corollary 4.6 and Theorem 25.5, with Theorems 22.8 and 23.3: at a presentation
of a sorted edge the bare two-sorted value is the bare value of the zero
sheet times one Ising sum per word axis, with the left character at left
vertices and the right character at right vertices. As in ordinary mode
the identity is read in an exact field `L` containing the data of the
presentation. The bare values are evaluated through the
equivalence between bare two-sorted evaluation and the public symmetric
block (`bareAlgorithm_iff_publicBlockAlgorithm`), the Ising sums on the
numbered ordinary graph of the input, and the field `L` is removed by
`Presentation.hasPolynomialTimeAlgorithm_of_mapField`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Complexity
open scoped BigOperators

/-! ## Relabelled Ising sums -/

/-- An Ising sum with insertions is invariant under relabelling the vertices
and edges of the graph. -/
theorem siteInsertedIsingSum_relabel {K : Type} [Field K] {V W E F : Type} [Fintype V]
    [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W] [DecidableEq E]
    [DecidableEq F] (G : MultiGraph V E) (H : MultiGraph W F) (σ : V ≃ W) (τ : E ≃ F)
    (src : ∀ e, H.src (τ e) = σ (G.src e)) (dst : ∀ e, H.dst (τ e) = σ (G.dst e))
    (w : K) (sites : W → Bool) :
    siteInsertedIsingSum H (fun _ => w) sites =
      siteInsertedIsingSum G (fun _ => w) (fun v => sites (σ v)) := by
  unfold siteInsertedIsingSum
  refine (Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 2))) _ _ fun a => ?_).symm
  congr 1
  · exact Fintype.prod_equiv σ _ _ fun v => by simp [Equiv.arrowCongr_apply]
  · refine Fintype.prod_equiv τ _ _ fun e => ?_
    simp [Equiv.arrowCongr_apply, src, dst]

/-- The degree of a left vertex in the typed graph is its left degree. -/
theorem sortedGraph_degree_inl (input : PlaneInput) (v : Fin input.val.leftVertices) :
    (Grid.sortedGraph input).degree (Sum.inl v) = input.val.leftDegree v := by
  classical
  unfold MultiGraph.degree GraphCode.leftDegree
  simp [Grid.sortedGraph, SymPlGH.TwoSorted.GraphCode.toGraph, Fin.ext_iff]

/-- The degree of a right vertex in the typed graph is its right degree. -/
theorem sortedGraph_degree_inr (input : PlaneInput) (v : Fin input.val.rightVertices) :
    (Grid.sortedGraph input).degree (Sum.inr v) = input.val.rightDegree v := by
  classical
  unfold MultiGraph.degree GraphCode.rightDegree
  simp [Grid.sortedGraph, SymPlGH.TwoSorted.GraphCode.toGraph, Fin.ext_iff]

/-- An Ising sum on the typed graph of a sorted input is the requested
spin-site value on its numbered ordinary graph. -/
theorem siteInsertedIsingSum_sortedGraph (L : ExactFieldPresentation) (input : PlaneInput)
    (w : L.K) (left : Fin input.val.leftVertices → Bool)
    (right : Fin input.val.rightVertices → Bool) :
    siteInsertedIsingSum (Grid.sortedGraph input) (fun _ => w) (Sum.elim left right) =
      requestedSpinIsingValue L w input.toOrdinaryInput (input.joinVertexFunction left right) := by
  classical
  unfold requestedSpinIsingValue
  rw [siteInsertedIsingSum_relabel (Grid.sortedGraph input)
    (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
    finSumFinEquiv input.val.edgeEquiv]
  · congr 1
    funext v
    simp only [PlaneInput.joinVertexFunction]
    exact congrArg (Sum.elim left right) (finSumFinEquiv.symm_apply_apply v).symm
  · intro e
    exact input.val.toOrdinaryCode_src (Classical.choose input.property) e
  · intro e
    exact input.val.toOrdinaryCode_dst (Classical.choose input.property) e

/-! ## Two-shore sums -/

/-- Sorted sums are invariant under relabelling both shores. -/
theorem sortedSum_equiv {K : Type} [Field K] {X X' Y Y' : Type} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Y'] (input : PlaneInput) (e : X ≃ X') (f : Y ≃ Y') (B : X' → Y' → K) :
    Grid.sortedSum input (fun x y => B (e x) (f y)) = Grid.sortedSum input B := by
  unfold Grid.sortedSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun σL => ?_
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) f) _ _ fun σR => rfl

/-- The symmetric block of a mapped block is the mapped symmetric block. -/
theorem symmetricBlockPresentation_mapField {l r : ℕ} (F L : ExactFieldPresentation)
    (ι : F.K →ₐ[ℚ] L.K) (B : Fin l → Fin r → F.K) :
    (unmarkedPresentation F B).symmetricBlockPresentation.mapField L ι =
      (unmarkedPresentation L (fun x y => ι (B x y))).symmetricBlockPresentation := by
  unfold SymPlGH.GHStatement.Presentation.mapField Presentation.symmetricBlockPresentation
  congr 2
  unfold SymPlGH.GHStatement.SymmetricInteraction.map
  congr 1
  funext i j
  change ι (symmetricBlock B i j) = symmetricBlock (fun x y => ι (B x y)) i j
  unfold symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- An exact bare evaluator in the fixed basis gives the official bare
algorithm. -/
theorem hasBarePolynomialTimeAlgorithm_of_fp {l r : ℕ} (P : SymPlGH.TwoSorted.Presentation l r)
    (algorithm : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding P.field.planarHomBasis) (bareValue P)) :
    HasBarePolynomialTimeAlgorithm P := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput SymPlGH.TwoSorted.publicInputBits.encode (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hinput algorithm
  simpa only [HasBarePolynomialTimeAlgorithm, PlanarCounting.Statement.HasPolynomialTimeAlgorithm,
    Function.comp_def, id_eq, BitEncoding.ofLocal, BitEncoding.toFinEncoding] using
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hfirst P.field.planar_hom_answer_writer

/-- The official bare algorithm gives an exact bare evaluator in the fixed
basis. -/
theorem fp_of_hasBarePolynomialTimeAlgorithm {l r : ℕ} (P : SymPlGH.TwoSorted.Presentation l r)
    (algorithm : HasBarePolynomialTimeAlgorithm P) :
    FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding P.field.planarHomBasis) (bareValue P) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      SymPlGH.TwoSorted.publicInputBits.encode encodePlaneInput (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hdecode algorithm
  have hsecond := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hfirst
    P.field.planar_hom_answer_reader
  obtain ⟨machine⟩ := hsecond
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have h := machine.outputsFun input
  dsimp only [Function.comp, id] at h
  simpa only [BitEncoding.ofLocal, BitEncoding.toFinEncoding] using h

/-- Periodic insertion characters as a shore insertion table. -/
def periodicInsertionTable {E : Type} [Fintype E] (N : ℕ) (positive : 0 < N)
    (character : ℕ → E → Bool) : ShoreInsertionTable (Fintype.card E) where
  period := N
  period_pos := positive
  active _ := true
  insertion r ν := character r.val ((Fintype.equivFin E).symm ν)

/-- The insertion table reads the character. -/
theorem periodicInsertionTable_insertionAt {E : Type} [Fintype E] (N : ℕ) (positive : 0 < N)
    (character : ℕ → E → Bool) (periodic : ∀ d, character d = character (d % N)) (d : ℕ)
    (ν : Fin (Fintype.card E)) :
    (periodicInsertionTable N positive character).insertionAt d ν =
      character d ((Fintype.equivFin E).symm ν) := by
  simp only [ShoreInsertionTable.insertionAt, ShoreInsertionTable.residue, periodicInsertionTable]
  rw [← periodic d]

/-- The site list of one axis of a split insertion table pair. -/
theorem fp_splitSiteList {e : ℕ} (left right : ShoreInsertionTable e) (ν : Fin e) :
    FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits) BitEncoding.bool.list
      (fun input : PlaneInput => List.ofFn (input.joinVertexFunction
        (fun v => left.insertionAt (input.val.leftDegree v) ν)
        (fun v => right.insertionAt (input.val.rightDegree v) ν))) := by
  let localSites := BitEncoding.ofLocal (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)
  have hrecode : FP localSites BitEncoding.bool.list (id : List Bool → List Bool) := by
    exact (PlanarHom.SourceListRecode.fp_recode BitEncoding.bool).transportInput
      (ea := localSites) id (fun xs => by
        change (SymPlGH.listBitEncoding BitEncoding.bool.toFinEncoding).encode xs =
          (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding).encode xs
        simpa only [List.map_id] using
          (SymPlGH.listBitEncoding_encode_map_of_encode_eq BitEncoding.bool.toFinEncoding
            SymPlGH.boolBitEncoding id (fun _ => rfl) xs).symm)
  have h := (FP.ofLocalProgram (splitSiteListProgram left right ν)).comp hrecode
  exact h.congr (fun input => by
    simp only [Function.comp_apply, id_eq, splitSiteListProgram_run,
      input.ofFn_joinVertexFunction, splitInsertionSites])

/-! ## Sorted mode -/

/-- **(for Corollary 4.6), forward reduction, sorted mode**, for a presentation of
the complex table of a sorted edge and any enumerations of the rows and
columns of word zero: polynomial time for the restriction of the block to
them gives polynomial time for the edge. -/
theorem hasPolynomialTimeAlgorithm_of_wordZero_sorted {l r l₀ r₀ : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) {A : Fin l → Fin r → ℂ}
    (G : GridPresentation A) (read : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (row : Fin l₀ → Fin l) (rowInjective : Function.Injective row)
    (rowWord : ∀ i, G.leftWord (row i) = fun _ => false)
    (rowOnto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x)
    (col : Fin r₀ → Fin r) (colInjective : Function.Injective col)
    (colWord : ∀ j, G.rightWord (col j) = fun _ => false)
    (colOnto : ∀ y, G.rightWord y = (fun _ => false) → ∃ j, col j = y)
    (fast : HasPolynomialTimeAlgorithm
      (unmarkedPresentation F fun i j => B (row i) (col j)).symmetricBlockPresentation) :
    HasPolynomialTimeAlgorithm (unmarkedPresentation F B).symmetricBlockPresentation := by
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
  have fast₀ : HasPolynomialTimeAlgorithm P₀.symmetricBlockPresentation := by
    have h := (unmarkedPresentation F fun i j => B (row i) (col j)).symmetricBlockPresentation
      |>.mapField_hasPolynomialTimeAlgorithm E.L E.ι fast
    rwa [symmetricBlockPresentation_mapField] at h
  have hsheet : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding E.L.planarHomBasis) (bareValue P₀) :=
    fp_of_hasBarePolynomialTimeAlgorithm P₀ ((bareAlgorithm_iff_publicBlockAlgorithm P₀).mpr fast₀)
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
  have hbare : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding E.L.planarHomBasis) (bareValue P) :=
    ((hsheet.pair hising).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication E.L.planarHomBasis)).congr
      fun input => (identity input).symm
  have extended : HasPolynomialTimeAlgorithm P.symmetricBlockPresentation :=
    (bareAlgorithm_iff_publicBlockAlgorithm P).mp (hasBarePolynomialTimeAlgorithm_of_fp P hbare)
  rw [← symmetricBlockPresentation_mapField F E.L E.ι B] at extended
  exact (unmarkedPresentation F B).symmetricBlockPresentation.hasPolynomialTimeAlgorithm_of_mapField
    E.L E.ι extended

open SymPlGH.Assembly in
/-- **(for Corollary 4.6), forward reduction, sorted mode**, on the zero sheet. -/
theorem hasPolynomialTimeAlgorithm_of_zeroSheet_sorted {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (x0 : Fin l)
    (fast : HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.sorted F B) G).member.2) :
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 :=
  hasPolynomialTimeAlgorithm_of_wordZero_sorted F B G (fun _ _ => rfl) x0
    (EdgeProblem.zeroRow (S := .sorted F B) G) (EdgeProblem.zeroRow_injective (S := .sorted F B) G)
    (EdgeProblem.zeroRow_word (S := .sorted F B) G) (EdgeProblem.zeroRow_onto (S := .sorted F B) G)
    (EdgeProblem.zeroCol (S := .sorted F B) G) (EdgeProblem.zeroCol_injective (S := .sorted F B) G)
    (EdgeProblem.zeroCol_word (S := .sorted F B) G) (EdgeProblem.zeroCol_onto (S := .sorted F B) G)
    fast

end SymPlGH.Structure
