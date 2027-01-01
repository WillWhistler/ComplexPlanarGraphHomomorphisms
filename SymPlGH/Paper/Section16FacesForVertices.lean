module

public import SymPlGH.Evaluation.Parity.EvenValue
public import SymPlGH.Paper.FiniteTypeBothWays
public import SymPlGH.Problem.SelectorEvenAlgorithm

/-!
# Faces for vertices (Lemma 16.7)

Lemma 16.7 of the paper: let the moments of `D` vanish at odd degrees, let `H`
have a torsion dual `Λ`, and let `B(x, α) = θ_x² Λ(a_x, α)`. Then the value of a
planar graph for `D` is computed in polynomial time from the value of `B` on
the face instance of a drawing of it; so `Pl-GH(D)` is in `FP` if the bipartite
problem of `B` is, and the bipartite problem of `B` is `#P`-hard if `Pl-GH(D)`
is. Finite type is not assumed.

The reduction is a finite-query reduction from `D` to the bipartite problem of
`B` (`facesQuery`): the field change, the scale, the routing of the graphs with
even degrees (a graph with an odd degree has value zero), the face query on
the inputs with one mark per vertex (`faceRecovery'`), the leaf query
(`leafQuery_reduction`) and the forward query from the bare block to the
symmetric block. A torsion dual supplies what finite type supplied in the
evaluation route: the commuting slices of the projecting half (`halfOfDual`)
and the roots of unity among the ratios of the block (`momentBlock_ratios'`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Bridge
open PlanarHom.Complexity (FP)
open scoped BigOperators Classical

section Leaf

variable {fld : ExactFieldPresentation} {q n W : ℕ} (cls : Fin q → Fin n) (φ : Fin q → fld.K)
  (Λ : Fin n → Fin n → fld.K) (ρ t : fld.K)

theorem ofFn_castLabels' {A B : Type*} (labels : List A) {size : ℕ}
    (correct : labels.length = size) (f : A → B) :
    List.ofFn (fun i : Fin size => f (labels.get (Fin.cast correct.symm i))) = labels.map f := by
  subst size
  exact List.ofFn_getElem_eq_map labels f

/-- The value encoding of a field. -/
abbrev VB' (fld : ExactFieldPresentation) := valueBitEncoding fld.toValueCodecPresentation

/-- **The leaf adjustment as a finite-query reduction**: the class-level block
on inputs with one mark per vertex reduces to the bare physical sorted edge. -/
theorem leafQuery_reduction (hW : 0 < W) (hφ : ∀ x, φ x ^ W = 1) (hρ : ∀ i, ∑ α, Λ i α = ρ)
    (ht : ∀ i, classMoment cls φ i 0 = t) (hρ0 : ρ ≠ 0) (ht0 : t ≠ 0) (hn0 : (n : fld.K) ≠ 0)
    (hq0 : (q : fld.K) ≠ 0)
    :
    Nonempty (StructuredFiniteQuery (singleMarkBits (classBlock cls φ Λ W)) publicInputBits
      (VB' fld) (VB' fld)
      (fun y : SingleMarkInput (classBlock cls φ Λ W) => fieldedValue (classBlock cls φ Λ W) y.val)
      (bareValue (physicalPresentation cls φ Λ))) := by
  let Q := classBlock cls φ Λ W
  let R := freeResiduePalette (paddedBlock cls φ Λ W)
  obtain ⟨lab, labRun⟩ := exists_periodicMacroLabelsProgram W 1 hW Nat.one_pos R
  let pad : Program (SingleMarkInput Q) (SingleResidueInput R) (singleMarkBits Q) (singleResidueBits R) :=
    ((padInputProgram Q).restrictInput (predicate := SingleMark Q)).certifyOutput (fun y => by
      change R.SingleLaw ((padInputProgram Q).run y.val)
      rw [padInputProgram_run]
      exact padInput_singleLaw Q y.val (atMostOneMark_of_singleMark cls φ Λ y))
  let labels := lab.comp pad
  have labelsRun (y : SingleMarkInput Q) :
      labels.run y = leafLabels cls φ Λ hW y.val (atMostOneMark_of_singleMark cls φ Λ y) := by
    change lab.run (pad.run y) = _
    rw [labRun]
    congr 1
    apply Subtype.ext
    exact padInputProgram_run Q y.val
  let a := (slots cls φ Λ W).leftFields.length
  let b := (slots cls φ Λ W).rightFields.length
  let graph := (LabelledMacroPlaneInput.variableQueryProgram
    (fun i => (leftLeaf cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) i).code)
    (fun i => (rightRoot cls φ Λ (rightLabels := b) i).code)
    (fun i => (leftLeaf cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) i).plane)
    (fun i => (rightRoot cls φ Λ (rightLabels := b) i).plane)).comp labels
  let leftBits := listBitEncoding (finBitEncoding a)
  let rightBits := listBitEncoding (finBitEncoding b)
  let select := (projectSecond publicInputBits (prodBitEncoding leftBits rightBits)).restrictInput
    (predicate := fun p => p.2.1.length = p.1.val.leftVertices ∧ p.2.2.length = p.1.val.rightVertices)
  let leftInv := (FramedPendantMacroTables.inverseScalarList fld (slotFactor cls φ Λ ρ t)).comp (projectFirst leftBits rightBits)
  let rightInv := (FramedPendantMacroTables.inverseScalarList fld (rootFactor cls φ Λ (q := q))).comp (projectSecond leftBits rightBits)
  let factors := ((appendFramedList (VB' fld)).comp (leftInv.fanout rightInv)).comp select
  let source := projectFirst (singleMarkBits Q) (VB' fld)
  let answer := projectSecond (singleMarkBits Q) (VB' fld)
  let entries := (appendSingletonFramedList (VB' fld)).comp ((factors.comp (labels.comp source)).fanout answer)
  let recover := (bitizedFieldListProductProgram fld.toValueCodecPresentation).comp entries
  let reduction : ProgramRecovery (singleMarkBits Q) publicInputBits (VB' fld) (VB' fld)
      (fun y : SingleMarkInput Q => fieldedValue Q y.val) (bareValue (physicalPresentation cls φ Λ)) :=
    { transformProgram := graph
      recoverProgram := recover
      correct := fun y => by
        have hy := atMostOneMark_of_singleMark cls φ Λ y
        set input := leafLabels cls φ Λ hW y.val hy
        have hg : graph.run y = leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) input := by
          simp only [graph, Program.comp_run, labelsRun]
          rfl
        simp only [recover, entries, source, answer, Program.comp_run, Program.fanout_run,
          bitizedFieldListProductProgram_run, projectSecond_run]
        rw [hg]
        set z : fld.toValueCodecPresentation.K := bareValue (physicalPresentation cls φ Λ)
          (leafQuery cls φ Λ (slotLeaves cls φ Λ) (slotLeaves_le cls φ Λ hW) input) with hz
        have h1 : (factors.comp (labels.comp (projectFirst (singleMarkBits Q) (VB' fld)))).run (y, z) =
            factors.run input := by
          change factors.run (labels.run y) = _
          rw [labelsRun]
        rw [h1]
        have h2 : ((appendSingletonFramedList (VB' fld)).run (factors.run input, z)).prod =
            (factors.run input).prod * z := by
          change (factors.run input ++ [z]).prod = _
          rw [List.prod_append, List.prod_singleton]
        rw [h2, hz, leafQuery_value cls φ Λ ρ t hW hφ hρ ht y.val hy]
        have hf : factors.run input =
            input.val.2.1.map (fun i => (slotFactor cls φ Λ ρ t i)⁻¹) ++
              input.val.2.2.map (fun i => (rootFactor cls φ Λ (q := q) i)⁻¹) := by
          change (FramedPendantMacroTables.inverseScalarList fld _).run input.val.2.1 ++ (FramedPendantMacroTables.inverseScalarList fld _).run input.val.2.2 = _
          rw [FramedPendantMacroTables.inverseScalarList_run, FramedPendantMacroTables.inverseScalarList_run]
        have hl : (input.val.2.1.map (fun i => (slotFactor cls φ Λ ρ t i)⁻¹)).prod =
            (∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v))⁻¹ := by
          rw [← ofFn_castLabels' _ input.property.1, List.prod_ofFn, Finset.prod_inv_distrib]
          rfl
        have hr : (input.val.2.2.map (fun i => (rootFactor cls φ Λ (q := q) i)⁻¹)).prod =
            (∏ w, rootFactor cls φ Λ (q := q) (LabelledMacroPlaneInput.rightLabel input w))⁻¹ := by
          rw [← ofFn_castLabels' _ input.property.2, List.prod_ofFn, Finset.prod_inv_distrib]
          rfl
        rw [hf]
        have lfac (i : Fin a) : slotFactor cls φ Λ ρ t i ≠ 0 := by
          unfold slotFactor
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hρ0) (pow_ne_zero _ hn0)) ?_
          split_ifs
          · exact one_ne_zero
          · exact ht0
        have A : (∏ v, slotFactor cls φ Λ ρ t (LabelledMacroPlaneInput.leftLabel input v)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun v _ => lfac _
        have B : (∏ w, rootFactor cls φ Λ (q := q) (LabelledMacroPlaneInput.rightLabel input w)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ hq0
        have hfinal : ∀ (L R : List fld.K) (A B V : fld.K), L.prod = A⁻¹ → R.prod = B⁻¹ → A ≠ 0 →
            B ≠ 0 → (L ++ R).prod * (A * B * V) = V := by
          intro L R A B V hL hR hA hB
          rw [List.prod_append, hL, hR]
          field_simp
        exact hfinal _ _ _ _ _ hl hr A B }
  exact ⟨reduction.toStructuredFiniteQuery 0⟩

end Leaf

section Dual

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.ConjugateInterpolation PlanarHom.Complexity
open SymPlGH.FiniteType
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {F : ExactFieldPresentation}
  {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}

/-- The projecting half of the factor, from a unitary matrix in the triangle
law with it: the slices commute (Lemma 16.4), so no finite type is used. -/
def halfOfDual (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G) :
    ProjectingHalf L.order where
  H := (triangleDataOfLift L hdiag).H
  scale := (triangleDataOfLift L hdiag).scale
  order_ge_two := h2
  scale_sq := (triangleDataOfLift L hdiag).scale_sq
  scale_real := (triangleDataOfLift L hdiag).scale_real
  symmetric := (triangleDataOfLift L hdiag).symmetric
  diagonal_one := (triangleDataOfLift L hdiag).diagonal_one
  row_hadamard := (triangleDataOfLift L hdiag).row_hadamard
  entry_unit := (triangleDataOfLift L hdiag).entry_unit
  slices_commute a b := (triangleDataOfLift L hdiag).slices_commute_of_triangleLaw G hGu tri a b

namespace EvenField

variable (X : EvenField P L F Λ) (hdiag : ∀ a, L.core a a = 1)

/-- **The ratios of the block are roots of unity** at a torsion dual. -/
theorem momentBlock_ratios'
    (htors : ∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1) :
    SymPlGH.HasTorsionRatios (fun a : Fin L.order × Fin L.order => (X.momentBlock hdiag).block a.1 a.2) := by
  intro i j _ hj
  obtain ⟨k, hk, hpow⟩ := htors i.1 i.2 j.1 j.2
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
  change (X.block i.1 i.2 / X.block j.1 j.2) ^ k = (1 : X.E.K)
  apply X.E.complexEmbedding.injective
  rw [map_pow, map_div₀, X.readBlock, X.readBlock, map_one, hpow]

variable (h2 : 2 ≤ L.order) (G : Matrix (Fin L.order) (Fin L.order) ℂ)
  (hΛ : Λ = (Real.sqrt L.order : ℂ) • G) (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G)

theorem readHalf' :
    Matrix.map ((X.twinDatum hdiag).quotient.table : Matrix (Fin L.order) (Fin L.order) X.unscaled.field.K)
      X.unscaled.field.complexEmbedding = (halfOfDual L hdiag h2 G hGu tri).H := by
  ext a b
  exact X.readCore a b

include hΛ in
theorem readBlockScale' :
    Matrix.map (X.momentBlock hdiag).block (X.momentBlock hdiag).field.complexEmbedding =
      (halfOfDual L hdiag h2 G hGu tri).scale • G := by
  ext a b
  change X.E.complexEmbedding (X.block a b) = ((Real.sqrt L.order : ℂ) • G) a b
  rw [← hΛ]
  exact X.readBlock a b

variable (period : ℕ) (factor : (X.momentBlock hdiag).field.Kˣ)
  (bundle : Matrix.map (X.momentBlock hdiag).block X.conj = (factor : (X.momentBlock hdiag).field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature (X.momentBlock hdiag).block (fun _ => 1))

include hΛ hGu tri bundle in
/-- **The paid face reduction on single-mark inputs**, at a dual. -/
def faceRecovery' :
    ProgramRecovery evenGHBits.toFinEncoding (singleMarkBits (X.momentBlock hdiag))
      (valueBitEncoding X.unscaled.field.toValueCodecPresentation)
      (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding
      (fun x => evenPlainValue (X.twinDatum hdiag).quotient.table
        (X.momentBlock hdiag).leftFields.get (fun _ => 1) (X.degreeWriter hdiag x))
      (fun y => fieldedValue (X.momentBlock hdiag) y.val) :=
  reverseFaceRecoveryOfPayment (X.momentBlock hdiag) (halfOfDual L hdiag h2 G hGu tri) X.conj
    (X.momentBlock hdiag).field.complexEmbedding factor
    ((reverseFaceMomentEmitter false).comp (X.degreeWriterProgram hdiag))
    (X.faceQueryProgram hdiag period) (fun x =>
      reverse_face_moment_payment (X.momentBlock hdiag) (X.twinDatum hdiag).quotient.table
        X.conj (halfOfDual L hdiag h2 G hGu tri) G (X.momentBlock hdiag).field.complexEmbedding
        X.readConj (readHalf' X hdiag h2 G hGu tri) tri hGu (readBlockScale' X hdiag h2 G hΛ hGu tri)
        period factor bundle false ((X.degreeWriterProgram hdiag).run x) ⟨0, by omega⟩)

end EvenField

end Dual

section Assembly

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.ConjugateInterpolation PlanarHom.Complexity
open SymPlGH.FiniteType SymPlGH.Paper.StarTriangle
open scoped Matrix

set_option maxHeartbeats 1000000 in
/-- **Lemma 16.7 as a reduction** (faces for vertices). Let the moments of the
ordinary sheet `D` vanish at odd degrees, let its factor have order at least
two and unit diagonal, let `Λ` be a torsion dual of the factor and let `B` be an
exact presentation of `B(x, α) = θ_x² Λ(a_x, α)`. Then the value of `D` on a
planar graph is computed by a finite-query reduction to the bipartite problem
of `B`. Finite type is not assumed. -/
theorem facesQuery {q : ℕ} (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order) (hodd : OddMomentsVanish L) (Λ : Matrix (Fin L.order) (Fin L.order) ℂ)
    (hΛd : IsDual L.core Λ) (htors : ∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1)
    (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    Nonempty (PublicFiniteQuery P (EdgeProblem.sorted F B).member.2) := by
  let G : Matrix (Fin L.order) (Fin L.order) ℂ := (rootOrder L.order)⁻¹ • Λ
  have hΛ : Λ = (Real.sqrt L.order : ℂ) • G := SymPlGH.Paper.FiniteTypeBothWays.dual_eq_smul L Λ
  have hGu : Gᴴ * G = 1 := hΛd.1.unitary L.order_pos
  have tri : TriangleLaw L.core G := hΛd.1.triangleLaw L.order_pos
  have hcol : ∀ r, ∑ c, G c r = 1 := hΛd.colSum_one L.order_pos
  obtain ⟨X⟩ := exists_evenField P L F Λ B hB
  have := X.E.charZero
  let cls := L.rowClass
  let φ : Fin q → X.E.K := fun x => X.phase x ^ 2
  let W := EvenField.momentPeriod L
  have hW : 0 < W := EvenField.momentPeriod_pos L
  have hPb : unmarkedPresentation X.E (fun x α => X.ιF (B x α)) = physicalPresentation cls φ X.block := by
    unfold unmarkedPresentation physicalPresentation
    congr 1
    funext x α
    apply X.E.complexEmbedding.injective
    simp only [map_mul, map_pow, X.readF, hB, X.readPhase, X.readBlock, φ, cls]
  have hφ (x : Fin q) : φ x ^ W = 1 := by
    have := X.amplitude_pow hdiag x
    change X.phase x ^ (2 * W) = 1 at this
    simp only [φ, ← pow_mul, this]
  have rows (i : Fin L.order) : X.E.complexEmbedding (∑ α, X.block i α) = (Real.sqrt L.order : ℂ) := by
    rw [map_sum]
    simp only [X.readBlock, hΛ, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      rowSum_of_unitary G hGu hcol i, mul_one]
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  let ρ : X.E.K := ∑ α, X.block i0 α
  have hρ (i : Fin L.order) : ∑ α, X.block i α = ρ :=
    X.E.complexEmbedding.injective (by rw [rows, rows])
  have hρ0 : ρ ≠ 0 := by
    intro h
    have := rows i0
    rw [show (∑ α, X.block i0 α) = ρ from rfl, h, map_zero] at this
    have hpos : (0 : ℝ) < Real.sqrt L.order :=
      Real.sqrt_pos.mpr (by exact_mod_cast L.order_pos)
    exact absurd (congrArg Complex.re this.symm) (by simp [hpos.ne'])
  let t : X.E.K := (L.rowSize : X.E.K)
  have ht (i : Fin L.order) : classMoment cls φ i 0 = t := by
    simp only [classMoment, pow_zero, Finset.sum_boole, t]
    rw [← L.row_card i, Fintype.card_subtype]
  have ht0 : t ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hn0 : (L.order : X.E.K) ≠ 0 := Nat.cast_ne_zero.mpr L.order_pos.ne'
  have hq0 : (q : X.E.K) ≠ 0 := Nat.cast_ne_zero.mpr (EvenField.q_pos L h2).ne'
  -- h: the symmetric block over `E` from the sorted edge over `F`
  let S := (unmarkedPresentation F B).symmetricBlockPresentation
  let phys := physicalPresentation cls φ X.block
  have qh0 : PublicFiniteQuery (S.mapField X.E X.ιF) S :=
    Presentation.mapFieldToOriginalFiniteQuery S X.E X.ιF
  have eS : S.mapField X.E X.ιF = phys.symmetricBlockPresentation := by
    rw [SymPlGH.Structure.symmetricBlockPresentation_mapField, hPb]
  have qh1 : PublicFiniteQuery phys.symmetricBlockPresentation S := eS ▸ qh0
  let qh := qh1.recodeValues (ghFieldAnswerToPublic X.E) (Program.identity _)
    (fun _ => rfl) (fun _ => rfl)
  -- g: the bare block from the symmetric block
  let qg := publicBlockForwardFiniteQuery phys
  -- f: the class-level block from the bare block
  obtain ⟨qf0⟩ := leafQuery_reduction cls φ X.block ρ t hW hφ hρ ht hρ0 ht0 hn0 hq0
  have transport : ∀ Q : SymPlGH.TwoSorted.Presentation L.order L.order,
      Q = classBlock cls φ X.block W →
      StructuredFiniteQuery (singleMarkBits Q) SymPlGH.TwoSorted.publicInputBits
        (VB' Q.field) (VB' X.E)
        (fun y : SingleMarkInput Q => fieldedValue Q y.val) (bareValue phys) := by
    intro Q hQ
    subst hQ
    exact qf0
  let qf := transport _ (X.momentBlock_eq hdiag)
  -- e: the even moment problem from the class-level block
  obtain ⟨period, factor, -, -, -, bundle⟩ :=
    exists_conjugateBundle_of_blockRatios (X.momentBlock hdiag) (halfOfDual L hdiag h2 G hGu tri) G
      X.conj X.readConj tri hGu (X.readBlockScale' hdiag h2 G hΛ hGu tri)
      (X.momentBlock_ratios' hdiag htors) i0
  let qe := ((X.faceRecovery' hdiag h2 G hΛ hGu tri period factor bundle).toStructuredFiniteQuery 0).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader X.unscaled.field) (SymPlGH.GHStatement.ghPublicAnswerReader X.E)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run X.unscaled.field)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run X.E)
  -- d: routing the graphs with even degrees
  let evenFn := fun x : EvenPlaneInput => evenPlainValue (X.twinDatum hdiag).quotient.table
    (X.momentBlock hdiag).leftFields.get (fun _ => 1) (X.degreeWriter hdiag x)
  let route := fp_routedEvenInput.toLocalProgram evenGHBits.toFinEncoding
    (by intro b; unfold evenGHBits; rfl)
  let qd : StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding evenGHBits.toFinEncoding
      (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding
      (fun x => evenFn (routedEvenInput x)) evenFn :=
    ProgramRecovery.toStructuredFiniteQuery
      { transformProgram := route
        recoverProgram := projectSecond SymPlGH.GHStatement.publicInputBits.toFinEncoding
          (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding
        correct := fun x => by
          simp only [route, projectSecond_run]
          exact congrArg evenFn (PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ x) } 0
  -- c: the unscaled edge from the routed even moment problem
  have parity : FP SymPlGH.GHStatement.publicInputBits BitEncoding.bool
      (fun x : PlaneGraphInput => decide (GraphCode.evenDegreeTest x.val = true)) :=
    fp_evenDegreeTest.congr (fun x => by cases GraphCode.evenDegreeTest x.val <;> simp)
  let ind : PlaneGraphInput → X.unscaled.field.K := fun x => if GraphCode.evenDegreeTest x.val = true then 1 else 0
  have hind : FP SymPlGH.GHStatement.publicInputBits (numberFieldEncoding X.unscaled.field.planarHomBasis) ind :=
    parity.ite (fp_const _ _ 1) (fp_const _ _ 0)
  have hvalue : ∀ x, SymPlGH.GHStatement.value X.unscaled x =
      if ind x = 0 then 0 else ind x / ind x * evenFn (routedEvenInput x) := by
    intro x
    by_cases pass : GraphCode.evenDegreeTest x.val = true
    · simp only [ind, ite_eq_left pass, one_ne_zero, ↓reduceIte, div_self one_ne_zero, one_mul]
      symm
      simpa only [evenFn, routedEvenInput, dite_eq_left pass] using
        projectingTwinEvenMomentInput_value (X.twinDatum hdiag) X.block (EvenField.momentPeriod_pos L)
          (X.amplitude_pow hdiag) (routedEvenInput x)
    · simp only [ind, ite_eq_right pass, ↓reduceIte]
      exact X.value_zero_of_odd hdiag hodd x pass
  let qc := zeroAwareScalarStructuredFiniteQuery X.unscaled.field ind ind hind hind
    (SymPlGH.GHStatement.value X.unscaled) (fun x => evenFn (routedEvenInput x)) hvalue
  -- b: the scaled edge from the unscaled edge
  let sc : X.unscaled.field.K := X.scale h2
  have hpow : FP SymPlGH.GHStatement.publicInputBits (numberFieldEncoding X.unscaled.field.planarHomBasis)
      (fun x : PlaneGraphInput => sc ^ x.val.edges.length) :=
    fp_publicEdgeCount.comp (PlanarHom.FixedPowerMachines.fp_power X.unscaled.field.planarHomBasis sc)
  have hscale : ∀ x, SymPlGH.GHStatement.value (X.unscaled.edgeScale sc) x =
      if (fun _ : PlaneGraphInput => (1 : X.unscaled.field.K)) x = 0 then 0
      else (fun x : PlaneGraphInput => sc ^ x.val.edges.length) x / 1 *
        SymPlGH.GHStatement.value X.unscaled x := by
    intro x
    simp only [one_ne_zero, ↓reduceIte, div_one]
    exact value_edgeScale X.unscaled sc x
  let qb := zeroAwareScalarStructuredFiniteQuery X.unscaled.field _ (fun _ => (1 : X.unscaled.field.K)) hpow
    (fp_const _ _ 1) (SymPlGH.GHStatement.value (X.unscaled.edgeScale sc))
    (SymPlGH.GHStatement.value X.unscaled) hscale
  -- a: the edge from the edge over `E`
  obtain ⟨ret, hleft, hret⟩ :=
    PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
      P.field.planarHomBasis X.E.planarHomBasis X.ιP.toLinearMap X.ιP.injective
  have qa0 : PublicFiniteQuery P (P.mapField X.E X.ιP) :=
    Presentation.originalToMapFieldFiniteQuery P X.E X.ιP ret hleft hret
  have qa : PublicFiniteQuery P (X.unscaled.edgeScale sc) := (X.mapField_eq h2 hdiag) ▸ qa0
  exact ⟨qh.comp (qg.comp (qf.comp (qe.comp (qd.comp (qc.comp (qb.comp qa))))))⟩

/-- **Lemma 16.7** (faces for vertices). Let the moments of the ordinary sheet
`D` vanish at odd degrees, its factor have order at least two and unit
diagonal, and let `Λ` be a torsion dual of the factor; let `B` be an exact
presentation of `B(x, α) = θ_x² Λ(a_x, α)`. Then `Pl-GH(D)` is in `FP` if the
bipartite problem of `B` is, and the bipartite problem of `B` is `#P`-hard if
`Pl-GH(D)` is. Finite type is not assumed. -/
theorem faces_reduces {q : ℕ} (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order) (hodd : OddMomentsVanish L) (Λ : Matrix (Fin L.order) (Fin L.order) ℂ)
    (hΛd : IsDual L.core Λ) (htors : ∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1)
    (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard P → IsTuringHard (EdgeProblem.sorted F B).member.2) := by
  obtain ⟨query⟩ := facesQuery P L hdiag h2 hodd Λ hΛd htors F B hB
  exact ⟨hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ query,
    isTuringHard_of_publicFiniteQuery _ _ query⟩

end Assembly

end SymPlGH.Evaluation.Parity
