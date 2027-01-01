module

public import SymPlGH.Paper.TwoSortedHardStructured
public import SymPlGH.Paper.Standalone.CSPHard.Access
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveReduction
public import SymPlGH.Bridge.Challenge.ChallengeHolantOutputSize
public import SymPlGH.Problem.FixedPowerExtension

/-!
# Planar `#CSP` under an extension of the coefficient field

A palette over an exact number field `F` and its image over a larger exact field `L` (through
a field embedding) present the same counting problem: the same raw codes are the inputs, and
the values over `L` are the images of the values over `F`. Hardness over `L` gives hardness over
`F` (`isTuringHard_of_mapPalette`): a reduction to the problem over `L` is carried to the problem
over `F` by sending every query unchanged and mapping each exact answer into `L` by the fixed
rational matrix of the embedding.

* `exists_extension_with_values`: an exact field containing `F` and finitely many algebraic
  complex numbers, with the same complex embedding on `F`.
* `cspPresentation_map`: the planar `#CSP` of the mapped atoms is the mapped presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FieldChange

open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Reduction.Exact SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Hardness.Sorted.Cycles (exactPresentation)

/-! ### Self-delimiting plane inputs -/

/-- The row code without its two closing brackets. -/
def rowBody {e : ℕ} (row : Row e) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat row.label ++
    [Computability.Γ'.comma, Computability.Γ'.bra] ++
    row.ports.flatMap (fun edge => Computability.Γ'.comma :: encodeNat edge.val)

theorem encodeRow_eq_body {e : ℕ} (row : Row e) :
    encodeRow row = rowBody row ++ [Computability.Γ'.ket, Computability.Γ'.ket] := by
  simp [encodeRow, encodePair, encodeList, rowBody, List.append_assoc]

theorem ket_not_mem_rowBody {e : ℕ} (row : Row e) : Computability.Γ'.ket ∉ rowBody row := by
  simp [rowBody, encodeNat, List.mem_flatMap]

theorem rowList_prefix_cancel {e : ℕ} (xs ys : List (Row e)) (t₁ t₂ : List Alphabet)
    (h : encodeList encodeRow xs ++ t₁ = encodeList encodeRow ys ++ t₂) : xs = ys ∧ t₁ = t₂ :=
  encodeList_prefix_cancel_of_terminal encodeRow rowBody [Computability.Γ'.ket]
    encodeRow_injective encodeRow_eq_body ket_not_mem_rowBody xs ys t₁ t₂ h

/-- No raw code is a proper prefix of another. -/
theorem encodeRawCode_prefix_cancel (a b : RawCode) (t₁ t₂ : List Alphabet)
    (h : encodeRawCode a ++ t₁ = encodeRawCode b ++ t₂) : a = b ∧ t₁ = t₂ := by
  obtain ⟨n, left, right⟩ := a
  obtain ⟨n', left', right'⟩ := b
  have hshape : Computability.Γ'.bra :: (encodeNat n ++ Computability.Γ'.comma ::
      (encodeList encodeRow left ++ Computability.Γ'.comma ::
        (encodeList encodeRow right ++ Computability.Γ'.ket :: t₁))) =
      Computability.Γ'.bra :: (encodeNat n' ++ Computability.Γ'.comma ::
      (encodeList encodeRow left' ++ Computability.Γ'.comma ::
        (encodeList encodeRow right' ++ Computability.Γ'.ket :: t₂))) := by
    simpa [encodeRawCode, List.append_assoc] using h
  have nc : ∀ k, Computability.Γ'.comma ∉ encodeNat k := fun k => by simp [encodeNat]
  obtain ⟨hn, hrest⟩ := append_marker_inj Computability.Γ'.comma _ _ _ _ (nc n) (nc n')
    (List.cons.inj hshape).2
  obtain rfl := encodeNat_injective hn
  obtain ⟨rfl, hrest'⟩ := rowList_prefix_cancel left left' _ _ hrest
  obtain ⟨rfl, ht⟩ := rowList_prefix_cancel right right' _ _ (List.cons.inj hrest').2
  exact ⟨rfl, (List.cons.inj ht).2⟩

/-- A bracketed batch of plane inputs is injectively encoded. -/
theorem holantPlaneInputList_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (PlanarCounting.Statement.encodeList (encodePlaneInput P)) := by
  intro a b h
  exact (encodeList_prefix_cancel_of_element (encodePlaneInput P)
    (fun a b t₁ t₂ hab => by
      obtain ⟨hg, ht⟩ := encodeRawCode_prefix_cancel a.val b.val t₁ t₂ hab
      exact ⟨Subtype.ext hg, ht⟩)
    a b [] [] (by simpa [encodeList, PlanarCounting.Statement.encodeList] using h)).1

/-! ### Hardness in the public form -/

theorem adaptiveAnswerTrace_eq {Query Answer : Type}
    (next : List Bool × List (List Answer) → Option (List Query)) (oracle : Query → Answer)
    (input : List Bool) : ∀ n : ℕ, SymPlGH.Statement.adaptiveAnswerTrace next oracle input n =
      PlanarCounting.Statement.adaptiveAnswerTrace next oracle input n
  | 0 => rfl
  | n + 1 => by
    rw [SymPlGH.Statement.adaptiveAnswerTrace, PlanarCounting.Statement.adaptiveAnswerTrace,
      adaptiveAnswerTrace_eq next oracle input n]
    dsimp only
    cases next (input, PlanarCounting.Statement.adaptiveAnswerTrace next oracle input n) <;> rfl

/-- A counting problem of the public statement as one of the presentation statement. -/
def toStatementProblem (p : PlanarCounting.Statement.CountingProblem) :
    SymPlGH.Statement.CountingProblem :=
  ⟨p.witnessLength, p.accepts, p.verifier⟩

/-- A counting problem of the presentation statement as one of the public statement. -/
def toPublicProblem (p : SymPlGH.Statement.CountingProblem) :
    PlanarCounting.Statement.CountingProblem :=
  ⟨p.witnessLength, p.accepts, p.verifier⟩

/-- Hardness of a plane Holant problem over an exact field, in the public form for its query
words and exact answers. -/
theorem publicHard_of_isTuringHard (F : ExactFieldPresentation) {d : ℕ} (pal : Palette F.K d)
    (hard : SymPlGH.Statement.IsTuringHard (exactPresentation F pal)) :
    PlanarCounting.Statement.IsTuringHard (encodePlaneInput (exactPresentation F pal))
      (PlanarCounting.Statement.encodeValue F) (planarHolantTarget (exactPresentation F pal)) := by
  intro problem
  rcases hard (toStatementProblem problem) with ⟨⟨t⟩⟩ | ⟨⟨a⟩⟩
  · exact Or.inl ⟨{
      queries := t.queries
      recover := t.recover
      queriesPolynomialTime := t.queriesPolynomialTime
      recoveryPolynomialTime := t.recoveryPolynomialTime
      queryLengthBound := t.queryLengthBound
      responseLengthBound := t.responseLengthBound
      correct := t.correct }⟩
  · refine Or.inr ⟨{
      next := a.next
      recover := a.recover
      roundPolynomial := a.roundPolynomial
      nextPolynomialTime := a.nextPolynomialTime
      recoveryPolynomialTime := a.recoveryPolynomialTime
      queryLengthBound := ?_
      responseLengthBound := ?_
      correct := ?_ }⟩
    · obtain ⟨b, hb⟩ := a.queryLengthBound
      simp only [adaptiveAnswerTrace_eq] at hb
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := a.responseLengthBound
      simp only [adaptiveAnswerTrace_eq] at hb
      exact ⟨b, hb⟩
    · have hc := a.correct
      simp only [adaptiveAnswerTrace_eq] at hc
      exact hc

/-! ### One query through the field embedding -/

section Transfer

variable (F L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K) {d : ℕ} (pal : Palette F.K d)

/-- The same raw code as a query over `F`. -/
def embedQueryProgram :
    Program (PlaneInput (exactPresentation L (pal.map embed.toRingHom)))
      (PlaneInput (exactPresentation F pal))
      (planeInputBitEncoding (exactPresentation L (pal.map embed.toRingHom)))
      (planeInputBitEncoding (exactPresentation F pal)) :=
  let P := exactPresentation F pal
  let Q := exactPresentation L (pal.map embed.toRingHom)
  let lift : PlaneInput Q → PlaneInput P := (fieldEmbeddingPlaneInputEquiv P Q embed rfl).symm
  { run := lift
    outputSize := PolynomialOutputSize.transport_encoding
      (rawInputEncoding := planeInputBitEncoding Q)
      (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
      (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding Q))
    polytime := PolytimeComputable.transport_encoding
      (rawInputEncoding := planeInputBitEncoding Q)
      (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
      (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding Q)) }

/-- The exact answer over `F` carried into `L` in the coordinates of `L`. -/
def answerProgram :
    Program F.K L.K (valueBitEncoding (exactPresentation F pal))
      (PlanarHom.Complexity.numberFieldEncoding L.planarHomBasis).toFinEncoding :=
  let P := exactPresentation F pal
  have hf : PlanarHom.Complexity.FP
      (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding P))
      (PlanarHom.Complexity.numberFieldEncoding L.planarHomBasis) embed :=
    ((PlanarHom.Complexity.FP.ofLocalProgram
        (presentation_value_encoding_adapters P).toCoordinatesProgram).comp
      (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp P L.planarHomBasis
        embed.toLinearMap)).congr (fun _ => rfl)
  hf.toLocalProgram _ (fun _ => rfl)

theorem answerProgram_run (x : F.K) : (answerProgram F L embed pal).run x = embed x :=
  rfl

/-- One query to the problem over `F`, with the answer mapped into `L`, evaluates the problem
over `L`. -/
def oneQuery :
    StructuredFiniteQuery (planeInputBitEncoding (exactPresentation L (pal.map embed.toRingHom)))
      (planeInputBitEncoding (exactPresentation F pal))
      (PlanarHom.Complexity.numberFieldEncoding L.planarHomBasis).toFinEncoding
      (valueBitEncoding (exactPresentation F pal))
      (planarHolantTarget (exactPresentation L (pal.map embed.toRingHom)))
      (planarHolantTarget (exactPresentation F pal)) :=
  (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := embedQueryProgram F L embed pal
    recoverProgram := (answerProgram F L embed pal).comp
      (projectSecond (planeInputBitEncoding (exactPresentation L (pal.map embed.toRingHom)))
        (valueBitEncoding (exactPresentation F pal)))
    correct := fun input => by
      refine (answerProgram_run F L embed pal _).trans ?_
      exact (holant_fieldEmbedding (exactPresentation F pal)
        (exactPresentation L (pal.map embed.toRingHom)) embed rfl input.val).symm } 0)

/-- **Hardness descends along a field embedding.** If the plane Holant problem of the palette
mapped into `L` is `#P`-hard, so is the problem of the palette over `F`. -/
theorem isTuringHard_of_mapPalette
    (hard : IsTuringHard (exactPresentation L (pal.map embed.toRingHom))) :
    IsTuringHard (exactPresentation F pal) := by
  let Q := exactPresentation L (pal.map embed.toRingHom)
  have pub := publicHard_of_isTuringHard L (pal.map embed.toRingHom) hard
  apply isTuringHard_of_structuredAdaptiveFiniteQuery
  intro problem
  obtain ⟨outer⟩ := SymPlGH.Paper.structuredAdaptive_of_isTuringHard (encodePlaneInput Q)
    (encodePlaneInput_injective Q) (holantPlaneInputList_injective Q)
    (wrapped_encodePlaneInput Q) L pub (toPublicProblem problem)
  exact ⟨outer.compOfOracleOutputSize (oneQuery F L embed pal) ([] : List Bool)
    (planarHolantTarget_polynomialOutputSize (exactPresentation F pal))⟩

end Transfer

/-! ### The planar `#CSP` of mapped atoms -/

section CSP

open SymPlGH.Paper.Standalone.CSPHard SymPlGH.Hardness.Sorted

theorem eqSig_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') (d : ℕ) :
    (eqSig K d).map f = eqSig K' d := by
  simp only [Signature.map, eqSig]
  congr 1
  funext a
  split_ifs <;> simp

theorem idSig_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') (d : ℕ) :
    (SymPlGH.Hardness.Sorted.Cycles.Extract.idSig K d).map f = SymPlGH.Hardness.Sorted.Cycles.Extract.idSig K' d := by
  simp only [Signature.map, SymPlGH.Hardness.Sorted.Cycles.Extract.idSig]
  congr 1
  funext a
  split_ifs <;> simp

theorem cspPalette_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {d : ℕ}
    (atoms : List (SymPlGH.Statement.Signature K d)) :
    cspPalette (atoms.map (Signature.map f)) = (cspPalette atoms).map f := by
  simp [cspPalette, Palette.map, eqSig_map, idSig_map]

theorem cspPresentation_map (F L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K) {d : ℕ}
    (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    cspPresentation L (atoms.map (Signature.map embed.toRingHom)) =
      exactPresentation L ((cspPalette atoms).map embed.toRingHom) := by
  unfold cspPresentation
  rw [cspPalette_map]

/-- **Hardness of the planar `#CSP` descends along a field embedding.** -/
theorem isTuringHard_cspPresentation_of_map (F L : ExactFieldPresentation)
    (embed : F.K →ₐ[ℚ] L.K) {d : ℕ} (atoms : List (SymPlGH.Statement.Signature F.K d))
    (hard : IsTuringHard (cspPresentation L (atoms.map (Signature.map embed.toRingHom)))) :
    IsTuringHard (cspPresentation F atoms) := by
  rw [cspPresentation_map] at hard
  exact isTuringHard_of_mapPalette F L embed (cspPalette atoms) hard

end CSP

/-! ### An exact field containing finitely many algebraic numbers -/

open SymPlGH.Statement (conjugateClosedQbarField conjugateClosedQbarField_mem)
open SymPlGH.GHStatement (conjugateClosedExactField)
open scoped Classical in
/-- An exact number field containing `F` (with the same values in `Qbar`) and finitely many
given algebraic complex numbers under its complex embedding. -/
theorem exists_extension_with_values (F : ExactFieldPresentation) {A : Type} [Fintype A]
    (values : A → ℂ) (alg : ∀ a, IsAlgebraic ℚ (values a)) :
    ∃ (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
      ∀ a, ∃ y : L.K, L.complexEmbedding y = values a := by
  choose q hq using fun a =>
    qbarEmbed_surjective_on_algebraic qbarComplexEmbedding (values a) (alg a)
  let constants := F.extensionConstants ∪ Finset.univ.image q
  let L := conjugateClosedExactField constants
  have compare : conjugateClosedQbarField F.extensionConstants ≤
      conjugateClosedQbarField constants := by
    unfold conjugateClosedQbarField SymPlGH.Statement.finiteQbarField
    rw [IntermediateField.adjoin_le_iff]
    refine Set.Subset.trans ?_ (IntermediateField.subset_adjoin _ _)
    simp only [constants, Finset.coe_union, Finset.coe_image]
    exact Set.union_subset_union Set.subset_union_left (Set.image_mono Set.subset_union_left)
  let embed : F.K →ₐ[ℚ] L.K :=
    (IntermediateField.inclusion compare).comp F.conjugateExtensionMap
  refine ⟨L, embed, fun _ => rfl, fun a => ⟨⟨q a, conjugateClosedQbarField_mem constants _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))⟩, hq a⟩⟩

end SymPlGH.Paper.FieldChange
