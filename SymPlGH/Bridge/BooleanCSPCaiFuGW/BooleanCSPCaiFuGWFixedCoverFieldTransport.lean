module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandFixedDegreeSource
public import SymPlGH.Bridge.CoefficientTransportHardness

/-!
# Fixed-degree cover hardness over the presented coefficient field

Keep the entire physical query word and embed its rational value into
the target coefficient field. A simultaneous Boolean colour swap
changes the NAND table to the cover table `[0,1,1]` and preserves all
copy signatures.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Source_booleanCSPCaiFuGWFixedCoverFieldTransport := caiFuGWNandSinglePresentation

private def reindexTable {K : Type} {d : ℕ} (colour : Equiv.Perm (Fin d))
    (signature : Statement.Signature K d) : Statement.Signature K d :=
  ⟨signature.arity, fun bits => signature.table (colour ∘ bits)⟩

private def reindexPalette {K : Type} {d : ℕ} (colour : Equiv.Perm (Fin d))
    (palette : Palette K d) : Palette K d :=
  ⟨palette.left.map (reindexTable colour), palette.right.map (reindexTable colour)⟩

private theorem reindex_row_valid {K : Type} {d e : ℕ}
    (colour : Equiv.Perm (Fin d)) (side : List (Statement.Signature K d))
    (row : Row e) (valid : row.Valid side) :
    row.Valid (side.map (reindexTable colour)) := by
  obtain ⟨label, arity⟩ := valid
  refine ⟨by simpa using label, ?_⟩
  simpa [reindexTable, List.get_eq_getElem] using arity

private theorem reindex_well_formed {K : Type} {d : ℕ}
    (colour : Equiv.Perm (Fin d)) (palette : Palette K d)
    (code : RawCode) (valid : code.WellFormed palette) :
    code.WellFormed (reindexPalette colour palette) :=
  ⟨fun row mem => reindex_row_valid colour _ row (valid.1 row mem),
    fun row mem => reindex_row_valid colour _ row (valid.2.1 row mem),
    valid.2.2.1, valid.2.2.2⟩

private theorem reindex_row_value {K : Type} [Zero K] {d e : ℕ}
    (colour : Equiv.Perm (Fin d)) (side : List (Statement.Signature K d))
    (assignment : Fin e → Fin d) (row : Row e) :
    rowValue (side.map (reindexTable colour)) assignment row =
      rowValue side (colour ∘ assignment) row := by
  by_cases label : row.label < side.length
  · have mapped : row.label < (side.map (reindexTable colour)).length := by simpa using label
    have hget : (side.map (reindexTable colour)).get ⟨row.label, mapped⟩ =
        reindexTable colour (side.get ⟨row.label, label⟩) := by
      simp [List.get_eq_getElem]
    let evaluate (signature : Statement.Signature K d) (assign : Fin e → Fin d) : K :=
      if arity : row.ports.length = signature.arity then
        signature.table (fun port => assign
          (row.ports.get ⟨port.val, by simp [arity]⟩))
      else 0
    simp only [rowValue, dite_eq_left label, dite_eq_left mapped]
    change evaluate ((side.map (reindexTable colour)).get ⟨row.label, mapped⟩) assignment =
      evaluate (side.get ⟨row.label, label⟩) (colour ∘ assignment)
    rw [hget]
    rfl
  · simp [rowValue, label]

private theorem holant_reindexColour {K : Type} [CommSemiring K] {d : ℕ}
    (colour : Equiv.Perm (Fin d)) (palette : Palette K d) (code : RawCode) :
    holant (reindexPalette colour palette) code = holant palette code := by
  unfold holant
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) colour)
  intro assignment
  have mapRows (side : List (Statement.Signature K d)) (rows : List (Row code.edgeCount)) :
      (rows.map (rowValue (side.map (reindexTable colour)) assignment)).prod =
        (rows.map (rowValue side (colour ∘ assignment))).prod := by
    apply congrArg List.prod
    exact List.map_congr_left (fun row _ => reindex_row_value colour side assignment row)
  exact congrArg₂ (· * ·) (mapRows palette.left code.left) (mapRows palette.right code.right)

private theorem reindex_copy_table {K : Type} [Field K]
    (colour : Equiv.Perm (Fin 2)) (arity : ℕ) (bits : Fin arity → Fin 2) :
    (caiFuCopySignature (F := K) arity).table (colour ∘ bits) =
      (caiFuCopySignature (F := K) arity).table bits := by
  classical
  have hsum :=
    Fintype.sum_equiv colour
      (fun state => if bits = (fun _ => state) then (1 : K) else 0)
      (fun state => if (colour ∘ bits) = (fun _ => state) then (1 : K) else 0)
      (fun state => by
        have h : (colour ∘ bits) = (fun _ => colour state) ↔
            bits = (fun _ => state) := by
          constructor
          · intro heq
            funext port
            exact colour.injective (congrFun heq port)
          · intro heq
            rw [heq]
            rfl
        simp only [h])
  simpa only [Fin.sum_univ_two, caiFuCopySignature] using hsum.symm

private def reindexedNand (P : Presentation 2) (colour : Equiv.Perm (Fin 2)) : Presentation 2 :=
  caiFuGWBinarySinglePresentation P (fun first second =>
    algebraMap ℚ P.K (caiFuSymmetricBinaryMatrix (1 : ℚ) 1 0
      (colour first) (colour second)))

private theorem reindexedNand_palette (P : Presentation 2) (colour : Equiv.Perm (Fin 2)) :
    (caiFuBoundedCopyPresentation (reindexedNand P colour) 4).palette =
      (reindexPalette colour (caiFuBoundedCopyPresentation Source_booleanCSPCaiFuGWFixedCoverFieldTransport 4).palette).map
        (algebraMap ℚ P.K) := by
  have mapCopy (arity : ℕ) :
      Statement.Signature.map (algebraMap ℚ P.K)
          (reindexTable colour (caiFuCopySignature (F := ℚ) arity)) =
        caiFuCopySignature (F := P.K) arity := by
    apply congrArg (fun table => (⟨arity, table⟩ : Statement.Signature P.K 2))
    funext bits
    change algebraMap ℚ P.K ((caiFuCopySignature (F := ℚ) arity).table (colour ∘ bits)) = _
    rw [reindex_copy_table]
    simp only [caiFuCopySignature, map_add]
    split_ifs <;> simp
  change (⟨(List.range 6).map (caiFuCopySignature (F := P.K)), _⟩ : Palette P.K 2) =
    ⟨(((List.range 6).map (caiFuCopySignature (F := ℚ))).map (reindexTable colour)).map
      (Statement.Signature.map (algebraMap ℚ P.K)), _⟩
  congr 1
  simp [List.map_map, Function.comp_def, mapCopy]

private def embedNandCode (P : Presentation 2) (colour : Equiv.Perm (Fin 2)) (degree : ℕ)
    (input : CaiFuGWBinaryPlaneFixedDegreeModel Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree) :
    CaiFuGWBinaryPlaneFixedDegreeModel (reindexedNand P colour) degree := by
  let code := input.val.val.val
  have valid : code.WellFormed (caiFuBoundedCopyPresentation (reindexedNand P colour) 4).palette := by
    rw [reindexedNand_palette]
    exact (wellFormed_map_iff (algebraMap ℚ P.K) _ code).mpr
      (reindex_well_formed colour _ code input.val.val.property.1)
  exact ⟨⟨⟨code, valid, input.val.val.property.2⟩, input.val.property⟩, input.property⟩

private def embedNandQueryProgram (P : Presentation 2) (colour : Equiv.Perm (Fin 2))
    (degree : ℕ) :
    Program (CaiFuGWBinaryPlaneFixedDegreeModel Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree)
      (CaiFuGWBinaryPlaneFixedDegreeModel (reindexedNand P colour) degree)
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree)
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (reindexedNand P colour) degree) where
  run := embedNandCode P colour degree
  outputSize := by
    let same := Program.identity (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree)
    apply PolynomialOutputSize.transport_encoding (inputMap := id) (raw := same.outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    let same := Program.identity (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree)
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := same.polytime)
    · intro _; rfl
    · intro _; rfl

private def embedNandFiniteQuery (P : Presentation 2) (colour : Equiv.Perm (Fin 2))
    (degree : ℕ) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree)
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (reindexedNand P colour) degree)
      (valueBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport) (valueBitEncoding (reindexedNand P colour))
      (fun input => planarHolantTarget (caiFuBoundedCopyPresentation Source_booleanCSPCaiFuGWFixedCoverFieldTransport 4) input.val.val)
      (fun input =>
        planarHolantTarget (caiFuBoundedCopyPresentation (reindexedNand P colour) 4) input.val.val) := by
  let Target := reindexedNand P colour
  let embedding : Source_booleanCSPCaiFuGWFixedCoverFieldTransport.K →ₐ[ℚ] Target.K := Algebra.ofId ℚ P.K
  let retract := bitizedRationalLinearProgram Target Source_booleanCSPCaiFuGWFixedCoverFieldTransport
    (fieldEmbeddingRetraction Source_booleanCSPCaiFuGWFixedCoverFieldTransport Target embedding)
  let S := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree
  let T := caiFuGWBinaryPlaneFixedDegreeModelBitEncoding Target degree
  let reduction : ProgramRecovery S T (valueBitEncoding Source_booleanCSPCaiFuGWFixedCoverFieldTransport) (valueBitEncoding Target)
      (fun input => planarHolantTarget (caiFuBoundedCopyPresentation Source_booleanCSPCaiFuGWFixedCoverFieldTransport 4) input.val.val)
      (fun input => planarHolantTarget (caiFuBoundedCopyPresentation Target 4) input.val.val) :=
    { transformProgram := embedNandQueryProgram P colour degree
      recoverProgram := retract.comp (projectSecond S (valueBitEncoding Target))
      correct := by
        intro input
        let code := input.val.val.val
        change fieldEmbeddingRetraction Source_booleanCSPCaiFuGWFixedCoverFieldTransport Target embedding
          (holant (caiFuBoundedCopyPresentation Target 4).palette code) = _
        have hsem : holant (caiFuBoundedCopyPresentation Target 4).palette code =
            embedding (holant (caiFuBoundedCopyPresentation Source_booleanCSPCaiFuGWFixedCoverFieldTransport 4).palette code) := by
          rw [reindexedNand_palette]
          exact (holant_map (algebraMap ℚ P.K) _ code).trans
            (congrArg embedding (holant_reindexColour colour _ code))
        rw [hsem]
        exact fieldEmbeddingRetraction_apply Source_booleanCSPCaiFuGWFixedCoverFieldTransport Target embedding _ }
  exact reduction.toStructuredFiniteQuery 0

private theorem reindexed_nand_hard (P : Presentation 2) (colour : Equiv.Perm (Fin 2))
    (degree : ℕ) (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard (reindexedNand P colour) degree := by
  intro problem
  obtain ⟨source⟩ := hard problem
  obtain ⟨constant, exponent, bound⟩ :=
    caiFuGWBinaryPlaneDegree34_polynomialOutputSize (reindexedNand P colour)
  exact ⟨source.compOfOracleOutputSize (embedNandFiniteQuery P colour degree) []
    ⟨constant, exponent, fun input => bound input.val⟩⟩

/-- The literal cover interaction `[0,1,1]` has the same hard seed as
NAND at every checked equality degree in a fixed exact presentation. -/
theorem caiFuGWCoverFixedDegreeEncodedHard_over
    (P : Presentation 2) (degree : ℕ)
    (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard Source_booleanCSPCaiFuGWFixedCoverFieldTransport degree) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix 0 1 1)) degree := by
  let swap := Equiv.swap (0 : Fin 2) 1
  have h : reindexedNand P swap =
      caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix 0 1 1) := by
    apply congrArg (caiFuGWBinarySinglePresentation P)
    funext first second
    fin_cases first <;> fin_cases second <;> simp [swap, caiFuSymmetricBinaryMatrix]
  rw [← h]
  exact reindexed_nand_hard P swap degree hard

/-- The fixed degree-three cover model is encoded hard over every presentation. -/
theorem cai_fu_gw_cover_fixed_three_encoded_hard (P : Presentation 2) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix 0 1 1)) 3 :=
  caiFuGWCoverFixedDegreeEncodedHard_over P 3 cai_fu_gw_nand_fixed_three_encoded_hard

end

end SymPlGH.Bridge
