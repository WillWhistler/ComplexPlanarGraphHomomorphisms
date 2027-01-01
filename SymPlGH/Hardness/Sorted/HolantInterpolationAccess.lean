module

public import SymPlGH.Hardness.Sorted.HolantInterpolationQuery
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Product interpolation on plane Holant codes: the costed query

Lemma 21.2 at the level of plane Holant codes. The queries of a plane
code with `m` rows of the appended label `N` are the codes in which every
`N`-row is replaced by the ladder with `j + 1` rungs of `B`,
`j = 0, …, r - 1`, where `r` is the number of classes of nonzero products
of `m` entries of `B`; every query is a plane input of the original palette
(`singleLeftDynamicBoundaryQueryProgram`, which substitutes a plane
one-shore boundary into the disc of each replaced row). The recovery is the
Lagrange recovery over the classes (`recoverContext`). Both stages are
standard programs (`interpolationQuery`), which proves
`HolantProductInterpolation`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.ProductCompatibility PlanarHom.ExponentProductTables
open PlanarHom.ProductInterpolationPreparationMachines
open scoped BigOperators Classical

variable {d : ℕ}

/-- The ladder data of a palette with the ternary equality on the left, the
identity on the right and a binary left label `B`. -/
theorem nonempty_ladderData {K : Type} [Field K] (pal : Palette K d) (B : Fin d → Fin d → K)
    (hB : binaryOfColours B ∈ pal.left) (eq : HasEqualityLeft pal) (id : HasIdentityRight pal) :
    Nonempty (LadderData pal B) := by
  obtain ⟨σ, hσ, eqAr, eqTab⟩ := eq
  obtain ⟨τ, hτ, idAr, idTab⟩ := id
  obtain ⟨i, hi⟩ := List.get_of_mem (show σ ∈ paletteSide pal false from hσ)
  obtain ⟨j, hj⟩ := List.get_of_mem (show τ ∈ paletteSide pal true from hτ)
  obtain ⟨k, hk⟩ := List.get_of_mem (show binaryOfColours B ∈ paletteSide pal false from hB)
  subst hi hj
  have bAr : ((paletteSide pal false).get k).arity = 2 := by rw [hk]; rfl
  have bTab : ∀ x : Fin 2 → Fin d,
      ((paletteSide pal false).get k).table (x ∘ Fin.cast bAr) = B (x 0) (x 1) := by
    intro x
    have key : ∀ (s : SymPlGH.Statement.Signature K d) (hs : s = binaryOfColours B) (h : s.arity = 2),
        s.table (x ∘ Fin.cast h) = B (x 0) (x 1) := by
      rintro s rfl h
      rfl
    exact key _ hk _
  exact ⟨⟨i, eqAr, eqTab, j, idAr, idTab, k, bAr, bTab⟩⟩

section Query

variable (P : Presentation d) (B N : Fin d → Fin d → P.K) (L : LadderData P.palette B)

/-- One query: every `N`-row replaced by the ladder printed from the markers. -/
def oneQuery : Program (PlaneInput (appended P N) × List Unit) (PlaneInput P)
    (prodBitEncoding (planeInputBitEncoding (appended P N)) (listBitEncoding unitBitEncoding))
    (planeInputBitEncoding P) :=
  (singleLeftDynamicBoundaryQueryProgram (width := 2) P (binaryOfColours N) rfl).comp
    ((Program.identity (planeInputBitEncoding (appended P N))).parallel L.ladderProgram)

/-- **The value of one query**: the power sum of the products of `B` over
the marked colour pairs, with exponent the number of rungs. -/
theorem oneQuery_value (input : PlaneInput (appended P N)) (markers : List Unit) :
    planarHolantTarget P ((oneQuery P B N L).run (input, markers)) =
      ∑ σ, restWeight P.palette input.val σ *
        ((markedWord P.palette input.val σ).map (pairTable B)).prod ^ (markers.length + 1) := by
  let X : Fin d → Fin d → P.K := fun x y => B x y ^ (markers.length + 1)
  change planarHolantTarget P ((singleLeftDynamicBoundaryQueryProgram (width := 2) P (binaryOfColours N) rfl).run
    (input, L.ladderProgram.run markers)) = _
  rw [LadderData.ladderProgram_exact]
  rw [singleLeftDynamicBoundaryQueryProgram_same_host (width := 2) P (binaryOfColours N) (binaryOfColours X) rfl rfl
    input (reweight P N X input) rfl]
  rw [singleLeftDynamicBoundaryQueryProgram_value (width := 2) P (binaryOfColours X) rfl (reweight P N X input)
    (L.ladder markers.length) (L.ladder_circles _) (fun ports => by
      have decode := singletonAppendedLeft_closedDecoder P (binaryOfColours X) ports
      rw [L.ladder_value]
      exact decode.symm)]
  change holant (P.palette.extend [binaryOfColours X] []) input.val = _
  rw [holant_extend_binary P.palette input.val X (reweight P N X input).property.1]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  generalize markedWord P.palette input.val σ = word
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow, pairTable, X]

end Query

section Costed

variable (P : Presentation d) (B N : Fin d → Fin d → P.K)

/-- The number of queries: the classes of nonzero products of the marked
entries of `B`. -/
def classCount (input : PlaneInput (appended P N)) : ℕ :=
  (representatives (pairTable B) (pairTable N) (markedRows P.palette input.val).length).length

/-- The query list. -/
def interpolationQueries (L : LadderData P.palette B) (input : PlaneInput (appended P N)) :
    List (PlaneInput P) :=
  List.ofFn fun h : Fin (classCount P B N input) => (oneQuery P B N L).run (input, List.replicate h.val ())

/-- The recovery from the source code and the query answers. -/
def interpolationRecover (pair : PlaneInput (appended P N) × List P.K) : P.K :=
  recoverContext (pairTable B)
    (metadataFor (pairTable B) (pairTable N) (markedRows P.palette pair.1.val).length, pair.2)

/-- The number of marked rows is polynomial-time computable. -/
theorem fp_degree :
    PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding (appended P N)))
      PlanarHom.Complexity.BitEncoding.unaryNat
      (fun input : PlaneInput (appended P N) => (markedRows P.palette input.val).length) :=
  ((PlanarHom.Complexity.FP.ofLocalProgram (degreeProgram P N)).comp
    PlanarHom.SourceUnaryRecode.fp_recode).congr (fun input => degreeProgram_run P N input)

/-- The class count is polynomial-time computable in unary. -/
theorem fp_classCount :
    PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding (appended P N)))
      PlanarHom.Complexity.BitEncoding.unaryNat (classCount P B N) :=
  (((fp_degree P N).comp (fp_representatives (Module.Basis.ofEquivFun P.coordinates)
    (pairTable B) (pairTable N))).comp (PlanarHom.ListUnaryLengthMachine.fp_length _)).congr
    (fun _ => rfl)

/-- The query count as a standard program. -/
def classCountProgram : Program (PlaneInput (appended P N)) ℕ
    (planeInputBitEncoding (appended P N)) unaryNatBitEncoding :=
  ((fp_classCount P B N).comp PlanarHom.LocalUnaryRecode.fp_recode).toLocalProgram
    unaryNatBitEncoding (fun _ => rfl)

/-- The program computes `classCount`. -/
theorem classCountProgram_run (input : PlaneInput (appended P N)) :
    (classCountProgram P B N).run input = classCount P B N input := by
  rfl

/-- The query list as a standard program. -/
def interpolationQueryProgram (L : LadderData P.palette B) :
    Program (PlaneInput (appended P N)) (List (PlaneInput P)) (planeInputBitEncoding (appended P N))
      (listBitEncoding (planeInputBitEncoding P)) :=
  let marks := (mapFramedList unaryMarkers).comp ((framedUnaryIndices unitBitEncoding).comp unaryMarkers)
  (retainedWordRow (oneQuery P B N L)).comp
    ((Program.identity (planeInputBitEncoding (appended P N))).fanout (marks.comp (classCountProgram P B N)))

/-- The query program computes the interpolation queries of the input. -/
theorem interpolationQueryProgram_run (L : LadderData P.palette B) (input : PlaneInput (appended P N)) :
    (interpolationQueryProgram P B N L).run input = interpolationQueries P B N L input := by
  simp only [interpolationQueryProgram, interpolationQueries, Program.comp_run, Program.fanout_run,
    retainedWordRow_run, Program.identity_run, mapFramedList_run, framedUnaryIndices_run,
    classCountProgram_run]
  simp only [unaryMarkers, List.length_replicate, List.map_map]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The interpolation recovery is polynomial-time computable. -/
theorem fp_interpolationRecover :
    PlanarHom.Complexity.FP
      (PlanarHom.Complexity.BitEncoding.ofLocal (prodBitEncoding (planeInputBitEncoding (appended P N))
        (listBitEncoding (valueBitEncoding P))))
      (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding (appended P N)))
      (interpolationRecover P B N) := by
  let bits := planeInputBitEncoding (appended P N)
  let values := valueBitEncoding P
  let basis : Module.Basis (Fin P.dimension) ℚ P.K := Module.Basis.ofEquivFun P.coordinates
  have first := PlanarHom.Complexity.FP.ofLocalProgram (projectFirst bits (listBitEncoding values))
  have second := (PlanarHom.Complexity.FP.ofLocalProgram (projectSecond bits (listBitEncoding values))).comp
    (PlanarHom.SourceListRecode.fp_recode (PlanarHom.Complexity.BitEncoding.ofLocal values))
  have toField : PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal values)
      (PlanarHom.Complexity.numberFieldEncoding basis) (id : P.K → P.K) :=
    ((PlanarHom.Complexity.FP.ofLocalProgram (presentation_value_encoding_adapters P).toCoordinatesProgram).comp
      (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp P basis LinearMap.id)).congr (fun _ => rfl)
  have answers := second.comp (PlanarHom.ListMapMachines.fp_map _ _ id toField)
  have metadata := (first.comp (fp_degree P N)).comp (fp_metadataFor basis (pairTable B) (pairTable N))
  have fromField : PlanarHom.Complexity.FP (PlanarHom.Complexity.numberFieldEncoding basis)
      (PlanarHom.Complexity.BitEncoding.ofLocal (valueBitEncoding (appended P N))) (id : P.K → P.K) :=
    ((PlanarHomFieldAnswerRecode.source_to_presentation_bits basis (appended P N) LinearMap.id).comp
      (PlanarHom.Complexity.FP.ofLocalProgram
        (presentation_value_encoding_adapters (appended P N)).toStatementProgram)).congr (fun _ => rfl)
  exact (((metadata.pair answers).comp (fp_recover_context basis (pairTable B))).comp fromField).congr
    (fun pair => by
      simp only [Function.comp_apply, id_eq, List.map_id_fun, interpolationRecover]
      rfl)

/-- The recovery as a standard program. -/
def interpolationRecoverProgram : Program (PlaneInput (appended P N) × List P.K) P.K
    (prodBitEncoding (planeInputBitEncoding (appended P N)) (listBitEncoding (valueBitEncoding P)))
    (valueBitEncoding (appended P N)) :=
  (fp_interpolationRecover P B N).toLocalProgram (valueBitEncoding (appended P N)) (fun _ => rfl)

end Costed

end SymPlGH.Hardness.Sorted.HolantLadder
