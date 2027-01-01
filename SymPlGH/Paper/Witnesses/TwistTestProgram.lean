module

public import SymPlGH.Paper.Witnesses.TwistTestValue

/-!
# The machine for the twist sheet

The twist of order sixteen with pins on one face (Section 49), as a sorted test for the one-face theorem of
Section 48. From the
record of a pinned plane input (its multigraph code and its pins) a
polynomial-time standard TM2 writes the checked graph code with the first pin
at every pinned vertex (`fp_twistSource`), and decides whether two pins clash
(`fp_pinsClash`). Given any polynomial-time evaluation of the pinned graph
value of the twinned double of the twist under the promise that every vertex
is pinned at most once and the pinned vertices lie on one face, the pinned
value of the sorted sheet of `c · twistTwinBlock` is computed in polynomial
time (`pinnedSheetEvaluation_twist_of_evaluator`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Paper.RealHadamard
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines

/-- The encoding of a record: the multigraph code and the pins. -/
abbrev twistRecordBits := MixedCode.encoding.prod pinPairBits.list

/-- The encoding of a record in range. -/
abbrev twistRecordValidBits := twistRecordBits.restrict TwistRecordValid

/-- A machine on all records is a machine on the records in range. -/
theorem fp_restrictInput {α β : Type} {ea : PlanarHom.Complexity.BitEncoding α}
    {eb : PlanarHom.Complexity.BitEncoding β} {f : α → β}
    (P : α → Prop) (h : FP ea eb f) : FP (ea.restrict P) eb (fun a => f a.val) :=
  tm2_pullback h Subtype.val (fun _ => rfl) (fun _ => rfl)

/-! ### Clashing pins -/

/-! ### The checked graph code -/

/-- The words of the checked graph codes with pins, as a product. -/
abbrev rawPinnedWords :=
  SymPlGH.prodBitEncoding SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding
    (SymPlGH.listBitEncoding rawGraphPinBitEncoding)

theorem fp_firstPins : FP twistRecordBits (BitEncoding.ofLocal
    (SymPlGH.listBitEncoding rawGraphPinBitEncoding)) (fun s => firstPins s.2) := by
  have hd := (fp_snd MixedCode.encoding pinPairBits.list).comp
    (PlanarHom.ListDedupMachines.fp_dedupByFirst BitEncoding.nat BitEncoding.nat vertexTest
      PlanarHom.NatListSumMachines.fp_equal)
  have hm := hd.comp (PlanarHom.ListMapMachines.fp_map _ _ id
    (PlanarHom.LocalProductRecode.fp_recode BitEncoding.nat BitEncoding.nat))
  have hl := hm.comp (PlanarHom.LocalListRecode.fp_recode _)
  exact (hl.transportOutput (fun _ => rfl)).congr fun s => by simp [firstPins]

theorem fp_rawGraph : FP twistRecordBits
    (BitEncoding.ofLocal SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding)
    (fun s => MixedCode.rawGraph s.1) := by
  have h : FP MixedCode.encoding (BitEncoding.ofLocal
      SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding)
      mixedRawGraphProgram.run := FP.ofLocalProgram mixedRawGraphProgram
  exact ((fp_fst MixedCode.encoding pinPairBits.list).comp h).congr fun s => by simp

theorem fp_rawPinnedWords : FP twistRecordBits (BitEncoding.ofLocal rawPinnedWords)
    (fun s => (MixedCode.rawGraph s.1, firstPins s.2)) := by
  have h := (fp_rawGraph.pair fp_firstPins).comp
    (PlanarHom.LocalProductRecode.fp_recode _ _)
  exact h.transportOutput fun _ => rfl

/-- **The checked graph code of a record** is written in polynomial time. -/
theorem fp_twistSource : FP twistRecordValidBits
    (BitEncoding.ofLocal (pinnedGraphCodeBitEncoding 64)) twistSource :=
  tm2_pullback fp_rawPinnedWords Subtype.val (fun _ => rfl) fun s => by
    change (pinnedGraphCodeBitEncoding 64).encode (twistSource s) =
      rawPinnedWords.encode (MixedCode.rawGraph s.1.1, firstPins s.1.2)
    rw [pinnedGraphCodeBitEncoding_encode]
    change SymPlGH.productFirstFrame (bitEncoding.encode (MixedCode.toLocalCode s.1.1 s.2.1)) ++ _ =
      SymPlGH.productFirstFrame
        (SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding.encode (MixedCode.rawGraph s.1.1)) ++
            _
    rw [MixedCode.toLocalCode_encoded_word]
    rfl

/-! ### The value -/

variable (F : ExactFieldPresentation)

/-- The value computed from a record in range by an evaluation of the pinned
graph value. -/
def twistRecordValue (evaluate : PinnedGraphCode 64 → ℤ) (c : F.K) (s : TwistRecord) : F.K :=
  if pinsClash s.1.2 then 0 else c ^ s.1.1.edges.length * ((evaluate (twistSource s) : ℤ) : F.K)

theorem fp_twistRecordValue (evaluate : PinnedGraphCode 64 → ℤ)
    (hevaluate : SymPlGH.Complexity.PolytimeComputable (pinnedGraphCodeBitEncoding 64)
      SymPlGH.intBitEncoding evaluate) (c : F.K) :
    FP twistRecordValidBits (numberFieldEncoding F.planarHomBasis)
        (twistRecordValue F evaluate c) := by
  let N := numberFieldEncoding F.planarHomBasis
  have hev : FP (BitEncoding.ofLocal (pinnedGraphCodeBitEncoding 64))
      (BitEncoding.ofLocal SymPlGH.intBitEncoding) evaluate := hevaluate
  have hz := (fp_twistSource.comp hev).comp
    SymPlGH.Bridge.PlanarHomFieldAnswerReverse.local_integer_to_source_fp
  have hK : FP twistRecordValidBits N (fun s => ((evaluate (twistSource s) : ℤ) : F.K)) :=
    ((hz.comp PlanarHom.ArithmeticCircuitPrimitives.fp_int_rat).comp
      (PlanarHom.FixedFieldPolynomialMachines.fp_ratCast F.planarHomBasis)).congr fun s => by simp
  have hpow : FP twistRecordValidBits N (fun s => c ^ s.1.1.edges.length) :=
    fp_restrictInput TwistRecordValid (((fp_fst MixedCode.encoding pinPairBits.list).comp
      (MixedCode.fp_edges.comp (PlanarHom.ListUnaryLengthMachine.fp_length _))).comp
      (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis c))
  have hclash : FP twistRecordValidBits BitEncoding.bool
      (fun s => decide (pinsClash s.1.2 = true)) :=
    (fp_restrictInput TwistRecordValid ((fp_snd MixedCode.encoding pinPairBits.list).comp
      fp_pinsClash)).congr fun s => by simp
  have hmul := (hpow.pair hK).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication
      F.planarHomBasis)
  exact (hclash.ite (fp_const _ N 0) hmul).congr fun s => rfl

/-- **Pinned one-face evaluation of the twist sheet from a cofacial
evaluator.** If the pinned graph value of the twinned double of the twist is
computed in polynomial time on checked graph codes with every vertex pinned at
most once and the pinned vertices on one face, then the pinned value of the
sorted sheet of `c · twistTwinBlock` is computed in polynomial time, for any
number of pins on one face. -/
theorem pinnedSheetEvaluation_twist_of_evaluator (c : F.K)
    (hcof : ∃ evaluate : PinnedGraphCode 64 → ℤ,
      SymPlGH.Complexity.PolytimeComputable (pinnedGraphCodeBitEncoding 64)
        SymPlGH.intBitEncoding evaluate ∧
      ∀ source, CofacialPinsPromise source → evaluate source =
          pinnedGraphValue twistDoubleTable source) :
    PinnedSheetEvaluation (.sorted F fun r s => c * (twistTwinBlock r s : F.K)) := by
  obtain ⟨evaluate, hpoly, hspec⟩ := hcof
  unfold PinnedSheetEvaluation PinnedOneFaceEvaluation
    PlanarCounting.Statement.HasPolynomialTimeAlgorithm
  have hparse := tm2_pullback pinnedRecord_parse_polytime PinnedFaceInput.record
    (ea' := encodePinnedFaceInput) (eb' := twistRecordValidBits.toFinEncoding.encode)
    (f' := twistRecord) encodePinnedFaceInput_eq_record (fun _ => rfl)
  have h1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hparse
    (fp_twistRecordValue F evaluate hpoly c)
  have h2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1 F.planar_hom_answer_writer
  exact tm2_pullback h2 id (fun _ => rfl) fun input => by
    change encodeValue F (pinnedValue (doublePresentation F fun r s => c *
        (twistTwinBlock r s : F.K))
      input) = _
    have hlen : (twistRecord input).1.1.edges.length = input.graph.edges.length := by
      simp [twistRecord, GraphCode.toPlanarHomMixedCode]
    rw [pinnedValue_twistSheet F c input,
      ← hspec _ (cofacialPinsPromise_twistSource input)]
    change _ = encodeValue F (twistRecordValue F evaluate c (twistRecord input))
    unfold twistRecordValue
    rw [hlen]
    rfl

end SymPlGH.Paper.Witnesses
