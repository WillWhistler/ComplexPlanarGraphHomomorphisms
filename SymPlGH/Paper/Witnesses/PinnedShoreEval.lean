module

public import SymPlGH.Paper.Witnesses.PinnedShoreFP
public import SymPlGH.Paper.Witnesses.PinnedPrimaryPointed

/-!
# Pinned evaluation with shores of a sorted sheet

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. A block
`B = κ · M`, `M` the phased block of
`D`, has pinned evaluation with shores as soon as the pinned inputs of `M` are
evaluated in polynomial time: the machine tests the shore and the pins, writes
the numbered two-sorted input with the point indicators of the pins, calls the
evaluator and multiplies by `κ^{|E|}` (`shorePinnedEvaluation_of_pinned`). With
the pinned primary split and the point frame this gives
`shorePinnedEvaluation_of_pointFrame`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators

variable {l r : ℕ} {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- The two-sorted plane input with no vertex. -/
def emptyTwoSorted : PlaneInput := by
  let g : SymPlGH.TwoSorted.GraphCode := ⟨0, 0, []⟩
  have valid : g.Valid := fun e => Fin.elim0 e
  letI : IsEmpty (Fin g.edges.length) := by dsimp [g]; infer_instance
  exact ⟨g, valid, fromPlanarHomGraph_isPlane
    (PlanarHom.MultiGraph.planar_of_isEmpty_edges (toPlanarHomGraph (g.toGraph valid)))⟩

/-- The pinned input with no vertex. -/
def emptyPinned : PinnedInput D :=
  ⟨noFieldsInput (pointedPinPresentation D) emptyTwoSorted, fun v => Fin.elim0 v,
      fun v => Fin.elim0 v⟩

/-- The pinned input written by the machine: the pinned input of a pinned
input with shores when the tests pass, and the empty input otherwise. -/
def shoreToPinned (si : PinnedShoreInput l r) : PinnedInput D :=
  if hv : validTest (l := l) si.raw = true then si.toPinned D
      ((validTest_raw si).mp hv).1 else emptyPinned D

theorem shoreToPinned_of_valid (si : PinnedShoreInput l r) (hv : validTest (l := l) si.raw = true) :
    shoreToPinned D si = si.toPinned D ((validTest_raw si).mp hv).1 := by
  unfold shoreToPinned
  split
  · rfl
  · contradiction

theorem shoreToPinned_of_invalid (si : PinnedShoreInput l r)
    (hv : ¬ validTest (l := l) si.raw = true) :
    shoreToPinned D si = emptyPinned D := by
  unfold shoreToPinned
  split
  · contradiction
  · rfl

theorem shorePinnedValue_eq_ite (B : Fin l → Fin r → F.K) (κ : F.K)
    (hB : ∀ x y, B x y = κ * phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase x
        y)
    (si : PinnedShoreInput l r) :
    shorePinnedValue B si = if validTest (l := l) si.raw = true then
      κ ^ si.input.graph.edges.length * pinnedPhysicalValue D (shoreToPinned D si) else 0 := by
  by_cases hv : validTest (l := l) si.raw = true
  · obtain ⟨hs, compatible, agree⟩ := (validTest_raw si).mp hv
    rw [shoreToPinned_of_valid D si hv]
    simp only [hv, ite_true]
    exact shorePinnedValue_eq_pinnedPhysicalValue D si _ B κ hB compatible agree
  · simp only [hv, ite_false, Bool.false_eq_true]
    rw [validTest_raw] at hv
    by_cases hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore
    · by_cases compatible : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1
      · exact shorePinnedValue_eq_zero_of_pins B si fun h => hv ⟨hs, compatible, h⟩
      · push Not at compatible
        obtain ⟨p, hp, hne⟩ := compatible
        exact shorePinnedValue_eq_zero_of_pin B si hp hne
    · unfold IsProperShore at hs
      push Not at hs
      obtain ⟨e, he⟩ := hs
      exact shorePinnedValue_eq_zero_of_edge B si he

/-! ### The machine -/

abbrev N_pinnedShoreEval := BitEncoding.nat
private abbrev NP := N_pinnedShoreEval.prod N_pinnedShoreEval
abbrev ValueBits_pinnedShoreEval (K : ExactFieldPresentation) :=
  SymPlGH.Bridge.valueBitEncoding K.toValueCodecPresentation
private abbrev GraphWord := SymPlGH.Bridge.bitizedEncoding SymPlGH.TwoSorted.encodeGraphCode
  SymPlGH.TwoSorted.encodeGraphCode_injective
abbrev RowsBits_pinnedShoreEval := SymPlGH.listBitEncoding (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)
private abbrev LocalRows := PlanarHom.LocalListRecode.localListEncoding
    (PlanarHom.LocalListRecode.localListEncoding N_pinnedShoreEval)

theorem fp_shoreValid :
    FP (shoreBits l r) BitEncoding.bool (fun si : PinnedShoreInput l r => decide
        (validTest (l := l) si.raw = true)) :=
  ((fp_raw (l := l) (r := r)).comp (fp_validTest (l := l))).congr fun si => by simp

theorem shoreToPinned_graph_val (si : PinnedShoreInput l r) :
    (shoreToPinned D si).val.graph.val =
      if validTest (l := l) si.raw = true then numericCode si.raw else ⟨0, 0, []⟩ := by
  by_cases hv : validTest (l := l) si.raw = true
  · rw [shoreToPinned_of_valid D si hv]
    simp only [hv, ite_true]
    rw [numericCode_raw si ((validTest_raw si).mp hv).1]
    rfl
  · rw [shoreToPinned_of_invalid D si hv]
    simp only [hv, ite_false, Bool.false_eq_true]
    rfl

theorem shoreToPinned_rows (si : PinnedShoreInput l r) :
    (shoreToPinned D si).val.publicRecord.2 =
      if validTest (l := l) si.raw = true then rowsOf (l := l) si.raw else ([], []) := by
  by_cases hv : validTest (l := l) si.raw = true
  · rw [shoreToPinned_of_valid D si hv]
    simp only [hv, ite_true]
    rw [rowsOf_raw si D ((validTest_raw si).mp hv).1]
  · rw [shoreToPinned_of_invalid D si hv]
    simp only [hv, ite_false, Bool.false_eq_true]
    rfl

theorem fp_shoreGraph :
    FP (shoreBits l r)
      (BitEncoding.ofLocal (SymPlGH.Bridge.bitizedEncoding encodePlaneInput
          encodePlaneInput_injective))
      (fun si : PinnedShoreInput l r => (shoreToPinned D si).val.graph) := by
  have hnum := (fp_shoreValid (l := l) (r := r)).ite
      ((fp_raw (l := l) (r := r)).comp fp_numericCode)
    (fp_const _ (BitEncoding.ofLocal SymPlGH.TwoSorted.graphNumericEncoding)
      (⟨0, 0, []⟩ : SymPlGH.TwoSorted.GraphCode))
  have hpub := hnum.comp (FP.ofLocalProgram SymPlGH.TwoSorted.GraphCode.numericToPublicProgram)
  refine hpub.transportOutput fun si => ?_
  change (BitEncoding.ofLocal GraphWord).encode _ = (BitEncoding.ofLocal GraphWord).encode
    (shoreToPinned D si).val.graph.val
  rw [shoreToPinned_graph_val]
  simp only [Function.comp_apply, SymPlGH.TwoSorted.GraphCode.numericToPublicProgram_run]

theorem fp_rowsRecode :
    FP (N_pinnedShoreEval.list.list.prod N_pinnedShoreEval.list.list) (BitEncoding.ofLocal
        (SymPlGH.prodBitEncoding RowsBits_pinnedShoreEval RowsBits_pinnedShoreEval))
    (id : MarkRows × MarkRows → MarkRows × MarkRows) := by
  have h1 : FP N_pinnedShoreEval.list.list LocalRows (id : MarkRows → MarkRows) :=
    ((PlanarHom.ListMapMachines.fp_map N_pinnedShoreEval.list (PlanarHom.LocalListRecode.localListEncoding N_pinnedShoreEval) id
      (PlanarHom.LocalListRecode.fp_recode N_pinnedShoreEval)).comp
      (PlanarHom.LocalListRecode.fp_recode (PlanarHom.LocalListRecode.localListEncoding N_pinnedShoreEval))).congr
      fun rows => by simp
  have h := (((fp_fst _ _).comp h1).pair ((fp_snd _ _).comp h1)).comp
    (PlanarHom.LocalProductRecode.fp_recode LocalRows LocalRows)
  exact h.transportOutput fun _ => rfl

theorem fp_shoreRows :
    FP (shoreBits l r) (BitEncoding.ofLocal (SymPlGH.prodBitEncoding RowsBits_pinnedShoreEval RowsBits_pinnedShoreEval))
      (fun si : PinnedShoreInput l r => (shoreToPinned D si).val.publicRecord.2) := by
  have hrows := (fp_shoreValid (l := l) (r := r)).ite
      ((fp_raw (l := l) (r := r)).comp (fp_rowsOf (l := l)))
    (fp_const _ (N_pinnedShoreEval.list.list.prod N_pinnedShoreEval.list.list) ([], []))
  refine (hrows.comp fp_rowsRecode).congr fun si => ?_
  rw [shoreToPinned_rows]
  simp only [Function.comp_apply, id_eq]

theorem fp_shoreToPinned : FP (shoreBits l r) (BitEncoding.ofLocal (pinnedInputBits D))
    (shoreToPinned D) := by
  have hrec := ((fp_shoreGraph D).pair (fp_shoreRows D)).comp
    (PlanarHom.LocalProductRecode.fp_recode _ _)
  have hcert : FP (shoreBits l r)
      (BitEncoding.ofLocal (SymPlGH.BitEncoding.restrict canonicalRecordBits
          (FieldedRecordValid (pointedPinPresentation D))))
      (fun si => (shoreToPinned D si).val.certifiedRecord) :=
    hrec.transportOutput fun si => rfl
  have hfield := hcert.comp (FP.ofLocalProgram
      (certifiedRecordToFieldedProgram (pointedPinPresentation D)))
  refine hfield.transportOutput fun si => ?_
  simp only [Function.comp_apply, certifiedRecordToFieldedProgram_run,
      FieldedInput.certifiedRecord_toFieldedInput]
  rfl

/-- **Pinned evaluation with shores from pinned evaluation of the phased
block** (Section 48). If the pinned inputs of the phased block of `D`
are evaluated in polynomial time and `B = κ · M`, `M` the phased block, then
`B` has pinned one-face evaluation with shores. -/
theorem shorePinnedEvaluation_of_pinned (B : Fin l → Fin r → F.K) (κ : F.K)
    (hB : ∀ x y, B x y = κ * phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase x
        y)
    (h : FP (BitEncoding.ofLocal (pinnedInputBits D)) (BitEncoding.ofLocal (ValueBits_pinnedShoreEval F))
        (pinnedPhysicalValue D)) :
    ShorePinnedEvaluation F B := by
  rw [shorePinnedEvaluation_iff_fp]
  have hval : FP (shoreBits l r) (numberFieldEncoding F.planarHomBasis)
      (fun si => pinnedPhysicalValue D (shoreToPinned D si)) :=
    ((fp_shoreToPinned D).comp (h.comp (FP.ofLocalProgram
        (SymPlGH.GHStatement.ghPublicAnswerReader F)))).transportOutput
      fun _ => rfl
  have hpow : FP (shoreBits l r) (numberFieldEncoding F.planarHomBasis)
      (fun si : PinnedShoreInput l r => κ ^ si.raw.1.length) :=
    (((fp_raw (l := l) (r := r)).comp fp_recordEdges).comp
        (PlanarHom.ListUnaryLengthMachine.fp_length NP)).comp
      (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis κ)
  have hmul := (hpow.pair hval).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication
      F.planarHomBasis)
  refine ((fp_shoreValid (l := l) (r := r)).ite hmul (fp_const _ _ 0)).congr fun si => ?_
  rw [shorePinnedValue_eq_ite D B κ hB si]
  rfl

section Capstone

variable {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

/-- **Pinned one-face evaluation with shores of a sorted sheet** (Section 48; Section 11 with
terminals). Let `B = κ · M`
with `M` the phased block of `D`, under the conclusions of Theorem 11.1 at
the dephased split `K = χ ⊗ C`, with a conjugation and the square roots `√k`,
`k ≤ n²`, in the coefficient field. Then there is a lift whose two-power datum
(the retained block `C` with the projected degree fields) has a point frame
such that finite raw type of the point frame gives pinned evaluation with
shores of `B`. -/
theorem shorePinnedEvaluation_of_pointFrame (B : Fin l → Fin r → F.K) (κ : F.K)
    (hB : ∀ x y, B x y = κ * phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase x
        y)
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (conjugation : ∃ conj : F.K →+* F.K, ∀ z, F.complexEmbedding (conj z) = star
        (F.complexEmbedding z))
    (squareRoots : ∀ k ≤ n ^ 2, ∃ root : F.K,
      F.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale k) :
    ∃ (L : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D) (pinnedPalette D)) (s h : ℕ)
      (hpos : 0 < h)
      (leftRoots : ∀ mark : Fin (twoPowerPresentation D L).leftFields.length, ∀ x,
        (twoPowerPresentation D L).leftFields.get mark x = 0 ∨
          (twoPowerPresentation D L).leftFields.get mark x ^ h = 1)
      (rightRoots : ∀ mark : Fin (twoPowerPresentation D L).rightFields.length, ∀ y,
        (twoPowerPresentation D L).rightFields.get mark y = 0 ∨
          (twoPowerPresentation D L).rightFields.get mark y ^ h = 1),
      L.projectedBlock = C ∧
      (PointFrameFRT (twoPowerPresentation D L) h hpos leftRoots rightRoots s →
          ShorePinnedEvaluation F B) := by
  obtain ⟨L, s, h, hpos, leftRoots, rightRoots, core, hfp⟩ :=
    pinned_sorted_evaluation D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots
        innerRoots hadC
      oddRows oddColumns odd read parentPeriod roots laws finite conjugation squareRoots
  exact ⟨L, s, h, hpos, leftRoots, rightRoots, core,
      fun frt => shorePinnedEvaluation_of_pinned D B κ hB (hfp frt)⟩

end Capstone

end SymPlGH.Paper.Witnesses
