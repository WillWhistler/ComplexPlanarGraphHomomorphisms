module

public import SymPlGH.Paper.Witnesses.OrdinaryPinProgram
public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Paper.Witnesses.OrdinaryPinPlanar

/-!
# Pinned evaluation of ordinary sheets with a nonzero odd moment

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. Let `M` be an ordinary sheet with
a lift whose normalization has a nonzero odd moment, and suppose the library of `M` with the class
indicators `1_{C_i}` as freely placed fields has finite type (`ClassIndicatorFRT`). Then the
pinned value `Z_M(G; τ)` is computed in polynomial time, for any number of pins at any vertices
(`pinnedOneFaceEvaluation_of_oddMoment`, `pinnedSheetEvaluation_ordinary_of_oddMoment`).

The algorithm attaches a private leaf at every pinned vertex of odd degree and loops at every
vertex, and evaluates the twin extension `P♯`, in which the loops place the class indicators; its
ordinary problem is in FP by the evaluator of Theorem 17.1, since its finite raw type follows from
the test. The pinned value is the value of `P♯` divided by the factors `κ_v`, read back in the
coefficient field. Inconsistent pins give zero.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity
open SymPlGH.Assembly SymPlGH.Evaluation.Parity SymPlGH.Hardness.Ordinary
open scoped BigOperators

variable {q : ℕ}

/-- The records of pinned inputs. -/
def IsPinRecord (q : ℕ) (s : MixedCode × List (ℕ × ℕ)) : Prop :=
  ∃ input : PinnedFaceInput q, s = (input.graph.toPlanarHomMixedCode, input.pinPairs)

/-- The value of a presentation on a valid plane code is the weighted value with weight one. -/
theorem value_eq_weightedValue {q' : ℕ} (P' : Presentation q')
    (g : PlanarCounting.Statement.GraphCode) (hg : g.Valid)
    (hp : (g.toGraph hg).IsPlane) :
    value P' ⟨g, hg, hp⟩ =
      weightedValue (g.toGraph hg) (Matrix.of P'.interaction.table) (fun _ _ => 1) := by
  classical
  unfold value weightedValue
  simp only [Finset.prod_const_one, one_mul]
  rfl

/-! ### The test with products of fields -/

/-- The products of class indicators: the fields `∏_{i ∈ l} 1_{C_i}` for lists `l` of classes,
the field one included. These are the fields placed freely in Section 17 with the extra
fields `1_{C_i}`, a product of fields being placed at one vertex. -/
def classIndicatorProducts {Q C K : Type} [DecidableEq C] [Field K] (a : Q → C) : Set (Q → K) :=
  {u | ∃ l : List C, u = fun x => (l.map fun i => if a x = i then (1 : K) else 0).prod}

theorem classIndicatorFields_subset_products {Q C K : Type} [Fintype Q] [Fintype C]
    [DecidableEq C] [Field K] (a : Q → C) :
    classIndicatorFields (K := K) a ⊆ classIndicatorProducts a := by
  rintro u (rfl | ⟨i, rfl⟩)
  · exact ⟨[], by funext x; simp⟩
  · exact ⟨[i], by funext x; simp⟩

theorem fieldedFRT_mono {Q K : Type} [Fintype Q] [Field K] {A : Matrix Q Q K} {F F' : Set (Q → K)}
    (hF : F ⊆ F') (h : FieldedFRT A F') : FieldedFRT A F := by
  intro n m occ hocc
  refine (h n m occ hocc).subset (Set.image_mono (Set.image_mono ?_))
  rintro f ⟨V, E, hV, hE, G, hG, ω, hω, rfl⟩
  exact ⟨V, E, hV, hE, G, hG, ω, fun v => hF (hω v), rfl⟩

/-- **The test of Section 48** (finite type of the library of `M` with the freely placed
fields `1_{C_i}` of all classes, products of fields allowed at a vertex) gives finite type with
the class indicators. -/
theorem classIndicatorFRT_of_products {Q C K : Type} [Fintype Q] [Fintype C] [DecidableEq C]
    [Field K] {A : Matrix Q Q K} {a : Q → C} (h : FieldedFRT A (classIndicatorProducts a)) :
    ClassIndicatorFRT A a :=
  fieldedFRT_mono (classIndicatorFields_subset_products a) h

theorem evaluate_congr {C R : Type} [Fintype C] [CommSemiring R] {b u : ℕ} {g g' : MixedCode}
    (e : g = g') (h : g.Valid b u) (h' : g'.Valid b u) (M : Fin b → Matrix C C R)
    (U : Fin u → C → R) (w : C → R) :
    MixedCode.evaluate g h M U w = MixedCode.evaluate g' h' M U w := by
  subst e; rfl

section Pipeline

variable {P : Presentation q}
  {L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)}
  (R : PinField P L) (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)

theorem rawCode_planarValid (s : {s // IsPinRecord q s}) :
    (rawCode (pinS R odd) s.1.1 s.1.2).PlanarValid 1 0 := by
  obtain ⟨input, hs⟩ := s.2
  rw [hs, rawCode_record]
  exact (PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode_planarValid_iff _
    (pendantCode_valid _ input.valid _ _)).mpr (pendantCode_isPlane _ input.valid input.is_plane _ _)

/-- The value of `P♯` on the augmented code of a record. -/
def recordValue (s : {s // IsPinRecord q s}) : R.F.K :=
  MixedCode.evaluate (rawCode (pinS R odd) s.1.1 s.1.2) (rawCode_planarValid R odd s).1
    (fun _ : Fin 1 => (pinPresentation R).interaction.table) (fun u : Fin 0 => Fin.elim0 u)
    (fun _ => 1)

theorem fp_recordValue (alg : HasPolynomialTimeAlgorithm (pinPresentation R)) :
    FP (recordBits.restrict (IsPinRecord q)) (numberFieldEncoding R.F.planarHomBasis)
      (recordValue R odd) := by
  have hcode : FP (recordBits.restrict (IsPinRecord q)) MixedCode.encoding
      (fun s => rawCode (pinS R odd) s.1.1 s.1.2) :=
    FP.transportInput (ea := recordBits.restrict (IsPinRecord q)) Subtype.val (fun _ => rfl)
      (fp_rawCode (pinS R odd))
  have hpromise : FP (recordBits.restrict (IsPinRecord q))
      (BitEncoding.bits.restrict (MixedCode.PlanarInput 1 0))
      (fun s => ⟨MixedCode.encoding.encode (rawCode (pinS R odd) s.1.1 s.1.2),
        (MixedCode.planarInput_encode_iff 1 0 _).mpr (rawCode_planarValid R odd s)⟩) :=
    hcode.transportOutput fun _ => rfl
  have heval := planarHomMixed_inFP_of_public (pinPresentation R) alg
  exact (hpromise.comp heval).transportOutput fun s =>
    MixedCode.evaluationValue_encode _ _ _ _ _ (rawCode_planarValid R odd s).1

/-- The pinned value computed from a record, in the field of the extension. -/
def recordAnswer (s : {s // IsPinRecord q s}) : R.F.K :=
  if pinsClash s.1.2 then 0
  else recordValue R odd s / rawFactors (pinS R odd) s.1.1 s.1.2

theorem fp_recordAnswer (alg : HasPolynomialTimeAlgorithm (pinPresentation R)) :
    FP (recordBits.restrict (IsPinRecord q)) (numberFieldEncoding R.F.planarHomBasis)
      (recordAnswer R odd) := by
  have hclash : FP (recordBits.restrict (IsPinRecord q)) BitEncoding.bool
      (fun s => decide (pinsClash s.1.2 = true)) :=
    (FP.transportInput (ea := recordBits.restrict (IsPinRecord q)) Subtype.val (fun _ => rfl)
      ((PairProjectionMachines.fp_snd MixedCode.encoding pinPairBits.list).comp
        fp_pinsClash)).congr fun s => by simp
  have hfac : FP (recordBits.restrict (IsPinRecord q)) (numberFieldEncoding R.F.planarHomBasis)
      (fun s => rawFactors (pinS R odd) s.1.1 s.1.2) :=
    FP.transportInput (ea := recordBits.restrict (IsPinRecord q)) Subtype.val (fun _ => rfl)
      (fp_rawFactors R.F.planarHomBasis (pinS R odd))
  have hdiv := ((fp_recordValue R odd alg).pair hfac).comp
    (PlanarHom.FixedFieldArithmetic.fp_division R.F.planarHomBasis)
  exact (hclash.ite (fp_const _ _ 0) hdiv).congr fun s => by
    unfold recordAnswer
    by_cases h : pinsClash s.1.2 <;> simp [h]

/-- **The answer on the record of an input** is the pinned value read in the field of the
extension. -/
theorem recordAnswer_record (input : PinnedFaceInput q) :
    recordAnswer R odd ⟨(input.graph.toPlanarHomMixedCode, input.pinPairs), input, rfl⟩ =
      R.ι (pinnedValue P input) := by
  unfold recordAnswer
  rw [pinsClash_eq, rawConsistent_record]
  by_cases h : input.Consistent
  · rw [decide_eq_true h]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hv : recordValue R odd ⟨(input.graph.toPlanarHomMixedCode, input.pinPairs), input, rfl⟩ =
        pinFactors R odd input * R.ι (pinnedValue P input) := by
      rw [pinnedValue_mul_pinFactors R odd input h]
      have hplane := pendantCode_isPlane _ input.valid input.is_plane (oddAtt input)
        (pinLoops input (pinS R odd))
      have he := value_eq_planarHomMixed (pinPresentation R)
        ⟨pinCode R odd input, pinCode_valid R odd input, hplane⟩
      have hw := value_eq_weightedValue (pinPresentation R) (pinCode R odd input)
        (pinCode_valid R odd input) hplane
      unfold recordValue
      exact ((evaluate_congr (rawCode_record input (pinS R odd)) _ _ _ _ _).trans he.symm).trans hw
    rw [hv, rawFactors_record]
    field_simp [pinFactors_ne_zero R odd input]
  · rw [decide_eq_false h]
    simp only [Bool.not_false, ite_true]
    rw [pinnedValue_eq_zero P input h, map_zero]

end Pipeline

/-- The records of pinned inputs, as words of the input. -/
abbrev PinRecordWord (q : ℕ) :=
  {r : PlanarCounting.Statement.GraphCode ×
      (List (List (ℕ × Bool)) × ((ℕ × Bool) × List (ℕ × ℕ))) //
    ∃ input : PinnedFaceInput q, r = input.record}

/-- The multigraph code and the pins read from the record of an input. -/
def parseRecord (r : PinRecordWord q) : {s // IsPinRecord q s} :=
  ⟨(r.val.1.toPlanarHomMixedCode, r.val.2.2.2), by
    obtain ⟨input, h⟩ := r.2
    exact ⟨input, by rw [h]; rfl⟩⟩

theorem parseRecord_polytime : Nonempty (Turing.TM2ComputableInPolyTime
    (fun r : PinRecordWord q => recordWord r.val)
    (recordBits.restrict (IsPinRecord q)).toFinEncoding.encode (parseRecord (q := q))) :=
  tm2_pullback pinnedRecord_parse_polytime Subtype.val (fun _ => rfl) (fun _ => rfl)

theorem parseRecord_record (input : PinnedFaceInput q) :
    parseRecord ⟨input.record, input, rfl⟩ =
      ⟨(input.graph.toPlanarHomMixedCode, input.pinPairs), input, rfl⟩ := rfl

/-- **Pinned evaluation of an ordinary sheet with a nonzero odd moment** (Section 48).
If the normalized lift of `M` has a nonzero odd moment and the library of `M` with the class
indicators as freely placed fields has finite type, then the pinned value `Z_M(G; τ)` of a
connected plane multigraph is computed in polynomial time, for any number of pins at any
vertices, in particular at vertices of one face. -/
theorem pinnedOneFaceEvaluation_of_oddMoment (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)
    (test : ClassIndicatorFRT (Matrix.of P.interaction.table) L.rowClass) :
    PinnedOneFaceEvaluation P := by
  obtain ⟨R⟩ := exists_pinField P L
  have alg := hasPolynomialTimeAlgorithm_pinPresentation R
    SymPlGH.Paper.FiniteType.typedParityEvaluation odd test
  obtain ⟨ret, hret, hfp⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis R.F.planarHomBasis R.ι.toLinearMap R.ι.injective
  have hanswer : FP (recordBits.restrict (IsPinRecord q))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun s => ret (recordAnswer R odd s)) :=
    (fp_recordAnswer R odd alg).comp hfp
  have h1 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    (parseRecord_polytime (q := q)) hanswer
  have h2 := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses h1
    P.field.planar_hom_answer_writer
  have hvalue : ∀ input : PinnedFaceInput q,
      pinnedValue P input = ret (recordAnswer R odd (parseRecord ⟨input.record, input, rfl⟩)) := by
    intro input
    rw [parseRecord_record, recordAnswer_record]
    exact (hret _).symm
  exact tm2_pullback h2 (fun input : PinnedFaceInput q => ⟨input.record, input, rfl⟩)
    (fun input => encodePinnedFaceInput_eq_record input)
    (fun input => congrArg (encodeValue P.field) (hvalue input))

/-- **Pinned evaluation of the ordinary sheet** (for the one-face theorem of Section 48), under finite type of the
library with the class indicators. -/
theorem pinnedSheetEvaluation_ordinary_of_oddMoment (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)
    (test : ClassIndicatorFRT (Matrix.of P.interaction.table) L.rowClass) :
    PinnedSheetEvaluation (.ordinary P) :=
  pinnedOneFaceEvaluation_of_oddMoment P L odd test

/-- **Pinned evaluation of an ordinary sheet with a nonzero odd moment, under the test of
Section 48**: finite type of the library of `M` with the class indicators of all classes
as freely placed fields, products of fields allowed at a vertex. -/
theorem pinnedSheetEvaluation_ordinary_of_products (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (odd : ∃ a n, Odd n ∧ liftMoment (normalizeLift L) a n ≠ 0)
    (test : FieldedFRT (Matrix.of P.interaction.table) (classIndicatorProducts L.rowClass)) :
    PinnedSheetEvaluation (.ordinary P) :=
  pinnedSheetEvaluation_ordinary_of_oddMoment P L odd (classIndicatorFRT_of_products test)

end SymPlGH.Paper.Witnesses
