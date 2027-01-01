module

public import SymPlGH.Paper.DualEulerian

/-!
# Hardness on plane graphs with all degrees even

The problem of a presentation `P` on plane graphs all of whose degrees are
even takes the plane multigraph word of the general problem
(`encodeEvenPlaneInput`) and returns the value of `P` (`evenValue`). It is
hard in the sense of the challenge statement (`IsEvenTuringHard`) when every
counting problem has an exact adaptive oracle reduction to it, with the
challenge's word encodings.

A structured adaptive reduction to the even-degree value
(`EvenStructuredHard`) gives such a reduction
(`isEvenTuringHard_of_evenStructuredHard`). The construction is the one of
`StructuredAdaptiveFiniteQuery.toGHAdaptiveOracleReduction` for plane inputs:
the bit code of an even-degree input is the bit code of the underlying plane
input, and its public word is the public word of that plane input, so the
public query serializer of plane inputs serves for even-degree inputs
unchanged (`evenOption_to_public_polytime`). The other parts of the
reduction (recovery machine, answer bounds, correctness) depend only on the
answer field.

The consequence: if a symmetric Hadamard matrix `U` with unit diagonal and
entries roots of unity has slices that do not all commute, computing the
value of `U` on plane graphs with all degrees even is hard
(`isEvenTuringHard_of_noDual`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EvenPlaneHardness

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Reduction.Exact PlanarHom.Complexity
open SymPlGH.Paper.DualEulerian
open scoped Matrix

/-- **Hardness on plane graphs with all degrees even**, in the sense of the
challenge statement: every counting problem has a polynomial-time Turing
reduction (nonadaptive or adaptive) to the even-degree value of `P`, with
the plane multigraph word as query and the exact field word as answer. -/
def IsEvenTuringHard {q : ℕ} (P : Presentation q) : Prop :=
  PlanarCounting.Statement.IsTuringHard encodeEvenPlaneInput (encodeValue P.field) (evenValue P)

/-! ### The words of even-degree inputs -/

theorem evenGHBits_encode (x : EvenPlaneInput) :
    evenGHBits.toFinEncoding.encode x = publicInputBits.toFinEncoding.encode x.val := rfl

/-- Frame bodies of lists agree along a map that keeps every codeword. -/
theorem framedListBody_map {α β : Type} (e : SymPlGH.BitEncoding α) (e' : SymPlGH.BitEncoding β)
    (g : β → α) (h : ∀ x, e'.encode x = e.encode (g x)) (xs : List β) :
    framedListBody e' xs = framedListBody e (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [framedListBody, framedListElement, List.map_cons, h x, ih]

theorem evenList_encode (xs : List EvenPlaneInput) :
    (listBitEncoding evenGHBits.toFinEncoding).encode xs =
      (listBitEncoding publicInputBits.toFinEncoding).encode (xs.map Subtype.val) := by
  rw [listBitEncoding_encode_eq_body, listBitEncoding_encode_eq_body,
    framedListBody_map publicInputBits.toFinEncoding evenGHBits.toFinEncoding Subtype.val
      evenGHBits_encode]

theorem evenOption_encode (d : Option (List EvenPlaneInput)) :
    (optionBitEncoding (listBitEncoding evenGHBits.toFinEncoding)).encode d =
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).encode
        (d.map (List.map Subtype.val)) := by
  cases d with
  | none => rfl
  | some xs =>
    change true :: (listBitEncoding evenGHBits.toFinEncoding).encode xs =
      true :: (listBitEncoding publicInputBits.toFinEncoding).encode (xs.map Subtype.val)
    rw [evenList_encode]

theorem evenOption_word (d : Option (List EvenPlaneInput)) :
    encodeOption (encodeList encodeEvenPlaneInput) d =
      encodeOption (encodeList encodePlaneGraphInput) (d.map (List.map Subtype.val)) := by
  cases d with
  | none => rfl
  | some xs =>
    simp only [encodeOption, Option.map_some, encodeList, List.flatMap_map]
    rfl

/-- **The public query serializer for even-degree inputs**: the framed bit
code of an optional batch of even-degree inputs is converted to its public
option word in polynomial time. -/
theorem evenOption_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (optionBitEncoding (listBitEncoding evenGHBits.toFinEncoding)).encode
      (encodeOption (encodeList encodeEvenPlaneInput))
      (id : Option (List EvenPlaneInput) → Option (List EvenPlaneInput))) := by
  obtain ⟨machine⟩ := structuredGHOption_to_public_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro d
  have h := machine.outputsFun (d.map (List.map Subtype.val))
  simp only [id] at h ⊢
  rw [evenOption_encode, evenOption_word]
  exact h

theorem evenNextWord_length_le_framedSize (d : Option (List EvenPlaneInput)) :
    (encodeOption (encodeList encodeEvenPlaneInput) d).length ≤
      (optionBitEncoding (listBitEncoding evenGHBits.toFinEncoding)).size d := by
  rw [evenOption_word, SymPlGH.BitEncoding.size, evenOption_encode]
  exact ghNextWord_length_le_framedSize _

/-! ### From structured to official reductions -/

variable {q : ℕ} (P : Presentation q) {source : List Bool → ℕ}

/-- A fixed-field structured adaptive reduction to the even-degree value is
an adaptive oracle reduction under the challenge's encodings. -/
def toEvenAdaptiveOracleReduction
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding evenGHBits.toFinEncoding natBitEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding source (evenValue P)) :
    AdaptiveOracleReduction encodeEvenPlaneInput (encodeValue P.field) (evenValue P) source where
  next := reduction.next
  recover := reduction.recover
  roundPolynomial := reduction.roundPolynomial
  nextPolynomialTime := by
    have hinput := adaptivePublicGHInput_to_framed_polytime P.field
    have hcore := TM2OutputSize.comp_polytime_witnesses hinput reduction.nextProgram.polytime
    have hpublic := TM2OutputSize.comp_polytime_witnesses hcore evenOption_to_public_polytime
    have hrun : reduction.nextProgram.run = reduction.next := funext reduction.nextProgram_run
    simpa [Function.comp_def, id, hrun] using hpublic
  recoveryPolynomialTime := by
    have hinput := adaptivePublicGHInput_to_framed_polytime P.field
    have hcore := TM2OutputSize.comp_polytime_witnesses hinput reduction.recoveryProgram.polytime
    have hpublic := TM2OutputSize.comp_polytime_witnesses hcore ⟨naturalToStatementPolytimeWitness⟩
    have hrun : reduction.recoveryProgram.run = reduction.recover :=
      funext reduction.recoveryProgram_run
    have hnat : SymPlGH.Statement.encodeNat = PlanarCounting.Statement.encodeNat := rfl
    rw [hnat] at hpublic
    simpa [Function.comp_def, id, hrun] using hpublic
  queryLengthBound := by
    obtain ⟨bound, hbound⟩ := reduction.queryBitBound
    refine ⟨bound, ?_⟩
    intro input round hround
    have hround' : round < reduction.roundPolynomial.eval (bitstringEncoding.size input) := by
      simpa only [bitstringEncoding_size] using hround
    calc
      _ ≤ (optionBitEncoding (listBitEncoding evenGHBits.toFinEncoding)).size
            (reduction.next (input,
              PlanarCounting.Statement.adaptiveAnswerTrace reduction.next
                (evenValue P) input round)) := evenNextWord_length_le_framedSize _
      _ ≤ bound.eval (bitstringEncoding.size input) := by
        rw [ghAdaptiveTrace_eq_structured]
        exact hbound input round hround'
      _ = bound.eval input.length := by simp
  responseLengthBound := by
    obtain ⟨answerBound, hanswerBound⟩ :=
      (ghFieldHistoryToPublic P.field).outputSize.exists_polynomial_majorant
    obtain ⟨responseBound, hresponseBound⟩ := reduction.responseBitBound
    refine ⟨answerBound.comp responseBound, ?_⟩
    intro input round hround
    let batches := PlanarCounting.Statement.adaptiveAnswerTrace
      reduction.next (evenValue P) input round
    have hround' : round ≤ reduction.roundPolynomial.eval (bitstringEncoding.size input) := by
      simpa only [bitstringEncoding_size] using hround
    have hresponse :
        (listBitEncoding (listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)).size
            batches ≤ responseBound.eval input.length := by
      dsimp [batches]
      rw [ghAdaptiveTrace_eq_structured]
      simpa only [bitstringEncoding_size] using hresponseBound input round hround'
    calc
      _ ≤ (listBitEncoding (listBitEncoding
          (valueBitEncoding P.field.toValueCodecPresentation))).size batches :=
        ghAnswerWord_length_le_framedSize P.field batches
      _ = (listBitEncoding (listBitEncoding
          (valueBitEncoding P.field.toValueCodecPresentation))).size
            ((ghFieldHistoryToPublic P.field).run batches) := by simp
      _ ≤ answerBound.eval
            ((listBitEncoding (listBitEncoding
              (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)).size
                batches) := hanswerBound batches
      _ ≤ answerBound.eval (responseBound.eval input.length) :=
        (polynomial_eval_mono answerBound) hresponse
      _ = (answerBound.comp responseBound).eval input.length := by simp
  correct := by
    intro input
    have h := reduction.correct input
    rw [reduction.rounds_eq, bitstringEncoding_size] at h
    simpa only [ghAdaptiveTrace_eq_structured] using h

/-- **Structured hardness on even-degree graphs is hardness in the sense of
the challenge statement.** -/
theorem isEvenTuringHard_of_evenStructuredHard (h : EvenStructuredHard P) :
    IsEvenTuringHard P := by
  intro problem
  obtain ⟨reduction⟩ := h problem
  exact Or.inr ⟨toEvenAdaptiveOracleReduction P reduction⟩

/-- Hardness of `P ⊗ [[1, -1], [-1, 1]]` gives hardness of `P` on plane
graphs with all degrees even. -/
theorem isEvenTuringHard_of_selector (h : IsTuringHard (selectorPresentation P)) :
    IsEvenTuringHard P :=
  isEvenTuringHard_of_evenStructuredHard P (evenStructuredHard_of_selector P h)

variable {m : ℕ} (U : Presentation m)

/-- **The problem of a symmetric Hadamard matrix without a dual on Eulerian
plane graphs is hard**: if `U` is symmetric with unit diagonal, entries roots
of unity and `U Uᴴ = m I`, and its slices do not all commute, then computing
the value of `U` on plane graphs all of whose degrees are even is hard in
the sense of the challenge statement. Moreover the value of
`U ⊗ [[1, -1], [-1, 1]]` is `2^|V|` times the value of `U` on such graphs
and `0` on the others, and its problem is hard. -/
theorem isEvenTuringHard_of_noDual
    (hroot : ∀ a b, ∃ n, 0 < n ∧ complexMatrix U a b ^ n = 1)
    (hhad : complexMatrix U * (complexMatrix U)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hdiag : ∀ a, U.interaction.table a a = 1)
    (nodual : ¬ ∀ c d, Commute (Hardness.Ordinary.Channel.slice (complexMatrix U) c)
      (Hardness.Ordinary.Channel.slice (complexMatrix U) d)) :
    IsEvenTuringHard U ∧
      (∀ input : PlaneGraphInput, value (selectorPresentation U) input =
        if GraphCode.EvenDegree input.val (Classical.choose input.property) then
          (2 : U.field.K) ^ input.val.vertices * value U input else 0) ∧
      IsTuringHard (selectorPresentation U) := by
  obtain ⟨hval, hsel, hev⟩ := evenStructuredHard_of_noDual U hroot hhad hdiag nodual
  exact ⟨isEvenTuringHard_of_evenStructuredHard U hev, hval, hsel⟩

end SymPlGH.Paper.EvenPlaneHardness
