module

public import SymPlGH.Problem.AdaptivePublicToStructured
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# A truth-table GH query batch as one adaptive round

The adaptive input parser discards the unused answer history. The public
truth-table query machine prints its batch; the framed-list scanner, option
constructor and public serializer print the exact adaptive next-round word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- The single adaptive round of a truth-table reduction: the queries of the source word. -/
def truthTableNext
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source)
    (pair : List Bool × List (List P.field.K)) :
    Option (List PlaneGraphInput) :=
  some (initial.queries pair.1)

/-- The one-round query function has a standard public adaptive TM2. -/
theorem TruthTableReduction.ghAdaptiveNext_polytime
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput (encodeValue P.field))
      (encodeOption (encodeList encodePlaneGraphInput))
      (truthTableNext P initial)) := by
  let fieldBits :=
    (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
  let historyBits := listBitEncoding (listBitEncoding fieldBits)
  have hinput := adaptivePublicGHInput_to_framed_polytime P.field
  have hfirst := TM2OutputSize.comp_polytime_witnesses
    hinput (projectFirst bitstringEncoding historyBits).polytime
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode encodeBits
      (id : List Bool → List Bool)) := by
    let witness := encodeBitsPolytimeWitness
    refine ⟨{ witness with outputsFun := ?_ }⟩
    intro bits
    have hcode : SymPlGH.Statement.encodeBits = encodeBits := rfl
    simpa only [bitstringEncoding_encode, hcode, id_eq] using
      witness.outputsFun bits
  have hqueries := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses hfirst hsource)
    initial.queriesPolynomialTime
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hqueries
    (statement_wrapped_list_to_framed_polynomial_time
      encodePlaneGraphInput encodePlaneGraphInput_injective
      wrapped_encodePlaneGraphInput)
  let queryBits := listBitEncoding publicInputBits.toFinEncoding
  have hsome := TM2OutputSize.comp_polytime_witnesses
    hframed (optionSome queryBits).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hsome structuredGHOption_to_public_polytime
  have hfun :
      (id ∘ (optionSome queryBits).run ∘ id ∘ initial.queries ∘
        id ∘ (projectFirst bitstringEncoding historyBits).run ∘ id) =
        truthTableNext P initial := by
    funext pair
    rfl
  rw [hfun] at hpublic
  exact hpublic

end SymPlGH.GHStatement
