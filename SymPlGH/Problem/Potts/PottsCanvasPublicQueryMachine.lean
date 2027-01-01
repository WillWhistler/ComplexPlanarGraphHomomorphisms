module

public import SymPlGH.Problem.Potts.PottsCanvasHardnessQueries
public import PlanarHom.LocalListRecode
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine

/-!
# Public alphabet writer for Potts canvas query batches

The source list uses a binary length header and escaped elements. A
streaming recoder converts it to the framed list format, and the public
list serializer prints the exact bracketed challenge word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Bridge
open SymPlGH.Complexity

/-- The complete Potts canvas query batch for any accepting-path source
has a standard polynomial-time TM2 writer in the GH challenge encoding. -/
theorem pottsCountingSourceQueries_polytime
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (encodeList encodePlaneGraphInput)
      (pottsCountingSourceQueries M)) := by
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits BitEncoding.bits.encode
      (id : List Bool → List Bool)) :=
    ⟨decodeBitsPolytimeWitness⟩
  have hraw := fp_pottsCountingSourceQueries M
  have hlocal := PlanarHom.LocalListRecode.fp_recode publicInputBits
  have hpublic := framed_list_to_statement_polynomial_time
    publicInputBits.toFinEncoding encodePlaneGraphInput (fun _ => rfl)
  have h := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses
      (TM2OutputSize.comp_polytime_witnesses hsource hraw)
      hlocal)
    hpublic
  have hcode :
      SymPlGH.Statement.encodeList encodePlaneGraphInput =
        PlanarCounting.Statement.encodeList encodePlaneGraphInput := rfl
  rw [hcode] at h
  simpa [Function.comp_def, id] using h

end SymPlGH.GHStatement
