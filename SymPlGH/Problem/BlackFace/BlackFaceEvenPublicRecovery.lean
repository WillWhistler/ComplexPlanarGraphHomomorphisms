module

public import SymPlGH.Problem.BlackFace.BlackFaceEvenPublicSeed
public import SymPlGH.Problem.BlackFace.BlackFaceEdgelessRouting
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Query recovery on the original marked even-degree language

The numerical checkerboard seed is chosen when there is
an edge. The isolated-point evaluator handles an empty edge word
without calling the oracle. Both branches read the original mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Reduction.Exact
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev F_blackFaceEvenPublicRecovery := P.field.toValueCodecPresentation
abbrev BlackFaceEvenPublicRecovery.V := valueBitEncoding (F_blackFaceEvenPublicRecovery (P := P))
open BlackFaceEvenPublicRecovery
private abbrev A := listBitEncoding (V (P := P))
private abbrev I := fieldedEvenInputBits R
private abbrev Pair := prodBitEncoding (I R) (A (P := P))

private abbrev Empty (input : FieldedEvenInput R) := input.val.graph.val.edges = []
private abbrev Live (input : FieldedEvenInput R) := 0 < input.val.graph.val.edges.length
private abbrev emptyBits := BitEncoding.restrict (I R) (Empty R)
private abbrev emptyPair (data : FieldedEvenInput R × List (F_blackFaceEvenPublicRecovery (P := P)).K) := Empty R data.1
private abbrev livePair (data : FieldedEvenInput R × List (F_blackFaceEvenPublicRecovery (P := P)).K) := Live R data.1

private def test : Program (FieldedEvenInput R) Bool (I R) boolBitEncoding :=
  (fieldedCheckerboardEdgelessTest P).comp (Program.eraseSubtype (fieldedInputBits P) (FieldedEvenLaw R))

private theorem test_run (input : FieldedEvenInput R) :
    (test R).run input = true ↔ Empty R input := fieldedCheckerboardEdgelessTest_run P input.val

private theorem empty_or_live (input : FieldedEvenInput R) : Empty R input ∨ Live R input := by
  by_cases empty : Empty R input
  · exact Or.inl empty
  · exact Or.inr (Nat.pos_of_ne_zero (fun zero => empty (List.length_eq_zero_iff.mp zero)))

private def branch :
    Program (FieldedEvenInput R) ({x // Empty R x} ⊕ FieldedEvenEdgefulInput R)
      (I R) (sumBitEncoding (emptyBits R) (fieldedEvenEdgefulInputBits R)) :=
  checkerboardTaggedProgram (Program.identity (I R)) (test R) (Empty R) (Live R) (test_run R) (empty_or_live R)

private def branchPair :
    Program (FieldedEvenInput R × List (F_blackFaceEvenPublicRecovery (P := P)).K) (Subtype (emptyPair R) ⊕ Subtype (livePair R))
      (Pair R) (sumBitEncoding (BitEncoding.restrict (Pair R) (emptyPair R))
        (BitEncoding.restrict (Pair R) (livePair R))) :=
  checkerboardTaggedProgram (Program.identity (Pair R))
    ((test R).comp (projectFirst (I R) A)) (emptyPair R) (livePair R)
    (fun x => test_run R x.1) (fun x => empty_or_live R x.1)

private def recoverEmpty :
    Program (Subtype (emptyPair R)) (F_blackFaceEvenPublicRecovery (P := P)).K
      (BitEncoding.restrict (Pair R) (emptyPair R)) V :=
  ((fieldedIsolatedRowsProgram P).comp
    ((Program.eraseSubtype (fieldedInputBits P) (FieldedEvenLaw R)).comp (projectFirst (I R) A))).restrictInput

variable {Target : Type} {targetBits : BitEncoding Target} {targetValue : Target → P.field.K}
    (native : StructuredFiniteQuery (evenCheckerboardInputBits R) targetBits V V
      (fun input : EvenCheckerboardInput R => fieldedValue P input.val.source) targetValue)

private abbrev edgeful := native.precomposeInput (fieldedEvenCheckerboardSeedProgram R)

private def recoverLive :
    Program (Subtype (livePair R)) (F_blackFaceEvenPublicRecovery (P := P)).K (BitEncoding.restrict (Pair R) (livePair R)) V :=
  let read := (edgeful R native).recoveryProgram
  let place (x : Subtype (livePair R)) := (⟨x.val.1,x.property⟩,x.val.2)
  Program.ofPolytime _ _ (read.run ∘ place)
    (PolytimeComputable.transport_encoding (inputMap := place) (function := read.run ∘ place)
      (fun _ => rfl) (fun _ => rfl) read.polytime)

private def queries :
    Program (FieldedEvenInput R) (List Target) (I R) (listBitEncoding targetBits) :=
  (twoWaySumProgram (constant (emptyBits R) (listBitEncoding targetBits) [])
    (edgeful R native).queryProgram).comp (branch R)

private def recover :
    Program (FieldedEvenInput R × List (F_blackFaceEvenPublicRecovery (P := P)).K) (F_blackFaceEvenPublicRecovery (P := P)).K (Pair R) V :=
  (twoWaySumProgram (recoverEmpty R) (recoverLive R native)).comp (branchPair R)

end SymPlGH.Record
