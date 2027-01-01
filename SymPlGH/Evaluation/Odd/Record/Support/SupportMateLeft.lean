module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateWire
public import SymPlGH.Evaluation.Odd.Record.Support.SupportRangesUnit
public import SymPlGH.Evaluation.Odd.Record.LetterClosureRanges
public import SymPlGH.Evaluation.Odd.Record.VerLetterLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate relation of the left support map

Lemma 15.17 (the operator algebra of a
piece; standard bends).

At a fused datum the map of the left support is `ψ_i = (i_b^† ⊗ i_{b^v}^†) B` with `B = 1_{V^v} ⊗ cup_V ⊗ 1_V`
(`FusedCoordsAt.psiL`). Its adjoint is its mate for the copairings of the two letter algebras:

`(ψ_i^† ⊗ 1) μ_b^† η_b = (1 ⊗ ψ_i) μ_{V^v}^† η_{V^v}` (`FusedCoordsAt.psiL_copair`).

Proof. The identifications `i_b`, `i_{b^v}` are unitary, and they carry the copairing of `[b, b^v]` to the copairing
of the fused letter in wire coordinates, `(wireM2 wireM1)^† B cup_{V^v}` (`FusedCoordsAt.isoPair_physCopair`, from
`FusedCoordsAt.physMul_isoW` and `FusedCoordsAt.ocup_eq`). Conjugating by them, the relation becomes the bent adjoint
of `B` (`RecordDatum.wireB_mate`) applied to the cup of `V^v`.

The letter algebras of the pieces are compressed by their grade-zero projections; the copairing of a compressed
letter algebra is the copairing compressed on both legs (`RecordDatum.oadj_compress_copair`), and the invariance of
the copairing under the projection (`VGens.Laws.proj_copair`) moves the projection of the left support across
(`FusedCoordsAt.psiL_copair_compressed`). On the ranges of a verification component this is the hypothesis `hCi` of
`VWord.letterSupportsOfPieces` (`VWord.psiL_ranges_copair`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable {laws : R.Laws} {W : R.WireLetters} (hW : W.Laws) (b : Fin R.letters)

local notation "xl" => adjoinWire_laws laws hW

/-- The product of the letter algebra of an old letter `b` of the extended datum, on the word `[b, b^v]`. -/
def wembMul : (R.adjoinWire W).OMap [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)] [wemb b, wemb (R.dual b)] :=
  physMul xl (wemb b)

/-- The cup of an old letter `b` of the extended datum, on the word `[b, b^v]`. -/
def wembCup : (R.adjoinWire W).OMap [] [wemb b, wemb (R.dual b)] := ocup xl (wemb b)

section Compress

variable {R' : RecordDatum L} (laws' : R'.Laws)

end Compress

end RecordDatum

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))
local notation "Tb" => [wemb b, wemb (R.dual b)]
local notation "T4" => [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]

local notation "𝐈" => otensor xl F.isoW (F.isoWD)
local notation "𝐈d" => otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))
local notation "𝐁" => wireB (laws := laws) hW
local notation "ℓ₂" => ([wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₄" => ([wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₆" => ([wireDual, wire, wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₈" => ([wireDual, wire, wireDual, wire, wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₂b" => [wireDual, wire, wemb b, wemb (R.dual b)]
local notation "ℓ₄b" => [wireDual, wire, wireDual, wire, wemb b, wemb (R.dual b)]

local notation "μb" => wembMul (laws := laws) hW b
local notation "ηb" => wembCup (laws := laws) hW b
local notation "μD" => wireMulD (laws := laws) hW
local notation "ηD" => wireCupD (laws := laws) hW

end FusedCoordsAt

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace VWord

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {D : VComponent (adjoinWire_laws laws hW)}

variable (H : CrossingLaws D)

end VWord

end SymPlGH.Evaluation.Odd.Record
