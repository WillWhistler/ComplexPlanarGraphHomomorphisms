module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMatePassage
public import SymPlGH.Evaluation.Odd.Record.Support.SupportMateLeft

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate relation of the right support map

Lemma 15.17 (the operator algebra of a
piece).

At a fused datum the map of the right support is `ψ_j = (i_b^† ⊗ i_{b^v}^†) A` (`FusedCoordsAt.psiR`). Its adjoint is
its mate for the copairings of the two letter algebras, the copairing of `V` compressed on its first leg by the support
projection `Q`:

`(ψ_j^† ⊗ 1) μ_b^† η_b = (Q ⊗ ψ_j) μ_V^† η_V` (`FusedCoordsAt.psiR_copair`).

Proof. The identifications `i_b`, `i_{b^v}` are unitary and carry the copairing of `[b, b^v]` to the copairing of the
fused letter in wire coordinates (`FusedCoordsAt.isoPair_physCopair`). Conjugating by them, the relation becomes the
mate relation of `A` (`RecordDatum.wireA_mate`), from the unit flip of the passage of the support letter past `V^v`
(`SupportPassages.UnitFlip`).

Between the letter algebras compressed by their grade-zero projections both sides are `(Q ⊗ ψ_j) c_V`
(`FusedCoordsAt.psiR_copair_compressed`): the compressed copairings are the copairings compressed on both legs
(`RecordDatum.oadj_compress_copair`) and the map of the piece absorbs the projections. On the ranges of a
verification component this is the hypothesis `hCj` of `VWord.letterSupportsOfPieces` (`VWord.psiR_ranges_copair`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)
  {Q : (R.adjoinWire W).OMap [wire, wireDual] [wire, wireDual]} (P : SupportPassages (laws := laws) hW Q)

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))
local notation "Tb" => [wemb b, wemb (R.dual b)]
local notation "T4" => [wemb b, wemb (R.dual b), wemb b, wemb (R.dual b)]
local notation "𝐈" => otensor xl F.isoW (F.isoWD)
local notation "𝐈d" => otensor xl (oadj xl F.isoW) (oadj xl (F.isoWD))
local notation "𝐀" => wireA (laws := laws) hW P.pD
local notation "𝐁" => wireB (laws := laws) hW
local notation "ℓ₂" => ([wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₄" => ([wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₆" => ([wireDual, wire, wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₈" => ([wireDual, wire, wireDual, wire, wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "ℓ₄b" => [wireDual, wire, wireDual, wire, wemb b, wemb (R.dual b)]
local notation "h₂" => ([wire, wireDual] : List (Fin (R.letters + 2)))
local notation "h₄" => ([wire, wireDual, wire, wireDual] : List (Fin (R.letters + 2)))
local notation "h₆" => ([wire, wireDual, wireDual, wire, wireDual, wire] : List (Fin (R.letters + 2)))
local notation "h₂b" => [wire, wireDual, wemb b, wemb (R.dual b)]
local notation "μV" => wireMulV (laws := laws) hW
local notation "ηV" => wireCupV (laws := laws) hW
local notation "𝐐𝐐" => otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
  (u' := [wire, wireDual]) (v' := [wire, wireDual]) Q Q
local notation "𝐐₁" => otensor (adjoinWire_laws laws hW) (u := [wire, wireDual]) (v := [wire, wireDual])
  (u' := [wire, wireDual]) (v' := [wire, wireDual]) Q (oid (adjoinWire_laws laws hW) [wire, wireDual])
local notation "𝐜" => ocomp (adjoinWire_laws laws hW) (u := []) (v := [wire, wireDual])
  (w := [wire, wireDual, wire, wireDual]) (oadj (adjoinWire_laws laws hW) (wireMulV (laws := laws) hW))
  (wireCupV (laws := laws) hW)

/-- `ψ_j` is a bimodule map. -/
theorem obimod_psiR : (R.adjoinWire W).OBimod xl (F.psiR P.pD) :=
  obimod_ocomp (obimod_otensor (obimod_oadj _ F.isoW_bimod) (obimod_oadj _ (F.isoWD_bimod)))
    (obimod_wireA (laws := laws) (hW := hW) P.bimod_dual)

local notation "μb" => wembMul (laws := laws) hW b
local notation "ηb" => wembCup (laws := laws) hW b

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
