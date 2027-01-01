module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTable
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerJoin
public import SymPlGH.Evaluation.Odd.Record.NeutralWord
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

/-!
# Placements of states of a letter-algebra word and the restricted passage

Lemma 15.24 (the cut members: generator joins, adjacent exchanges with rebracketing, restricted
actions; a tensor product of states acts factorwise), Lemmas 15.16 and 15.17.

For a word `ν ++ μ` of pieces:

* `unitLeft ν μ : H_μ → H_ν H_μ`, `y ↦ 1_ν ⊗ y`, the uncut unit of `ν` tensored with the neutral projection of `μ`
  (a neutral map); `passN ν μ : H_μ T_ν → T_ν H_μ`, the restricted passage in the nest form (the action of
  `unitLeft ν μ` on the receiving word, `wireOp`);
* `leftMulMap D`, `rightMulMap D`, `cornerMap D`: the multiplications `z ↦ D z`, `z ↦ z D` and `z ↦ D z D` by a
  state of the word;
* `act_chain_placed` (the left placement): **for a bimodule state `x` of `ν` and a neutral state `q` of `μ`, the
  action of `x ⊗ q` on a chain composite `X₁ ⋆ X₂` is `(act x X₁) ⋆ (act q X₂)`** (Section 14). With `q` the uncut
  unit state of `μ` the right factor is the action of the unit of `μ`: the identity of the physical word when the unit
  of a letter algebra is the cup of its letter, the projection onto the selected pieces when it is the cup of the
  piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The unit of `ν` on the left of `H_μ`**: `y ↦ 1_ν ⊗ y`, `H_μ → H_ν H_μ`, with the uncut unit of `ν` and the
neutral projection of `μ`. -/
def unitLeft (ν μ : List (Fin V.pieces)) : R.OMap (R.jflat V.base μ) (R.jflat V.base (ν ++ μ)) :=
  ocast R rfl (jflat_append V.base ν μ).symm
    (otensor laws (RecordDatum.unitState laws V.proj ν) (projWord laws V.proj μ))

/-- **The restricted passage** in the nest form: `H_μ T_ν → T_ν H_μ`, the action of `unitLeft ν μ` on the
receiving word, the dual letters of `ν` passing the moving word by the adjoint passages. -/
def passN (ν μ : List (Fin V.pieces)) :
    R.OMap (R.jflat V.base μ ++ ν.map V.base) (ν.map V.base ++ R.jflat V.base μ) :=
  V.wireOp μ ν μ (V.unitLeft ν μ)

/-- Left multiplication by a state of the word: `z ↦ D z`. -/
def leftMulMap {μ : List (Fin V.pieces)} (D : V.NMor [] μ) : R.OMap (R.jflat V.base μ) (R.jflat V.base μ) :=
  ocomp laws (NMor.wordMul V μ).1
    (ocast R rfl (jflat_append V.base μ μ).symm (otensor laws D.1 (oid laws (R.jflat V.base μ))))

/-- Right multiplication by a state of the word: `z ↦ z D`. -/
def rightMulMap {μ : List (Fin V.pieces)} (D : V.NMor [] μ) : R.OMap (R.jflat V.base μ) (R.jflat V.base μ) :=
  ocomp laws (NMor.wordMul V μ).1
    (ocast R (List.append_nil _) (jflat_append V.base μ μ).symm (otensor laws (oid laws (R.jflat V.base μ)) D.1))

/-- The two-sided cut by a state of the word: `z ↦ D z D`. -/
def cornerMap {μ : List (Fin V.pieces)} (D : V.NMor [] μ) : R.OMap (R.jflat V.base μ) (R.jflat V.base μ) :=
  ocomp laws (V.rightMulMap D) (V.leftMulMap D)

/-- `unitLeft` is a neutral map. -/
theorem unitLeft_neutral (ν μ : List (Fin V.pieces)) : V.unitLeft ν μ ∈ V.neutral μ (ν ++ μ) :=
  V.neutral_tensor _ _ (V.unitState_neutral ν) (V.neutral_id μ)

/-- The action of a bimodule state is a bimodule map. -/
theorem obimod_act_state' (U : List (Fin V.pieces)) {y : R.OMap [] (R.jflat V.base U)} (hy : R.OBimod laws y) :
    R.OBimod laws (RecordDatum.act laws V.pass U y) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U) hy)
      (obimod_oid laws _))))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
