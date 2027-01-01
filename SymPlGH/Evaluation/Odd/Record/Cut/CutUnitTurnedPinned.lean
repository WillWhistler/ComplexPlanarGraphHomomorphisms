module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRCut
public import SymPlGH.Evaluation.Odd.Record.StateActTwistKron
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpLaws
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedRealize

/-!
# The turned action of the host on the cut unit, from a Kronecker form at the base (Section 15)

Lemma 15.17 (the turned action of the copy at a slot), Lemma 13.27 (the data at
a position are the slot twists of the data at the base).

The left action of the host on `d` after the cut of the block `k`, on the cut unit `Q_k u`, is the uncut action on the
cut unit, scaled (`unitValC_stateActO_turnedSideR`, with `Q_k Q_k = Q_k`). When the uncut action at `v` is the twist
`α_g S₀` of a map `S₀` and the cut unit is the twist `α_g c₀` of a state `c₀`, the action is the twist of the action
of `c₀` through `S₀`, so a Kronecker form `∑_i B_i ⊗ P_i` of the latter gives
`ξ ∑_i α_g B_i α_g⁻¹ ⊗ P_i` (`RecordDatum.RecordVacua.unitValC_stateActO_cutUnit_turnedSideR`). A Kronecker form is
carried along an equality of words up to `HEq` (`RecordDatum.unitValC_kron_of_heq`). Likewise the right action of the
host on `dᵛ` after the cut, on the cut unit, is `ξ α_g` of the right action of `c₀` through `S₀`
(`RecordDatum.RecordVacua.unitValC_stateActRO_cutUnit_turnedSideL`, with `RecordDatum.stateActRO_otwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section Heq

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A Kronecker form carried to a map equal up to its words**: the letter blocks are reindexed along the words. -/
alias unitValC_kron_of_heq := SymPlGH.Evaluation.Odd.Record.RecordDatum.unitValC_pins_of_heq

/-- **The right action of a state through a twisted map is the twist of the action of the twisted-back state.** -/
theorem stateActRO_otwist (g : R.Perms) {H x : List (Fin R.letters)} {c : R.OMap [] H} (hc : R.LeftLinear c)
    {F : R.OMap (x ++ H) x} (hF : R.LeftLinear F) :
    stateActRO laws c (otwist laws g F) = otwist laws g (stateActRO laws (otwist laws g⁻¹ c) F) := by
  unfold stateActRO
  rw [otwist_ocast, otwist_ocomp laws g hF, otwist_otensor, otwist_oid, otwist_otwist_inv laws g hc]

end Heq

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}
  {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The block cut of a vacuum fixes the cut unit**: `Q_k (Q_k u) = Q_k u`. -/
theorem ocomp_Q_cutUnit (hX : X.RecordLaws) (v : X.V) (k : X.ι v) :
    ocomp laws (X.Q v k) (ocomp laws (X.Q v k) (X.unit v)) = ocomp laws (X.Q v k) (X.unit v) := by
  have hQ := X.obimod_Q v k
  have hq := obimod_ocomp hQ (X.obimod_unit v)
  apply wordRd_injective laws (obimod_ocomp hQ hq) hq
  rw [wordRd_ocomp laws hq hQ, wordRd_ocomp laws (X.obimod_unit v) hQ, Category.assoc]
  exact congrArg (fun f => wordRd laws (X.unit v) ≫ f) (hX.Q_idem v k)

/-- **The turned action of the host on the cut unit from a Kronecker form at the base** (Section 15): if the
uncut action at `v` is `α_g S₀`, the cut unit of the block `k` is `α_g c₀`, and `U(c₀ ↦ S₀) = ∑_i B_i ⊗ P_i`, then
the action of the cut unit through the cut action at the scale `ξ` is `ξ ∑_i α_g B_i α_g⁻¹ ⊗ P_i`. -/
theorem unitValC_stateActO_cutUnit_turnedSideR (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (k : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : R.Perms)
    {S₀ : R.OMap (X.host v ++ [d]) [d]} (hS₀ : R.OBimod laws S₀) (eS : X.turnedSideRU B v hH = otwist laws g S₀)
    {c₀ : R.OMap [] (X.host v)} (hc₀ : R.OBimod laws c₀) (ec : ocomp laws (X.Q v k) (X.unit v) = otwist laws g c₀)
    {ι : Type} [Fintype ι] (Bm : ι → Matrix R.Reg R.Reg ℂ)
    (Pm : ι → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hU : R.unitValC laws (stateActO laws c₀ S₀) = ∑ i, Bm i ⊗ₖ Pm i) :
    R.unitValC laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      L.complexEmbedding ξ • ∑ i, ((R.slotAction g).map L.complexEmbedding * Bm i *
        (R.slotAction g⁻¹).map L.complexEmbedding) ⊗ₖ Pm i := by
  have hq := obimod_ocomp (X.obimod_Q v k) (X.obimod_unit v)
  rw [unitValC_stateActO_turnedSideR hB ξ v k hH hq, ocomp_Q_cutUnit hX v k,
    ← unitValC_stateActO hq (X.obimod_turnedSideRU hB v hH), eS, ec]
  have hU' : R.unitValC laws (stateActO laws (otwist laws g⁻¹ (otwist laws g c₀)) S₀) = ∑ i, Bm i ⊗ₖ Pm i := by
    rw [otwist_inv_otwist laws g hc₀.1]
    exact hU
  rw [unitValC_stateActO_otwist_kron g (obimod_otwist laws g hc₀).1 hS₀.1 Bm Pm hU']

/-- **The right turned action of the host on the cut unit is a twist** (Section 15): if the uncut right
action at `v` is `α_g S₀` and the cut unit of the block `k` is `α_g c₀`, the right action of the cut unit through the
cut action at the scale `ξ` is `ξ α_g (c₀ ↦ S₀)`. -/
theorem unitValC_stateActRO_cutUnit_turnedSideL (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (k : X.ι v) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : R.Perms)
    {S₀ : R.OMap ([R.dual d] ++ X.host v) [R.dual d]} (hS₀ : R.LeftLinear S₀)
    (eS : X.turnedSideLU B v hH = otwist laws g S₀)
    {c₀ : R.OMap [] (X.host v)} (hc₀ : R.OBimod laws c₀) (ec : ocomp laws (X.Q v k) (X.unit v) = otwist laws g c₀) :
    R.unitValC laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) =
      L.complexEmbedding ξ • R.unitValC laws (otwist laws g (stateActRO laws c₀ S₀)) := by
  have hq := obimod_ocomp (X.obimod_Q v k) (X.obimod_unit v)
  have hT := obimod_smul ξ (obimod_turnedSideLU hB v hH)
  have e1 : stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) =
      stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (ξ • X.turnedSideLU B v hH) := by
    apply wordRd_injective laws (obimod_stateActRO hq (obimod_turnedSideL hB ξ v k hH)) (obimod_stateActRO hq hT)
    rw [wordRd_stateActRO_turnedSideL hX hB ξ v k hH (X.obimod_unit v) (X.obimod_Q v k), ← wordRd_stateActRO hq hT,
      wordRd_ocomp laws (X.obimod_unit v) (X.obimod_Q v k)]
  have e2 : stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (ξ • X.turnedSideLU B v hH) =
      ξ • stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideLU B v hH) := by
    unfold stateActRO
    rw [ocomp_smul_left, ocast_smul]
  rw [e1, e2, unitValC_smul_eq, eS, ec, stateActRO_otwist laws g (obimod_otwist laws g hc₀).1 hS₀,
    otwist_inv_otwist laws g hc₀.1]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
