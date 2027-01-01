module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberTrace
public import SymPlGH.Evaluation.Odd.Record.StepFourRecord
public import SymPlGH.Evaluation.Odd.Record.PairingCorner
public import SymPlGH.Evaluation.Odd.Record.PhaseSystem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The physical identities of Step 4 at the moved member

See Section 15.

`physicalPhaseAt`: **the physical identities of Step 4 (`PhysicalPhaseAt`) at a gated record input**, for the
verification datum `V` at the member `e` of the slot orbit with `ζ_α(α_g⁻¹ e) = 1`, `g` the top label of the
tree state, and the central idempotents `1_α` of the blocks of `e R` (`PhaseMember.BlockIdems`). The proof
reads every opened map at the unit (`PhaseMember.DensityData`) and uses:

* the tree and cup terms twisted by `g` and `g⁻¹` (`RecordDatum.term_twistedLeft` and the gate `g' g = 1`),
  their closed composite `L_γ ⊗ 1` (`RecordDatum.shapedX_apply`, `γ` central at the gate);
* the selection of the pieces `Π (e u) = e u` and `Π^* = Π` (the projection onto the selected pieces); the
  block components read the cap system on the selected pieces (`cornerBlockComponent`), so the corner
  projection, which acts on the whole physical word, is only required to be a bimodule map;
* the product of states acting by composition for the states of the word, the action being faithful
  and an opened bimodule map;
* for the block multiples, the trace comparison: for actual states `y₁, y₂` and central `z`,
  `tr(act(y₁)^* z act(y₂)) = tr(z (y₁^* y₂))` at the unit (the bend trace of Lemma 15.17, weighted by a
  central element), with the neutral pairing a scalar on `e` (`VerificationData.phaseSystemFacts`);
* for the zero case, the faithfulness of the realized fibre on the realized domain.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open RecordDatum
open scoped BigOperators Kronecker

namespace PhaseMember

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The unit reading is multiplicative. -/
theorem atU_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
  atUnit_compNode _ g f

/-- The unit reading of the cut by `z` is left multiplication by `z` times the unit reading. -/
theorem atU_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocut R z f) = lc (WordIdx R.letterDim v) z * atUnit (R.regAlgebra laws) f :=
  atUnit_ocut z f

/-- The cut commutes with scalar multiplication. -/
theorem ocut_smul {u v : List (Fin R.letters)} (z : R.Reg → L.K) (k : L.K) (f : R.OMap u v) :
    ocut R z (k • f) = k • ocut R z f := by
  ext p q
  simp only [ocut, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The twist of a term survives a cast of its output word. -/
theorem twist_ocast_out {w w' : List (Fin R.letters)} (h : w = w') (t : R.OMap [] w) (g : R.Perms)
    (ht : ∀ x, atUnit (R.regAlgebra laws) t * lc (WordIdx R.letterDim []) x =
      lc (WordIdx R.letterDim w) (R.slotAction g *ᵥ x) * atUnit (R.regAlgebra laws) t) :
    ∀ x, atUnit (R.regAlgebra laws) (ocast R rfl h t) * lc (WordIdx R.letterDim []) x =
      lc (WordIdx R.letterDim w') (R.slotAction g *ᵥ x) * atUnit (R.regAlgebra laws) (ocast R rfl h t) := by
  subst h
  exact ht

/-- The twist of a term survives a cast of its input word. -/
theorem twist_ocast_in {w w' : List (Fin R.letters)} (h : w = w') (c : R.OMap w []) (g : R.Perms)
    (hc : ∀ y, atUnit (R.regAlgebra laws) c * lc (WordIdx R.letterDim w) y =
      lc (WordIdx R.letterDim []) (R.slotAction g *ᵥ y) * atUnit (R.regAlgebra laws) c) :
    ∀ y, atUnit (R.regAlgebra laws) (ocast R h rfl c) * lc (WordIdx R.letterDim w') y =
      lc (WordIdx R.letterDim []) (R.slotAction g *ᵥ y) * atUnit (R.regAlgebra laws) (ocast R h rfl c) := by
  subst h
  exact hc

/-- The unit reading of a closed composite with a transported state is the product of the unit
readings. -/
theorem closed_ocast {w w' : List (Fin R.letters)} (h : w = w') (c : R.OMap w []) (t : R.OMap [] w) :
    atUnit (R.regAlgebra laws) (ocast R h rfl c) * atUnit (R.regAlgebra laws) (ocast R rfl h t) =
      atUnit (R.regAlgebra laws) c * atUnit (R.regAlgebra laws) t := by
  subst h
  rfl

omit laws in
/-- A vector of the word of sites with all checking entries zero is zero. -/
theorem siteMatrix_eq_zero {𝕜 : Type} [Field 𝕜] {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}
    {U : List (Fin p)} (M : SiteMatrix 𝕜 (pieceSites spin parity) [] U)
    (h : ∀ s s' : WordIdx spin U, chkAt (parity := parity) s s' M = 0) : M = 0 := by
  ext y q
  have h1 := h (spinorDensity.rowOf y) (spinorDensity.colOf y)
  change sgn 𝕜 _ * M (siteIdx (spinorDensity.rowOf y) (spinorDensity.colOf y)) () = 0 at h1
  rw [siteIdx_rowOf_colOf] at h1
  have hs : sgn 𝕜 (spinorDensity.signExp y) ≠ 0 := by
    intro h0
    have := sgn_mul_self' (𝕜 := 𝕜) (spinorDensity.signExp y)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hs
  · exact h2

end PhaseMember

open PhaseMember

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The central coefficient of the two trees of a gated record input and its density data at the unit**
(Section 15), at the member `e = V.comp`: the tree term twisted by the top label `g` and the cup
system by `g⁻¹`, their closed composite `L_γ ⊗ 1`, the selection of the pieces and the self-adjoint projection onto
them. -/
theorem densityData_of_gate (Rl : P.Realizes V E) {a' : ℕ} {blockIdem : Fin (a' + 1) → R.Reg → L.K}
    (hb : BlockIdems V.comp blockIdem) (x : ShapedInput R) (hx : x.gate)
    (hsel : ocomp laws (pieceProj laws V.reader V.comp (Rl.pieceWord x))
        (ocut R V.comp (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels))) =
      ocut R V.comp (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)))
    (hPi : oadj laws (pieceProj laws V.reader V.comp (Rl.pieceWord x)) =
      pieceProj laws V.reader V.comp (Rl.pieceWord x)) :
    R.IsCentral (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels) ∧
      DensityData (R.topLabel x.tree x.treeLabels) V.comp (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels)
        (atUnit (R.regAlgebra laws) (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)))
        (atUnit (R.regAlgebra laws) (ocast R (Rl.pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)))
        (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x))) := by
  have hcent : R.IsCentral (R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels) := by
    have hL := R.leftMul_eq_of_twisted laws _ _
      (R.shapedCoeff_twisted laws x.tree x.caps x.treeLabels x.capLabels)
    rw [hx.2, laws.slotAction_one, Matrix.mul_one] at hL
    exact hL
  have hg' : R.topLabel x.caps x.capLabels = (R.topLabel x.tree x.treeLabels)⁻¹ :=
    eq_inv_of_mul_eq_one_left hx.2
  refine ⟨hcent, hb.prod_e_e, hb.star_e, ?_, ?_, ?_, ?_, ?_⟩
  · exact twist_ocast_out _ _ _ (fun y => R.term_twistedLeft laws x.tree x.treeLabels y)
  · have := twist_ocast_in (Rl.pieceWord_base x).symm (termOf R laws x.caps x.capLabels)
      (R.topLabel x.caps x.capLabels) (fun y => R.term_twistedLeft laws x.caps x.capLabels y)
    rw [hg'] at this
    exact this
  · rw [closed_ocast]
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    have := R.shapedX_apply laws x.tree x.caps x.treeLabels x.capLabels i j
    change R.shapedX laws x.tree x.caps x.treeLabels x.capLabels (i, ()) (j, ()) = _
    rw [this]
    simp [lc, Matrix.kroneckerMap_apply, leftMul_apply]
  · have := congrArg (atUnit (R.regAlgebra laws)) hsel
    rw [atU_ocomp, atU_ocut] at this
    exact this
  · rw [← atUnit_oadj, hPi]

/-- **The entry of a gated record input vanishes with its tree density** at the member `e = V.comp` with
`ζ_α(α_g⁻¹ e) = 1` (Section 15): the block coordinates of `ζ_α(v^* u)` vanish when `P_U (e u u^*) P_U`
does. -/
theorem shapedReading_eq_zero_of_density (Rl : P.Realizes V E) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (hb : BlockIdems V.comp blockIdem) (x : ShapedInput R) (hx : x.gate)
    (hread : ∑ i, R.reading i * (R.slotAction (R.topLabel x.tree x.treeLabels)⁻¹ *ᵥ V.comp) i = 1)
    (hsel : ocomp laws (pieceProj laws V.reader V.comp (Rl.pieceWord x))
        (ocut R V.comp (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels))) =
      ocut R V.comp (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)))
    (hPi : oadj laws (pieceProj laws V.reader V.comp (Rl.pieceWord x)) =
      pieceProj laws V.reader V.comp (Rl.pieceWord x))
    (h0 : V.stateDensity (Rl.pieceWord x)
      (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) = 0) :
    ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0 := by
  obtain ⟨hcent, hdd⟩ := densityData_of_gate Rl hb x hx hsel hPi
  have hPd : ∀ t : R.OMap [] ((Rl.pieceWord x).map V.base),
      atUnit (R.regAlgebra laws) (V.stateDensity (Rl.pieceWord x) t) =
        atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          (lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) V.comp *
            (atUnit (R.regAlgebra laws) t * R.adj (atUnit (R.regAlgebra laws) t)) *
              atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x))) := by
    intro t
    unfold VerificationData.stateDensity
    rw [atU_ocomp, atU_ocomp, atU_ocut, atU_ocomp, atUnit_oadj]
  have hγ0 : blockCoord laws hb (R.topLabel x.tree x.treeLabels) hcent = 0 := by
    apply blockCoord_eq_zero laws hb _ hcent
    apply hdd.densities_zero_tree laws
    rw [← hPd, h0]
    ext p q
    simp [atUnit]
  rw [reading_eq_blockCoord laws hb _ hcent hread, hγ0]
  simp

end SymPlGH.Evaluation.Odd.Record
