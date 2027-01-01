module

public import SymPlGH.Core.BalancedOppositeMerge
public import SymPlGH.Core.PoweredRatioMergeNaturality
public import SymPlGH.Core.PoweredRatioRestriction
public import SymPlGH.Problem.NativeFine.NativeFineSelfRatio
public import SymPlGH.Problem.Native.NativeGradedRightCarryPassage

/-!
# The marked opposite passage of the higher right carry

The original mixed four-cycle slides through the marked merge.
On the two selected charts it preserves the balanced support.
The charged carry projector before the same four-cycle realizes
the restricted passage in the original field and shore order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {embed : P.field.K →+* ℂ} {d : R.PortCurrent}

local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "rightColour" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "χ[" a "," b "]" => ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b)

private theorem rightCarryColour_complete (x : Fin q ⊕ Fin q) (typed : shoreSide x = true) :
    x ∈ Set.range rightColour := by
  rcases x with i | i
  · cases typed
  · exact ⟨i,rfl⟩

/-- The original mixed ratio and the neutral fine ratio give the
full marked opposite passage and its balanced-support equation. -/
theorem exists_placedHigherOppositeCarry
    (T : NativeCarryChart true R rightColour embed d J C)
    (a b : Fin period) (positive : 0 < q)
    (aHadamard : (leftPowerSourceMatrix embed a.val).IsHadamard)
    (bHadamard : (leftPowerSourceMatrix embed b.val).IsHadamard)
    (coarse : ∀ z x,
      let v := poweredLeftRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) x z
      (T.coarseChart * T.coarseChartᴴ) *ᵥ v = v ∨ (T.coarseChart * T.coarseChartᴴ) *ᵥ v = 0)
    (fine : ∀ z x, passageBlock χ[b,b] z x * T.neutralChart =
      T.neutralChart * passageBlock (restrictProbePassage T.neutralChart χ[b,b]) z x)
    (fineLaws : CheckerboardBlockProjections (restrictProbePassage T.neutralChart χ[b,b]))
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (grade : d.2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (wire : MarkedRectangularOperator R leftSite leftSite p[0] p[0])
    (w : P.field.K) (wLive : w ≠ 0) (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, embed (P.block i j ^ (mirror.period-1)) = star (embed (P.block i j)))
    (left : ∀ m i, embed (P.leftFields.get (mirror.leftLabel m) i) = star (embed (P.leftFields.get m i)))
    (right : ∀ m j, embed (P.rightFields.get (mirror.rightLabel m) j) = star (embed (P.rightFields.get m j))) :
    let C₁ := restrictProbePassage T.coarseChart χ[a,b]
    let F₁ := restrictProbePassage T.neutralChart χ[b,b]
    let A := successiveCarrierPassage C₁ F₁
    let G := rightCarryPassage T.parent (embed ∘ T.transition) A
    let s := (w * T.carryIdentityScale conj) * (q : P.field.K)
    ∃ X : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
        (Fin.append p[0] p[d]) (Fin.append p[d] p[0]),
      s ≠ 0 ∧ X.table.map embed = embed s •
        (orderedProductChart (K * T.carryChart) H * G * (orderedProductChart H (K * T.carryChart))ᴴ) ∧
      CheckerboardBlockProjections G ∧
      G = restrictProbePassage T.carryChart χ[a,b] ∧
      A * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (T.fusionᴴ * T.fusion)) =
        ((T.fusionᴴ * T.fusion) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * A := by
  intro C₁ F₁ A G s
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let W := T.carryChart
  let I := (1 : Matrix (Fin q) (Fin q) ℂ)
  have blocks := powered_left_ratio_block_projections aHadamard bHadamard χ[a,b]
    (leftChargedCycle_normalizedBlock embed a b)
  obtain ⟨coarseLaws,coarseSlide⟩ := powered_left_ratio_restriction aHadamard bHadamard χ[a,b]
    T.coarseChart T.coarseChart_isometry (leftChargedCycle_normalizedBlock embed a b) coarse
  have pay := coordinateProduct_phasedClassCharts T.fine T.parent T.fineWidth T.coarseWidth
    (embed ∘ T.finePhase) (embed ∘ T.coarsePhase) (embed ∘ T.transition)
    (fun x => by simp only [Function.comp_apply,T.phaseRead,map_mul])
  have merge := poweredLeftRatioPassage_merge
    (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) (leftPowerSourceMatrix embed b.val)
    bHadamard χ[a,b] χ[b,b] χ[a,b]
    (leftChargedCycle_normalizedBlock embed a b) (leftChargedCycle_normalizedBlock embed b b)
    (leftChargedCycle_normalizedBlock embed a b)
  obtain ⟨preserve,slide⟩ := balancedOppositePassage_of_coordinateMerge χ[a,b] χ[b,b] χ[a,b] C₁ F₁
    T.coarseChart T.neutralChart W T.parent (embed ∘ T.transition) T.transitionUnit
    T.carryChart_isometry _ (inv_ne_zero (balancedCopyScale_ne_zero _ T.coarsePositive))
    coarseSlide fine pay merge blocks coarseLaws fineLaws
  have compressed : restrictProbePassage W χ[a,b] = G := by
    ext ⟨u,z⟩ ⟨x,v⟩
    have h := restrictProbePassage_block W χ[a,b] z x
    rw [Matrix.mul_assoc,slide,← Matrix.mul_assoc,T.carryChart_isometry,Matrix.one_mul] at h
    exact congrArg (fun M : Matrix J J ℂ => M u v) h
  have gLaws : CheckerboardBlockProjections G := by
    rw [← compressed]
    exact blocks.restrictProbe W T.carryChart_isometry
      (fun z x v => ⟨passageBlock G z x *ᵥ v, by rw [Matrix.mulVec_mulVec,slide,← Matrix.mulVec_mulVec]⟩)
  let X := AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade
  let L₀ := orderedProductChart H K
  let L₁ := orderedProductChart H (K * W)
  let R₀ := orderedProductChart K H
  let R₁ := orderedProductChart (K * W) H
  have source : L₁ = L₀ * (I ⊗ₖ W) := by
    change _ = orderedProductChart H K * (I ⊗ₖ W)
    rw [← physicalPinChart_returnAppendPins]
    simpa only [I,L₁,Matrix.mul_one] using
      orderedProductChart_numbered (leftColourEmbedding q q) (controlEmbedding q q) I W
  have target : R₀ * (W ⊗ₖ I) = R₁ := by
    change orderedProductChart K H * (W ⊗ₖ I) = _
    rw [← physicalPinChart_returnAppendPins]
    simpa only [I,R₁,Matrix.mul_one] using
      (orderedProductChart_numbered (controlEmbedding q q) (leftColourEmbedding q q) W I).symm
  have qLive : (q : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr positive.ne')
  have fullTable : X.table.map embed = embed (q : P.field.K) • (R₀ * χ[a,b] * L₀ᴴ) := by
    change (AllBoundaryFourCycle.chargedPassage R a b leftDivides rightDivides grade).table.map embed = _
    rw [table_map_leftChargedCycle embed a b leftDivides rightDivides grade torsion unit,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul,map_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne'),one_smul]
  have hIso : L₀ᴴ * L₀ = 1 :=
    orderedProductChart_isometry H K (physicalPinChart_isometry _) (physicalPinChart_isometry _)
  have atOriginal := table_map_onChart_of_supported X embed L₀ R₀ χ[a,b] q hIso fullTable
  have cross := (matrixCarrierNaturality_iff_block G χ[a,b] W).mpr slide
  have chartAction : X.table.map embed * L₁ = embed (q : P.field.K) • (R₁ * G) := by
    calc
      _ = (X.table.map embed * L₀) * (I ⊗ₖ W) := by rw [source, Matrix.mul_assoc]
      _ = embed (q : P.field.K) • (R₀ * (χ[a,b] * (I ⊗ₖ W))) := by
        rw [atOriginal, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [cross, ← Matrix.mul_assoc, target]
  have carry := T.placedCarryIdentity_table mirror conj compatible edge left right rightCarryColour_complete
  have input := table_map_parallel_projection wire (T.placedCarryIdentity mirror) embed H (K * W)
    w (T.carryIdentityScale conj) readWire carry
  let placed := (wire.parallel (T.placedCarryIdentity mirror)).series X
  have table := table_map_inputProjection _ X embed L₁ R₁ G
    (w * T.carryIdentityScale conj) q input chartAction
  exact ⟨placed,mul_ne_zero (mul_ne_zero wLive (T.carryIdentityScale_ne_zero conj)) qLive,
    table,gLaws,compressed.symm,preserve⟩

end SymPlGH.TwoSorted.FieldReaderCycle
