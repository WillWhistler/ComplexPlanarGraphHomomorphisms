module

public import SymPlGH.Core.FibreMatchedClassProjection
public import SymPlGH.Core.PoweredSelfRatioAnchor
public import SymPlGH.Problem.Marked.MarkedChargedRightRangeMarginal
public import SymPlGH.Problem.Native.NativeLeftNeutralPowerGram
public import SymPlGH.Problem.Native.NativeOppositeMatchedLeftClasses
public import SymPlGH.Problem.Native.NativeGradedRightCarryPassage

/-!
# The original left class range crosses the marked right carry

The opposite passage has a matched line for each neutral left
class. Its genuine inverse transports the original left projector.
Closing the right charged strand keeps the left current unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q period half : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (conj : P.field.K →+* P.field.K)
  (leftFine : FieldReaderClassChart conj (leftPowerRows P 2) q)
  (rightFine : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj 2) q)
  [Fintype (FieldReaderClass (leftPowerRows P 2))]
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj 2))]
  {C : Type} [Fintype C] [DecidableEq C]

local notation "Left" => FieldReaderClass (leftPowerRows P 2)
local notation "Right" => FieldReaderClass (rightPowerConjugateRows (P := P) conj 2)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "rightColour" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "label" => fieldReaderClass (leftPowerRows P 2)

/-- The placed higher opposite passage preserves the original
neutral left fine-class range on its probe strand. -/
theorem higherOpposite_preserves_leftFineClassProjection_of_frt
    (T : NativeCarryChart true R rightColour embed d Right C)
    (shape : T.carryChart = phasedClassChart
      (fieldReaderClass (rightPowerConjugateRows (P := P) conj 2)) rightFine.width
      (fun y => embed (fieldReaderPhase conj (rightPowerConjugateRows (P := P) conj 2) q y ^ half)))
    (a b : Fin period) (source : a.val ≡ (2*half) + b.val [MOD period])
    (positive : 0 < q) (aHadamard : (leftPowerSourceMatrix embed a.val).IsHadamard)
    (bHadamard : (leftPowerSourceMatrix embed b.val).IsHadamard)
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (A : Matrix (Right × Fin q) (Fin q × Right) ℂ) (laws : CheckerboardBlockProjections A)
    (opposite : A = restrictProbePassage T.carryChart ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b))
    (G : MarkedRectangularOperator R (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (s : P.field.K) (sLive : s ≠ 0)
    (read : G.table.map embed = embed s • (orderedProductChart (K*T.carryChart) H * A *
      (orderedProductChart H (K*T.carryChart))ᴴ))
    (mirror : MarkedMirrorPlacement R) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period - 1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour leftSite leftSite)).Finite) :
    let V := phasedClassChart label leftFine.width (fun _ => (1 : ℂ))
    let Q := V * Vᴴ
    A * (Q ⊗ₖ (1 : Matrix Right Right ℂ)) = ((1 : Matrix Right Right ℂ) ⊗ₖ Q) * A := by
  intro V Q
  let _ : Nonempty Right := ⟨T.fine ⟨0,positive⟩⟩
  let W := K * T.carryChart
  let η : Fin q → ℂ := fun _ => 1
  let α := (balancedCopyScale leftFine.width)⁻¹
  have αLive : α ≠ 0 := inv_ne_zero (balancedCopyScale_ne_zero _ leftFine.width_pos)
  have count (j : Left) : (Finset.univ.filter fun x => label x = j).card = leftFine.width := by
    rw [← fieldReaderClass_representative (leftPowerRows P 2) j]
    exact leftFine.size (fieldReaderRepresentative (leftPowerRows P 2) j)
  have vIso : Vᴴ * V = 1 := phasedClassChart_isometry label leftFine.width leftFine.width_pos count _ (by simp)
  have prep : V *ᵥ (fun _ => 1) = α • η := phasedClassChart_neutral_uniform label leftFine.width
  have anchored' : Q *ᵥ (V *ᵥ (fun _ => 1)) = V *ᵥ (fun _ => 1) := by
    change (V * Vᴴ) *ᵥ (V *ᵥ (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,vIso,Matrix.mul_one]
  rw [prep,Matrix.mulVec_smul] at anchored'
  have anchored : Q *ᵥ η = η :=
    (smul_right_injective (M := Fin q → ℂ) αLive) anchored'
  have ηLive : η ≠ 0 := fun h => one_ne_zero (congrFun h (⟨0,positive⟩ : Fin q))
  have hIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have wIso : Wᴴ * W = 1 :=
    NativeCarryChart.physicalChart_isometry (colour := rightColour) _ T.carryChart_isometry
  have e (x y) := (congrArg embed (edge x y)).trans (compatible _)
  have eL (m x) := (congrArg embed (left m x)).trans (compatible _)
  have eR (m x) := (congrArg embed (right m x)).trans (compatible _)
  have back : (G.adjoint mirror).table.map embed = embed (conj s) •
      (orderedProductChart H W * Aᴴ * (orderedProductChart W H)ᴴ) := by
    rw [G.table_map_adjoint mirror embed e eL eR,read,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← compatible,Matrix.mul_assoc]
  let Q₀ := neutralLeftPowerGram R 2 mirror
  let qScale := (q : P.field.K)^2 * (leftFine.width : P.field.K)
  have qRead : Q₀.table.map embed = embed qScale • (H*Q*Hᴴ) := by
    change _ = embed qScale • (H*(V*Vᴴ)*Hᴴ)
    rw [show Q₀.table.map embed = embed qScale • ((H*V)*(H*V)ᴴ) from
      neutralLeftPowerGram_fullTable embed conj compatible mirror edge left right 2 leftFine,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have complete (x : Fin q ⊕ Fin q) (typed : shoreSide x = true) : x ∈ Set.range rightColour := by
    rcases x with i | i
    · cases typed
    · exact ⟨i,rfl⟩
  let w := T.carryIdentityScale conj
  have wRead := T.placedCarryIdentity_table mirror conj compatible e eL eR complete
  obtain ⟨marginal,marginalRead⟩ := exists_placedChargedRightRangeMarginal H W hIso wIso Q Aᴴ
    Q₀ (T.placedCarryIdentity mirror) (G.adjoint mirror) mirror embed conj compatible
    e eL eR qScale w (conj s) qRead wRead back
  have fieldLive {n : ℕ} (hn : 0 < n) : (n : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr hn.ne')
  have qLive : qScale ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (fieldLive positive)) (fieldLive leftFine.width_pos)
  let payment := (conj s) * ((w*qScale) * conj (conj s)) * (Fintype.card Right : P.field.K)
  have paymentLive : payment ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero conj).mpr sLive)
      (mul_ne_zero (mul_ne_zero (T.carryIdentityScale_ne_zero conj) qLive)
        ((map_ne_zero conj).mpr ((map_ne_zero conj).mpr sLive)))) (fieldLive Fintype.card_pos)
  have powers := marginal.finite_serialPowerRays_of_supportedRead embed H hIso (anchoredProjectionMarginal Aᴴ Q)
    (embed payment) ((map_ne_zero embed).mpr paymentLive) marginalRead finite
  have matchAt := higherOpposite_matches_leftFineClasses embed conj compatible a b source positive
    aHadamard bHadamard torsion unit leftFine rightFine
  apply classProjection_commutes_of_fibreMatchedMarginal A laws V vIso label
    (fun x j off => by simp [V,phasedClassChart,off]) _ ηLive anchored powers
  rw [opposite,shape]
  exact matchAt

end SymPlGH.TwoSorted.FieldReaderCycle
