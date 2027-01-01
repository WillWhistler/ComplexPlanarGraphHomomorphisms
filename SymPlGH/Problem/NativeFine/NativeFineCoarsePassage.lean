module

public import SymPlGH.Core.Checkerboard.CheckerboardCoarseClassAction
public import SymPlGH.Problem.NativeFine.NativeFineCoarseInclusion
public import SymPlGH.Problem.Native.NativeAnchoredProbeRange
public import SymPlGH.Problem.Native.NativeSupportedProbePassage

/-!
# Restrict the original fine passage to the neutral coarse code

The coarse range contains the uniform state of the fine code.
The two transparent anchors and finite raw type preserve that
range in the original placed passage. The fine COPY then
supplies the left-action law of the restriction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "B" => H * T.neutralChart
local notation "D" => T.neutralCoarseChart

/-- The exchange matrix of a native probe exchange satisfies the checkerboard block projection
    laws. -/
theorem probeExchange_blocks {a b : ℕ} {C₁ C₂ : Type}
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    {first : Fin a → Bool} {second : Fin b → Bool}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) C₁ ℂ} {B₀ : Matrix (Fin b → Fin l ⊕ Fin r) C₂ ℂ}
    (X : NativeProbeExchange R embed first second A B₀) :
    CheckerboardBlockProjections X.exchange := by
  apply checkerboardBlockProjections_of_copyNatural X.exchange X.iso X.coiso X.copyLeft
  intro z
  ext co ci
  simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using X.units.first co z ci

/-- The neutral fine passage yields an actual coarse exchange,
its original left action, and the same matched coarse columns. -/
theorem exists_fineCoarseExchange
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (F : NativeProbeExchange R embed site site H B)
    (matched : ∀ y, F.exchange *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (wire : MarkedRectangularOperator R site site p[0] p[0])
    (w : P.field.K) (wLive : w ≠ 0)
    (readWire : wire.table.map embed = embed w • (H * Hᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    ∃ X : NativeProbeExchange R embed site site H D,
      X.exchange = restrictProbePassage T.fineCoarseInclusion F.exchange ∧
      X.scale = F.scale * (w * T.neutralCoarseProjectorScale conj) ∧
      (∀ y, X.exchange *ᵥ Pi.single (y,T.parent (T.fine y)) 1 = Pi.single (T.parent (T.fine y),y) 1) ∧
      (∀ z y (jo ji : J) (h : C), passageBlock F.exchange z y jo ji * carryCoarseDelta (T.parent ji) h =
        ∑ k, passageBlock X.exchange k y (T.parent jo) h * passageBlock F.exchange z k jo ji) := by
  let M := F.exchange
  let W := T.fineCoarseInclusion
  let q := T.neutralCoarseProjectorScale conj
  let Q := T.placedNeutralCoarseProjector mirror
  let S := restrictProbePassage W M
  let η := (fun _ : J => (1 : ℂ))
  let _ : Nonempty J := ‹Nonempty I›.map T.fine
  have wIso := T.fineCoarseInclusion_isometry
  have bIso := physicalChart_isometry (colour := colour) _ T.neutralChart_isometry
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have ηLive : η ≠ 0 := fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty J›))
  have ηFlip (z y : I) : passageBlock M z y *ᵥ η = if z = y then η else 0 := by
    funext j
    by_cases same : z = y <;>
      simpa [M, Matrix.mulVec, dotProduct, passageBlock, η, same] using F.units.second j z y
  have laws := probeExchange_blocks F
  have qRead : Q.table.map embed = embed q • (D * (D)ᴴ) :=
    T.placedNeutralCoarseProjector_table mirror conj compatible edge left right complete
  have kRead : Q.table.map embed = embed q • (B * (W * Wᴴ) * (B)ᴴ) := by
    rw [qRead, T.neutralCoarseChart_eq_fine, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, W]
  let G := wire.castWordsAndCurrents rfl rfl rfl rfl
  have edgeRead (x y) := (congrArg embed (edge x y)).trans (compatible _)
  have leftRead (m x) := (congrArg embed (left m x)).trans (compatible _)
  have rightRead (m x) := (congrArg embed (right m x)).trans (compatible _)
  have keep := keeps_of_placedAnchoredProbeRange B H bIso hIso W wIso M F.iso
    η ηLive T.fineCoarseInclusion_fixes_uniform ηFlip laws.rowSum Q G F.placement mirror embed conj
    compatible edgeRead leftRead rightRead q w F.scale (T.neutralCoarseProjectorScale_ne_zero conj) wLive
    F.scaleLive kRead readWire F.read finite
  have sBlocks := laws.restrictProbe W wIso keep
  have slide := restrictProbePassage_block_slide W wIso M keep
  have placed := table_nativeSupportedProbePassage B H bIso hIso W M slide
    G Q F.placement embed w q F.scale readWire
    (by simpa only [T.neutralCoarseChart_eq_fine, W] using qRead) F.read
  have entry (j : J) (c : C) : W j c = if T.parent j = c then T.fineCoarseScale else 0 := rfl
  have fibres := coarseClassPassage_fibre_sum T.parent W T.fineCoarseScale T.fineCoarseScale_ne_zero entry
    M wIso keep
  have matchS (y : I) : S *ᵥ Pi.single (y,T.parent (T.fine y)) 1 = Pi.single (T.parent (T.fine y),y) 1 := by
    let j := T.fine y
    have adjoint : Mᴴ *ᵥ Pi.single (j,y) 1 = Pi.single (y,j) 1 := by
      rw [← matched y, Matrix.mulVec_mulVec, F.iso, Matrix.one_mulVec]
    have row (k : J) : passageBlock M y y j k = if j = k then 1 else 0 := by
      have h := congrArg star (congrFun adjoint (y,k))
      by_cases same : j = k <;>
        simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
          Pi.single_apply, passageBlock, same, Ne.symm] using h
    apply isometry_at_unit_entry S sBlocks.unitary.1
    change passageBlock S y y (T.parent j) (T.parent j) = 1
    rw [show passageBlock S y y (T.parent j) (T.parent j) = _ from fibres y y j (T.parent j)]
    rw [Finset.sum_eq_single j]
    · simp [row]
    · intro k _ diff
      simp [row, Ne.symm diff]
    · simp
  let X : NativeProbeExchange R embed site site H D := {
    exchange := S
    iso := sBlocks.unitary.1
    coiso := sBlocks.unitary.2
    copyLeft := (matrixPassNatural_copyProduct_iff _).mpr sBlocks.rowProduct
    copyRight := coarseClassPassage_copyRight T.parent T.fineCoarseParent_surjective W T.fineCoarseScale
      T.fineCoarseScale_ne_zero entry M wIso keep F.copyRight
    units := coarseClassPassage_units T.parent T.fineCoarseParent_surjective W T.fineCoarseScale
      T.fineCoarseScale_ne_zero entry M wIso keep laws F.units
    placement := (G.neutralParallel Q).series F.placement
    scale := F.scale * (w*q)
    scaleLive := mul_ne_zero F.scaleLive (mul_ne_zero wLive (T.neutralCoarseProjectorScale_ne_zero conj))
    read := by
      rw [T.neutralCoarseChart_eq_fine]
      exact placed
    }
  exact ⟨X,rfl,rfl,matchS,
    coarseClassPassage_leftAction T.parent W T.fineCoarseScale T.fineCoarseScale_ne_zero entry M wIso keep F.copyRight⟩

end SymPlGH.TwoSorted.NativeCarryChart
