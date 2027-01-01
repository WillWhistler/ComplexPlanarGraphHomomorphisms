module

public import SymPlGH.Paper.SharpCertificate.DropLetter

@[expose] public section

attribute [local simp] Function.swap

/-!
# Paid costates of the closing pads

The closing pads of the strings run from the source one to itself: the pad `N_R[1 → 1]` of `Bank_R` closing the row
strings and the pad `N_L[1 → 1]` of `Bank_L` closing the padded carries. Each occurs in the words of the seed plain or
flagged, and each occurrence has a paid costate built from the vacuum `ω` of the pad:

* plain `N_R[1 → 1]`: the paid cap of its endpoint vacuum, `ω^*`;
* flagged `N_R[1 → 1]`: the mate of the paid vacuum state, `ω^T` (times the constant of the empty mate);
* plain `N_L[1 → 1]`: the adjoint of the paid vacuum state of the identity cut of `Bank_L`, `ω^*`;
* flagged `N_L[1 → 1]`: the mate of the same state, `ω^T`.

In the coordinates `T` of the pad (an isometry), the costate contracts the letter with `conj(T ω)` (plain) or with a
nonzero constant times `T ω` (flagged), and `T ω` has norm one.

* `emptyDualPaid`: the mate of the empty cut paid to the empty cut.
* `EvenTableLetters.padChainR`, `padCapR`, `padChainRd`, `padCapRd`, and the same for `L`.
* `weight_plain`, `weight_flagged`, `norm_coord_vacuum`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Empty

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

/-- The constant of the empty mate. -/
def emptyDualScale (R : ResiduePalette P) (embed : P.field.K →+* ℂ) : Matrix Unit Unit ℂ :=
  ((((NativePacketCut.empty R embed).dual.gauge / (NativePacketCut.empty R embed).gauge : ℂˣ) : ℂ) •
    ((NativePacketCut.empty R embed).chartᴴ * (NativePacketCut.empty R embed).dual.chart))

/-- **The mate of the empty cut, paid to the empty cut.** -/
def emptyDualPaid (R : ResiduePalette P) (embed : P.field.K →+* ℂ) :
    (NativePacketCut.empty R embed).dual.PaidMap (NativePacketCut.empty R embed) (emptyDualScale R embed) :=
  NativePacketCut.PaidMap.ofRangeGaugeAlong _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by
    ext y z
    have h1 : (NativePacketCut.empty R embed).chart = emptyPacketChart := rfl
    have h2 : (NativePacketCut.empty R embed).dual.chart = reverseDualProbeChart emptyPacketChart := rfl
    simp [h1, h2, Matrix.mul_apply, emptyPacketChart, reverseDualProbeChart])

theorem emptyDualScale_ne_zero (R : ResiduePalette P) (embed : P.field.K →+* ℂ) : emptyDualScale R embed () () ≠ 0 := by
  have h1 : (NativePacketCut.empty R embed).chart = emptyPacketChart := rfl
  have h2 : (NativePacketCut.empty R embed).dual.chart = reverseDualProbeChart emptyPacketChart := rfl
  simp only [emptyDualScale, Matrix.smul_apply, smul_eq_mul, h1, h2, Matrix.mul_apply, Matrix.conjTranspose_apply,
    emptyPacketChart, reverseDualProbeChart, Matrix.of_apply, star_one, one_mul]
  simp

end Empty

section Weights

variable {B : Type} [Fintype B] [DecidableEq B] {d : ℕ}

/-- The image `T ω` of a unit vector under an isometry has norm one. -/
theorem norm_coord_vacuum (T : Matrix (Fin d × Unit) B ℂ) (iso : Tᴴ * T = 1) (ω : Matrix B Unit ℂ)
    (norm : ωᴴ * ω = 1) :
    ∑ p : Fin d, star (∑ b, T (p, ()) b * ω b ()) * ∑ b, T (p, ()) b * ω b () = 1 := by
  have e : (T * ω)ᴴ * (T * ω) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, iso, Matrix.one_mul, norm]
  have e' := congrFun (congrFun e ()) ()
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton, Matrix.one_apply_eq] using e'

/-- Some coordinate of `T ω` is not zero. -/
theorem exists_coord_vacuum_ne_zero (T : Matrix (Fin d × Unit) B ℂ) (iso : Tᴴ * T = 1) (ω : Matrix B Unit ℂ)
    (norm : ωᴴ * ω = 1) : ∃ p : Fin d, ∑ b, T (p, ()) b * ω b () ≠ 0 := by
  by_contra h
  push Not at h
  have := norm_coord_vacuum T iso ω norm
  simp [h] at this

end Weights

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "Empty" => NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding

variable (D DL DR C) in
/-- The key of the pad `N_L[1 → 1]` of `Bank_L`. -/
abbrev closingKeyL : EntranceTableKey D period phasePeriod DL DR :=
  padKeyL D DL DR (nativeSourceOne C.large) (nativeSourceOne C.large)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The coordinates of a single letter on the dual word are the conjugate coordinates. -/
theorem dual_single_coord {x : Letter} (old : ∀ a ∈ [x], a.1 ∈ E.oldLetters) (Y : E.WordPacket [x])
    (p : Fin (E.dim x.1)) (b : Y.Index) :
    (WordChain.dual old Y).coord (p, ()) b = star (Y.coord (p, ()) b) := by
  rw [WordChain.dual_coord]
  congr 2
  apply WordAssign.toList_injective [x]
  rw [WordAssign.toList_dualEquiv]
  rfl

/-! ### The pad `N_R[1 → 1]` -/

/-- The packet of the pad `N_R[1 → 1]`: the row string of degree zero. -/
abbrev padChainR : E.WordPacket [(tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)] :=
  E.rowStringChain divides twoPower 0

/-- **The plain pad `N_R[1 → 1]` capped**: the paid cap of its vacuum. -/
def padCapR : (E.padChainR divides twoPower).packet.cut.PaidMap (Empty)
    (padLastR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ :=
  (padLastR D DL DR C (rowLetter C divides twoPower)).capPaid

/-- The packet of the flagged pad `N_R[1 → 1]`. -/
abbrev padChainRd :
    E.WordPacket (WordNode.dualWord [(tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)]) :=
  WordChain.dual (E.rowStringWord_old divides twoPower 0) (E.padChainR divides twoPower)

/-- **The flagged pad `N_R[1 → 1]` capped**: the mate of the paid vacuum state. -/
def padCapRd : (E.padChainRd divides twoPower).packet.cut.PaidMap (Empty)
    (emptyDualScale D.residuePalette embed * ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum)ᵀ) :=
  (padLastR D DL DR C (rowLetter C divides twoPower)).statePaid.dualTranspose.series
    (emptyDualPaid D.residuePalette embed)

/-! ### The pad `N_L[1 → 1]` -/

/-- The packet of the pad `N_L[1 → 1]`. -/
def padChainL : E.WordPacket [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)] :=
  E.singleChain (tableLetterIndex D DL DR (closingKeyL D DL DR C), false)
    (orientedSegment D DL DR C (closingKeyL D DL DR C) false).packet
    (E.orientedCoord (closingKeyL D DL DR C) false)
    (E.orientedSegment_spec (closingKeyL D DL DR C) false).1
    (E.orientedSegment_spec (closingKeyL D DL DR C) false).2.1
    (E.orientedSegment_spec (closingKeyL D DL DR C) false).2.2.1
    (E.orientedSegment_spec (closingKeyL D DL DR C) false).2.2.2

theorem padChainL_old : ∀ a ∈ [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)], a.1 ∈ E.oldLetters := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩

/-- The paid vacuum state of the pad `N_L[1 → 1]`. -/
def padStateL : (Empty).PaidMap (E.padChainL).packet.cut DL.identityCutVacuum.vacuum where
  placed := DL.identityCutVacuum.state
  scale := DL.identityCutVacuum.stateScale
  read := by
    rw [DL.identityCutVacuum.stateRead]
    have g : (((E.padChainL).packet.cut.gauge / (Empty).gauge : ℂˣ) : ℂ) = (E.padChainL).packet.cut.gauge := by
      change (((E.padChainL).packet.cut.gauge / 1 : ℂˣ) : ℂ) = _
      rw [div_one]
    simp only [NativePacketCut.multiplier, g]
    rfl

/-- **The plain pad `N_L[1 → 1]` capped**: the adjoint of the paid vacuum state. -/
def padCapL : (E.padChainL).packet.cut.PaidMap (Empty) DL.identityCutVacuum.vacuumᴴ :=
  (E.padStateL).adjointOfGauge DL.control.mirror DL.control.conjugate DL.control.compatible
    DL.control.edge DL.control.left DL.control.right DL.atomSizeUnit (by
      have ratio : (((E.padChainL).packet.cut.gauge / (Empty).gauge : ℂˣ) : ℂ) = (DL.labelGauge : ℂ) := by
        change (((DL.labelGauge / 1 : ℂˣ)) : ℂ) = _
        rw [div_one]
      have real : star ((DL.labelGauge : ℂ)) = (DL.labelGauge : ℂ) := Complex.conj_ofReal _
      rw [ratio, real, DL.labelGauge_sq])

/-- The packet of the flagged pad `N_L[1 → 1]`. -/
abbrev padChainLd :
    E.WordPacket (WordNode.dualWord [(tableLetterIndex D DL DR (closingKeyL D DL DR C), false)]) :=
  WordChain.dual E.padChainL_old E.padChainL

/-- **The flagged pad `N_L[1 → 1]` capped**: the mate of the paid vacuum state. -/
def padCapLd : (E.padChainLd).packet.cut.PaidMap (Empty)
    (emptyDualScale D.residuePalette embed * (DL.identityCutVacuum.vacuum)ᵀ) :=
  (E.padStateL).dualTranspose.series (emptyDualPaid D.residuePalette embed)

end EvenTableLetters

end SymPlGH.Record.Direct
