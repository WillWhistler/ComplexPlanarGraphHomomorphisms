module

public import SymPlGH.Paper.Section15CentreLetters
public import SymPlGH.Paper.Section15CentreTowerCorner
public import SymPlGH.Paper.Section15ExtensionBridgeTensor
public import SymPlGH.Paper.Section15CentreWire
public import SymPlGH.Evaluation.Odd.Fine.BalancedStates
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of the refined cut and the summand states (Lemma 15.17(b), step 15.p.4)

The host letter of the tower is the two strands in succession at every stage (`stage_host_successive`): at the base
the compressed passage of the tensor carrier is the successive compressed passage, and the host passes each new copy
of the centre by the two strand passages in succession. Read in numbered coordinates
(`numberedPass_successive`), the host letter at a corner `V'` is the opened tensor carrier of the two opened strand
letters, and the balanced product of the two strand letters is its opening (`FineCentreWire.hostIso`).

A column of the reference opened by the host, natural for the right action of the reference, is a state of the
balanced product of the two strand letters at `V'` (`FineCentreWire.columnState`): its compression to `V'`, carried
by the comparison. For the summand columns this gives the summand states (`FineCentreWire.summandState`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

/-- **Reading in numbered coordinates commutes with the successive passage of two letters.** -/
theorem numberedPass_successive {X : Type} [Fintype X] [DecidableEq X] {k' : ℕ} (ι : Matrix X (Fin k') ℂ)
    (iso' : ι * ιᴴ = 1) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (a : Matrix (Y × X) (X × Y) ℂ) (b : Matrix (Z × X) (X × Z) ℂ) :
    numberedPass ι (successiveCarrierPassage a b) =
      successiveCarrierPassage (numberedPass ι a) (numberedPass ι b) := by
  rw [← conjTranspose_conjTranspose (numberedPass ι (successiveCarrierPassage a b)), numberedPass_adjoint,
    successiveCarrierPassage_adjoint, wireConj_successive ι iso', ← numberedPass_adjoint, ← numberedPass_adjoint,
    ← successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCentreWire

/-- The centre wire of the component `c`. -/
local notation "Wc" => FineCut.centreWire c

/-- **The host letter of the tower is the two strand letters in succession, at every stage.** -/
theorem stage_host_successive : ∀ n,
    ((Wc).towerData.stage n).c none =
      successiveCarrierPassage (((Wc).towerData.stage n).c (some true)) (((Wc).towerData.stage n).c (some false))
  | 0 => CodeFamily.compPass_tensor (R := c.R) (d.strandCarrier true) (d.strandCarrier false)
  | n + 1 => by
    rw [CentreTowerData.stage_succ]
    show successiveCablePassage (((Wc).towerData.stage n).c none)
        (successiveCarrierPassage (FineCut.zStrand c true) (FineCut.zStrand c false)) =
      successiveCarrierPassage (successiveCablePassage (((Wc).towerData.stage n).c (some true))
          (FineCut.zStrand c true))
        (successiveCablePassage (((Wc).towerData.stage n).c (some false)) (FineCut.zStrand c false))
    rw [stage_host_successive n]
    exact (successiveCarrierPassage_successiveCablePassage _ _ _ _).symm

/-- The host letter of the centre-refined reference in numbered coordinates is the two numbered strand letters in
succession. -/
theorem numbered_host_successive :
    numberedPass (Wc).refNumbering ((Wc).centreRef.c none) =
      successiveCarrierPassage (numberedPass (Wc).refNumbering ((Wc).centreRef.c (some true)))
        (numberedPass (Wc).refNumbering ((Wc).centreRef.c (some false))) := by
  rw [show (Wc).centreRef.c none = _ from stage_host_successive (Wc).z]
  exact numberedPass_successive _ finNumbering_iso' _ _

variable (W : FineCentreWire c) {r' : ℕ} {V' : Matrix (Fin W.refDim) (Fin r') ℂ}
  (hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws)
  (hpass : ∀ p : Bool, PassesCarrier W.refMul W.refUnit
    (numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ))

/-- **The opened host at the corner**: the opened tensor carrier of the two opened strand letters. -/
abbrev hostOpened :=
  succTensor (W.centreLetters hV' hp' hpass true).toCarrier (W.centreLetters hV' hp' hpass false).toCarrier

/-- **The balanced product of the two strand letters at the corner is the opened host.** -/
abbrev hostIso :
    BimCat.tensorObj (W.centreLetters hV' hp' hpass true).letter (W.centreLetters hV' hp' hpass false).letter ≅
      (hostOpened W hV' hp' hpass).letter :=
  succTensorIso (W.centreLetters hV' hp' hpass true).toCarrier (W.centreLetters hV' hp' hpass false).toCarrier

/-! ### States of the host from columns of the opened reference -/

variable {W hV' hp' hpass}

/-- The compression of a column of the numbered reference opened by the host to the corner. -/
abbrev cornerColumn (s : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ) :
    Matrix (hostOpened W hV' hp' hpass).letter.bim.ι Unit ℂ :=
  (hostOpened W hV' hp' hpass).Wᴴ * s

/-- The right action of an element of the reference on a compressed column natural for it. -/
theorem rightW_mul_Wadj {Xg : Type} [Fintype Xg] [DecidableEq Xg] {m : Matrix Xg (Xg × Xg) ℂ}
    {η : Matrix Xg Unit ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {r : ℕ} {V : Matrix Xg (Fin r) ℂ}
    {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    (D : OpenedCarrierData laws std hV hp) {s : Matrix (Xg × D.Y) Unit ℂ} {T : Matrix Xg Xg ℂ}
    (hs : openedRight m η D.c T * s = (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * s) (hT : T ∈ regularAlg m laws) :
    D.rightW T * (D.Wᴴ * s) = ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (D.Wᴴ * s) := by
  unfold OpenedCarrierData.rightW
  calc D.Wᴴ * openedRight m η D.c T * D.W * (D.Wᴴ * s)
      = D.Wᴴ * (openedRight m η D.c T * (D.W * D.Wᴴ)) * s := by simp only [Matrix.mul_assoc]
    _ = D.Wᴴ * (D.W * D.Wᴴ * openedRight m η D.c T) * s := by rw [D.proj_openedRight]
    _ = (D.Wᴴ * D.W) * D.Wᴴ * (openedRight m η D.c T * s) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [D.W_iso, Matrix.one_mul, hs, ← Matrix.mul_assoc, ← D.left_Wadj hT, Matrix.mul_assoc]

theorem mulVec_col {α β : Type} [Fintype β] (M : Matrix α β ℂ) (v : Matrix β Unit ℂ) :
    (M *ᵥ fun i => v i ()) = fun i => (M * v) i () := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **A column natural for the right action of the reference compresses to a balanced vector of the opened host.** -/
theorem cornerColumn_balanced {s : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s)
    (b : cornerAlg hV') :
    (hostOpened W hV' hp' hpass).letter.bim.right (op b) *ᵥ (fun i => cornerColumn s i ()) =
      (hostOpened W hV' hp' hpass).letter.bim.left b *ᵥ (fun i => cornerColumn s i ()) := by
  rw [mulVec_col, mulVec_col, OpenedCarrierData.letter_right, OpenedCarrierData.letter_left, unop_op]
  exact congrArg (fun M => fun i => M i ())
    (rightW_mul_Wadj (hostOpened W hV' hp' hpass) (hs _ (Supported.pre b).2) (Supported.pre b).2)

/-- **The state of the balanced product of the strand letters at the corner** given by a column of the numbered
reference opened by the host that is natural for the right action of the reference. -/
def columnState {s : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s) :
    𝟙_ (BalObj (openedLetters (W.centreLetters hV' hp' hpass))) ⟶
      letterObj (openedLetters (W.centreLetters hV' hp' hpass)) true ⊗
        letterObj (openedLetters (W.centreLetters hV' hp' hpass)) false :=
  show 𝟙_ (BimCat (cornerRefFrobenius hV')) ⟶
      BimCat.tensorObj (W.centreLetters hV' hp' hpass true).letter (W.centreLetters hV' hp' hpass false).letter from
    BimCat.balancedState (hostOpened W hV' hp' hpass).letter (fun i => cornerColumn s i ())
      (cornerColumn_balanced hs) ≫ (hostIso W hV' hp' hpass).inv

/-- The flat value at the unit of a column state is the comparison of the compressed column. -/
theorem columnState_unitVec {s : Matrix (Fin W.refDim × (hostOpened W hV' hp' hpass).Y) Unit ℂ}
    (hs : ∀ T ∈ regularAlg W.refMul W.centreChain.laws,
      openedRight W.refMul W.refUnit (hostOpened W hV' hp' hpass).c T * s =
        (T ⊗ₖ (1 : Matrix (hostOpened W hV' hp' hpass).Y (hostOpened W hV' hp' hpass).Y ℂ)) * s) :
    BimCat.mat (BalObj.hom (columnState hs)) *ᵥ BimCat.unitVec (cornerRefFrobenius hV') =
      BimCat.mat (hostIso W hV' hp' hpass).inv *ᵥ (fun i => cornerColumn s i ()) := by
  unfold columnState
  erw [BimCat.mat_comp, ← Matrix.mulVec_mulVec, BimCat.mat_balancedState_unitVec]

/-- **At the centre wire of the component the opened host is the host letter of the tower** in numbered
coordinates. -/
theorem hostOpened_c {r' : ℕ} {V' : Matrix (Fin (FineCut.centreWire c).refDim) (Fin r') ℂ}
    (hV' : CornerData (regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws) V')
    (hp' : V' * V'ᴴ ∈ regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws)
    (hpass : ∀ p : Bool, PassesCarrier (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p))) (V' * V'ᴴ)) :
    (hostOpened (FineCut.centreWire c) hV' hp' hpass).c =
      numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c none) :=
  numbered_host_successive.symm

end FineCentreWire

end SymPlGH.Paper.Section15
