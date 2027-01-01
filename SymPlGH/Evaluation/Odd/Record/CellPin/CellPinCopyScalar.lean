module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinStateAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable through `U` carries the pinned merges up to a nonzero scalar (Section 15)

See Section 15.

* `Codes.cable_pass_read_smul`: a cable carrying a map, read through equivalences, carries every matrix whose nonzero
  multiple is the read map;
* `pinCopy_state_smul`: **the old cable through `U` carries `n` to the old cable through the copy word on `κ`** when a
  nonzero multiple of `n` is the transport of the cut caps beside the copy word, read on the coordinates of `U` and `κ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-- **A cable carrying a map, read through equivalences, carries every matrix whose nonzero multiple is the read
map.** -/
theorem Codes.cable_pass_read_smul {K A B L A' B' L' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype L'] [DecidableEq L'] (eA : A' ≃ A) (eB : B' ≃ B) (eL : L' ≃ L)
    (Mo : Matrix ((K × A) × L) (L × (K × A)) ℂ) (Oo : Matrix ((K × B) × L) (L × (K × B)) ℂ)
    (σ : Matrix (K × A) (K × B) ℂ) (h : Mo * ((1 : Matrix L L ℂ) ⊗ₖ σ) = (σ ⊗ₖ (1 : Matrix L L ℂ)) * Oo)
    (n : Matrix (K × A') (K × B') ℂ) (c : ℂ) (hc : c ≠ 0)
    (hn : σ.submatrix (Prod.map id eA) (Prod.map id eB) = c • n) :
    Mo.submatrix (Prod.map (Prod.map id eA) eL) (Prod.map eL (Prod.map id eA)) * ((1 : Matrix L' L' ℂ) ⊗ₖ n) =
      (n ⊗ₖ (1 : Matrix L' L' ℂ)) * Oo.submatrix (Prod.map (Prod.map id eB) eL) (Prod.map eL (Prod.map id eB)) := by
  have r := Codes.cable_pass_read eA eB eL Mo Oo σ h _ rfl
  rw [hn, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at r
  exact smul_right_injective _ hc r

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2

/-- **The old cable through `U` carries a matrix a nonzero multiple of which is the read transport of the cut caps
beside the copy word.** -/
theorem strandPinCopy_state_smul (Sw' : N.τ → Detectors.Alpha.AWords (LObjY)) (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (ec : Z ⟶ Z) (htens : CopyPassesTensor Y (Z := Z) p)
    (hpin : ∀ cs : List PPY, (ρ_ Z).inv ≫ (Z ◁ copyPinState Y cs) ≫ p (copyPinWord Y cs) =
      (λ_ Z).inv ≫ (copyPinState Y cs ▷ Z) ≫ (copyPinWord Y cs ◁ ec))
    (habs : ∀ W : Detectors.Alpha.AWords (FObjY), (ec ▷ W) ≫ p W = p W) (V : Detectors.Alpha.AWords (LObjY))
    (pn : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) (hcs : cs.length = pn)
    (n : Matrix (Fin Y.O.k × ((Fine.wordTy (YB) (pinWord pn) × TAY) × Wv V)) (Fin Y.O.k × ((TAY) × Wv V)) ℂ)
    (k : ℂ) (hk : k ≠ 0)
    (hn : (copyTransport Y ((λ_ (cellPinX Y N Sw' c V)).inv ≫ (pinStateAt Y cs hcs ▷ cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) =
      k • n) :
    (strandCopyOld Y Z p (cellPinU Y N Sw' pn c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm) (eZ).symm)
        (Prod.map (eZ).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' pn c V hr).symm)) *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ n) =
      (n ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) * strandPinCopyOld Y N Sw Sw' A g Z eZ p V c hr := by
  kernel_exact
    Codes.cable_pass_read_smul (cellPinUEquiv Y N Sw Sw' pn c V hr).symm (cellPinKappa Y N Sw Sw' c V hr).symm
      (eZ).symm _ _ _
      (strandCopyOld_stateCut Y Z p ec htens (cellPinX Y N Sw' c V) (pinStateAt Y cs hcs) (strandPinStateAt_transparent Y Z p ec hpin cs hcs) (habs _)) n k hk hn

/-- **The old cable through `U` carries a matrix a nonzero multiple of which is the read transport of the cut caps
beside the copy word.** -/
theorem pinCopy_state_smul (Sw' : N.τ → Detectors.Alpha.AWords (LObjY)) (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (p : ℕ) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) (hcs : cs.length = p)
    (n : Matrix (Fin Y.O.k × ((Fine.wordTy (YB) (pinWord p) × TAY) × Wv V)) (Fin Y.O.k × ((TAY) × Wv V)) ℂ)
    (k : ℂ) (hk : k ≠ 0)
    (hn : (copyTransport Y ((λ_ (cellPinX Y N Sw' c V)).inv ≫ (pinStateAt Y cs hcs ▷ cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) =
      k • n) :
    (copyOld Y x (cellPinU Y N Sw' p c V)).submatrix
        (Prod.map (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (liftBaseEquiv Y x).symm)
        (Prod.map (liftBaseEquiv Y x).symm (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm)) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ n) =
      (n ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) * pinCopyOld Y N Sw Sw' x V c hr :=
  by kernel_exact strandPinCopy_state_smul (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (Sw' := Sw') (V := V) (c := c) (hr := hr) (cs := cs) (hcs := hcs) (n := n) (k := k) (hk := hk) (hn := hn) (pn := p) (ec := 𝟙 _) (htens := vacStrand_copyPassesTensor Y x) (hpin := fun cs => by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]; kernel_exact copyPinState_transparent Y x cs) (habs := fun W => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]) (N := N) (Sw := Sw) ..

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
