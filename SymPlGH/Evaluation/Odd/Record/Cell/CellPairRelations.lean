module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative units of the codes of the cell pass the old codes as the pair (Lemma 15.17)

Lemma 15.17
(the bundle over the one-slot algebra and its relative unit), Lemma 13.19.

The new codes of the cell are its codes on their ranges, given at the left letters (`cellLeftOpenedCode`), in the
opened coordinates of their words (the isometry `embR`). For these:

* `relOpened`, `relOpened_oldNatural`, `relR_eq_opened`: the relative unit of a code on its range is its relative unit
  in the opened coordinates (the reading of the unit at the points of the one-slot algebra) read on the range, and the
  latter is natural for the old codes;
* `cellCode_relMix`, `cell_relMix`: the relative unit passing an old code through a new code is the pair passing the
  old code (`RelMix`), by `mix_rel` from the old naturality of the opened relative unit and of the range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_mul mul_ofEquiv)
open scoped Kronecker

/-- The identity read on new row coordinates is the matrix of the inverse equivalence. -/
theorem one_submatrix_eq_ofEquiv {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    (1 : Matrix Y Y ℂ).submatrix e id = ofEquiv e.symm := by
  ext x y
  simp only [Matrix.submatrix_apply, id, Matrix.one_apply, SymPlGH.OrderedCoordinateMatrix.ofEquiv_apply,
    Equiv.eq_symm_apply]

/-- A matrix read on new coordinates of both sides and on the image of a third equivalence, back on the first
coordinates. -/
theorem conj_ofEquiv_submatrix {I A J B Q : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq A]
    [DecidableEq J] (e : I ≃ A) (f : J ≃ B) (g : J ≃ Q) (Mx : Matrix A B ℂ) :
    (ofEquiv e.symm)ᴴ * (Mx.submatrix e f * ofEquiv g.symm) = Mx.submatrix id (f ∘ g.symm) := by
  rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul, mul_ofEquiv]
  ext a p
  simp only [Matrix.submatrix_apply, id, Function.comp_apply, Equiv.apply_symm_apply]

/-- A matrix followed by the matrix of an equivalence, read on new column coordinates. -/
theorem mul_ofEquiv_submatrix {A B Q Q' : Type} [Fintype B] [DecidableEq B] (N : Matrix A B ℂ) (c : B ≃ Q)
    (d : Q' ≃ Q) : (N * ofEquiv c.symm).submatrix id d = N.submatrix id (c.symm ∘ d) := by
  rw [mul_ofEquiv]
  rfl

/-- Naturality of a passage for a map gives naturality of the adjoint passages for the adjoint map. -/
theorem adj_passNatural {A B U : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype U]
    [DecidableEq U] (p : Matrix (A × U) (U × A) ℂ) (o : Matrix (B × U) (U × B) ℂ) (M : Matrix B A ℂ)
    (h : p * ((1 : Matrix U U ℂ) ⊗ₖ Mᴴ) = (Mᴴ ⊗ₖ (1 : Matrix U U ℂ)) * o) :
    oᴴ * (M ⊗ₖ (1 : Matrix U U ℂ)) = ((1 : Matrix U U ℂ) ⊗ₖ M) * pᴴ := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h'
  exact h'.symm

/-- **The relative unit passes a code realized in a range as the pair passes**, when the relative unit in the ambient
coordinates is natural for the passages and so is the range. -/
theorem mix_rel {A B U H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype U]
    [DecidableEq U] [Fintype H] [DecidableEq H] (Oc : Matrix (B × U) (U × B) ℂ) (Pp : Matrix (A × U) (U × A) ℂ)
    (E : Matrix B H ℂ) (ER : Matrix B A ℂ)
    (hE : Pp * ((1 : Matrix U U ℂ) ⊗ₖ ERᴴ) = (ERᴴ ⊗ₖ (1 : Matrix U U ℂ)) * Oc)
    (hR : Oc * ((1 : Matrix U U ℂ) ⊗ₖ (E * Eᴴ)) = ((E * Eᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * Oc)
    (iso : Eᴴ * E = 1) :
    ((E ⊗ₖ (1 : Matrix U U ℂ))ᴴ * Oc * ((1 : Matrix U U ℂ) ⊗ₖ E))ᴴ * ((Eᴴ * ER) ⊗ₖ (1 : Matrix U U ℂ)) =
      ((1 : Matrix U U ℂ) ⊗ₖ (Eᴴ * ER)) * Ppᴴ := by
  have hPi : (E * Eᴴ)ᴴ = E * Eᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hRa := adj_passNatural Oc Oc (E * Eᴴ) (by rw [hPi]; exact hR)
  have hEa := adj_passNatural Pp Oc ER hE
  have e1 : ((E ⊗ₖ (1 : Matrix U U ℂ))ᴴ * Oc * ((1 : Matrix U U ℂ) ⊗ₖ E))ᴴ =
      ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * Ocᴴ * (E ⊗ₖ (1 : Matrix U U ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e2 : (E ⊗ₖ (1 : Matrix U U ℂ)) * ((Eᴴ * ER) ⊗ₖ (1 : Matrix U U ℂ)) =
      ((E * Eᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * (ER ⊗ₖ (1 : Matrix U U ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc]
  have e3 : ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ (E * Eᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ ER) =
      (1 : Matrix U U ℂ) ⊗ₖ (Eᴴ * ER) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, ← Matrix.mul_assoc Eᴴ E, iso, Matrix.one_mul]
  calc ((E ⊗ₖ (1 : Matrix U U ℂ))ᴴ * Oc * ((1 : Matrix U U ℂ) ⊗ₖ E))ᴴ * ((Eᴴ * ER) ⊗ₖ (1 : Matrix U U ℂ))
      = ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * (Ocᴴ * ((E * Eᴴ) ⊗ₖ (1 : Matrix U U ℂ))) * (ER ⊗ₖ (1 : Matrix U U ℂ)) := by
        rw [e1, Matrix.mul_assoc, e2]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * (((1 : Matrix U U ℂ) ⊗ₖ (E * Eᴴ)) * Ocᴴ) * (ER ⊗ₖ (1 : Matrix U U ℂ)) := by
        rw [hRa]
    _ = ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ (E * Eᴴ)) * (Ocᴴ * (ER ⊗ₖ (1 : Matrix U U ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix U U ℂ) ⊗ₖ E)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ (E * Eᴴ)) * (((1 : Matrix U U ℂ) ⊗ₖ ER) * Ppᴴ) := by
        rw [hEa]
    _ = ((1 : Matrix U U ℂ) ⊗ₖ (Eᴴ * ER)) * Ppᴴ := by rw [← Matrix.mul_assoc, e3]

/-- **A carrier is naturally the carrier beside the unit carrier**, on the coordinates beside the point. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.Carrier.hom_tensor_unitC {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : CodeFamily σ} {X : Type} [Fintype X] [DecidableEq X] (Pc : F.Carrier X) :
    CodeFamily.Carrier.Hom Pc (Pc.tensor (CodeFamily.Carrier.unitC F)) (ofEquiv (Equiv.prodPUnit X).symm) := by
  have h := (CodeFamily.Carrier.Hom.id Pc).ofEquiv (Equiv.refl X) (Equiv.prodPUnit X)
  rw [Carrier.ofEquiv_refl, Equiv.coe_refl, one_submatrix_eq_ofEquiv] at h
  have e : Pc.tensor (CodeFamily.Carrier.unitC F) = Pc.ofEquiv (Equiv.prodPUnit X) :=
    CodeFamily.Carrier.ext_pass (funext fun s => successiveCarrierPassage_literal_right (Pc.pass s))
  rw [e]
  exact h

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.TUPY Notation.CRLY Notation.PTE

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-! ### The relative unit in the opened coordinates -/

/-- **The coordinates of the opened word of the empty word**: the points of the one-slot algebra. -/
abbrev unitIdxEquiv : openedIdx S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ≃ oneSlotPt S :=
  Equiv.prodPUnit (oneSlotPt S)

/-- **The points of the one-slot algebra in the opened coordinates of the empty word.** -/
abbrev unitIdxMat : Matrix (openedIdx S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) (oneSlotPt S) ℂ :=
  ofEquiv (unitIdxEquiv Y).symm

/-- **The points of the one-slot algebra are natural for the outer codes** in the opened coordinates of the empty
word. -/
theorem pin_oldNatural_unit :
    CodeFamily.Carrier.Hom (pinCarrier S) (oldCarrier S (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))))
      (unitIdxMat Y) :=
  Carrier.hom_tensor_unitC (pinCarrier S)

/-- **The relative unit of a code of the cell in the opened coordinates**: the reading of the unit at the points of
the one-slot algebra. -/
abbrev relOpened (_K : CellWordCode Y U e mu u) : Matrix (openedIdx S (keptWord Y U)) (oneSlotPt S) ℂ :=
  rhat Y u * unitIdxMat Y

/-- **The relative unit in the opened coordinates is natural for the outer codes** (Lemma 15.17, old naturality): the
unit is an actual map. -/
theorem relOpened_oldNatural :
    CodeFamily.Carrier.Hom (pinCarrier S) (oldCarrier S (keptWord Y U)) (relOpened Y K) :=
  (pin_oldNatural_unit Y).comp (rhat_oldNatural Y K.hu)

set_option maxHeartbeats 340000 in
/-- **The relative unit of a code on its range is the opened relative unit read on the range.** -/
theorem relR_eq_opened :
    (show Matrix K.codeR.H (S.outer.X false × S.outer.X true) ℂ from K.relR) = K.embRᴴ * relOpened Y K := by
  have h1 := conj_ofEquiv_submatrix (keptIdxEquiv Y U) (keptIdxEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))
    (unitIdxEquiv Y) ((CRLY) u)
  have h3 := mul_ofEquiv_submatrix (cellUnitRead Y u.hom) (Equiv.prodPUnit (TUPY)) (PTE)
  rw [← rightUnitorMat_conjTranspose_eq_ofEquiv] at h3
  have key : K.embᴴ * relOpened Y K =
      ((cellUnitRead Y u.hom * (CodeFamily.Carrier.rightUnitorMat (TUPY))ᴴ).submatrix id (PTE) :
        Matrix K.code.H (oneSlotPt S) ℂ) :=
    h1.trans h3.symm
  rw [show K.embRᴴ * relOpened Y K = K.rangeIsoᴴ * (K.embᴴ * relOpened Y K) from
    (congrArg (fun M => M * relOpened Y K) (Matrix.conjTranspose_mul K.emb K.rangeIso)).trans
      (Matrix.mul_assoc _ _ _), key]
  rfl

/-- **The relative unit of a code of the cell passes an old code as the pair passes it**, in the opened form of the
relative unit (Lemma 15.17). -/
theorem cellCode_relMixOpened (Hd : CellLetterData Y K Pw) (s : Bool) :
    (oldMix S K.codeR (keptWord Y U) K.embR s)ᴴ *
        ((K.embRᴴ * relOpened Y K) ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) =
      ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ (K.embRᴴ * relOpened Y K)) * ((pinCarrier S).pass s)ᴴ := by
  have hE : (pinCarrier S).pass s * ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ (relOpened Y K)ᴴ) =
      ((relOpened Y K)ᴴ ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) * oldCable S s (keptWord Y U) :=
    (matrixCarrierNaturality_iff_block _ _ _).mpr ((relOpened_oldNatural Y K).adjoint s)
  have hR : oldCable S s (keptWord Y U) * ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ (K.embR * K.embRᴴ)) =
      ((K.embR * K.embRᴴ) ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) * oldCable S s (keptWord Y U) :=
    (matrixCarrierNaturality_iff_block _ _ _).mpr (Hd.oldE s)
  exact mix_rel (oldCable S s (keptWord Y U)) ((pinCarrier S).pass s) K.embR (relOpened Y K) hE hR K.embR_iso

/-- **(F2) at a code of the cell, old codes** (Lemma 15.17): the relative unit passing an old code through the
code is the pair passing the code; the relative unit in the opened coordinates is old-natural, and so is the range of
the code. -/
theorem cellCode_relMix (Hd : CellLetterData Y K Pw) (s : Bool) :
    (show Matrix (K.codeR.H × (S.outer.toFrob.code s).H) ((S.outer.toFrob.code s).H × K.codeR.H) ℂ from
        oldMix S K.codeR (keptWord Y U) K.embR s)ᴴ *
      ((show Matrix K.codeR.H (S.outer.X false × S.outer.X true) ℂ from K.relR) ⊗ₖ
        (1 : Matrix (S.outer.toFrob.code s).H (S.outer.toFrob.code s).H ℂ)) =
    ((1 : Matrix (S.outer.toFrob.code s).H (S.outer.toFrob.code s).H ℂ) ⊗ₖ
        (show Matrix K.codeR.H (S.outer.X false × S.outer.X true) ℂ from K.relR)) *
      (codePassPair S.outer s)ᴴ := by
  rw [relR_eq_opened Y K, show codePassPair S.outer s = (pinCarrier S).pass s from (pinCarrier_pass S s).symm]
  exact cellCode_relMixOpened Y K Pw Hd s

section Family

variable {τ : Type} [Fintype τ] [DecidableEq τ] {Uf : τ → Detectors.Alpha.AWords (LObjY)}
  {ef : ∀ t, Uf t ⟶ Uf t} {muf : ∀ t, Uf t ⊗ Uf t ⟶ Uf t} {uf : ∀ t, 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Uf t}
  (Kf : ∀ t, CellWordCode Y (Uf t) (ef t) (muf t) (uf t))
  {Pif : ∀ t, aread (AlphY).obj (Uf t) ⟶ aread (AlphY).obj (Uf t)}
  (Pwf : ∀ t, LetterPasses (AlphY) (Uf t) (ef t).hom (Pif t) (muf t).hom (uf t).hom) (hper : 2 < period)
  (Hdf : ∀ t, CellLetterData Y (Kf t) (Pwf t))

/-- **The new codes of the cell**: its codes on their ranges, given at the left letters, as codes realized in opened
words. -/
abbrev cellDt : τ → OpenedCode S :=
  fun t => (cellLeftOpenedCode Y (Kf t) (Pwf t) hper (Hdf t)).toOpenedCode Y.M Y.conj Y.keep Y.xfer

variable (L : CrossLaws (cellDt Y Kf Pwf hper Hdf))

end Family

end RNatCell

end SymPlGH.Evaluation.Odd.Record
