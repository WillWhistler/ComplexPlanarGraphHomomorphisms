module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product and the unit of a code of the cell on its range, at its opened word (Lemma 15.17)

Lemma 15.17 (the codes of the cell opened at their words), Lemma 15.17 (the
action of `J` read through one opening).

For a code of the cell on a word `U` (`CellWordCode`), the isometry `embR` of its range carries the product and the
unit of the code on its range to those at the opened word: `mulW (embR ⊗ embR) = embR m` (`mulW_embR`) and
`embR η = unitW` (`embR_unit`): the product and the unit are fixed by the projection (`mu ≫ e = mu`, `u ≫ e = u`),
and `embR embRᴴ` is the reading of the projection. Entrywise (`mulW_embR_apply`, `embR_unit_apply`) these carry the
product and the unit of the code to those of an action of the coordinates of the opened word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section FixedBy

variable {R C I J X B : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype J] [Fintype X]

/-- A reindexed matrix fixed on the left: `M N = N` gives `M[e, e] N[e, f] = N[e, f]`. -/
theorem submatrix_mul_fix {M : Matrix R R ℂ} {N : Matrix R C ℂ} (hMN : M * N = N) (e₁ : I ≃ R) (e₂ : J → C) :
    M.submatrix e₁ e₁ * N.submatrix e₁ e₂ = N.submatrix e₁ e₂ := by
  rw [Matrix.submatrix_mul_equiv, hMN]

/-- A scaled product fixed on the left by its first factor's fixer. -/
theorem smul_mul_mul_fix {E : Matrix I I ℂ} {N : Matrix I J ℂ} (hEN : E * N = N) (a : ℂ) (Mx : Matrix J X ℂ)
    (Bc : Matrix X B ℂ) : E * (a • (N * Mx * Bc)) = a • (N * Mx * Bc) := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEN]

/-- A scaled product fixed on the left by its first factor's fixer. -/
theorem smul_mul_fix {E : Matrix I I ℂ} {N : Matrix I J ℂ} (hEN : E * N = N) (a : ℂ) (Mx : Matrix J X ℂ) :
    E * (a • (N * Mx)) = a • (N * Mx) := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hEN]

end FixedBy

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AlphY Notation.CBaseY Notation.CRLY Notation.YB
  Notation.BDY

set_option hygiene false in

/-- **The reading at the cell takes composites of actual maps to products**, in the coordinates of the opened
words. -/
theorem rhat_comp {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) :
    rhat Y (f ≫ g) = rhat Y g * rhat Y f := by
  have h := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf hg
  unfold rhat
  simp only [h, Matrix.submatrix_mul_equiv]

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The product at the opened word is fixed by the reading of the projection** (`mu ≫ e = mu`). -/
theorem rhat_e_mulW : rhat Y e * K.mulW = K.mulW := by
  have h0 := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) K.hmu K.he
  have h1 : (CRLY) e * (CRLY) mu = (CRLY) mu := h0.symm.trans (congrArg (fun g => (CRLY) g) K.mul_proj)
  have h : rhat Y e * K.rhatMul = K.rhatMul := submatrix_mul_fix h1 _ _
  exact smul_mul_mul_fix h _ _ _

/-- **The unit at the opened word is fixed by the reading of the projection** (`u ≫ e = u`). -/
theorem rhat_e_unitW : rhat Y e * K.unitW = K.unitW := by
  have hc := (rhat_comp Y K.hu K.he).symm.trans (congrArg (rhat Y) K.unit_proj)
  exact smul_mul_fix hc _ _

/-- **The isometry of the range carries the product of the code on its range to the product at the opened word**
(Lemma 15.17): `mulW (embR ⊗ embR) = embR m`. -/
theorem mulW_embR (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U))) :
    K.mulW * (K.embR ⊗ₖ K.embR) = K.embR * K.codeR.m := by
  rw [← K.mul_eq_r hpass, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.embR_range, K.rhat_e_mulW]

/-- **The isometry of the range carries the unit of the code on its range to the unit at the opened word**
(Lemma 15.17): `embR η = unitW`. -/
theorem embR_unit : K.embR * K.codeR.η = K.unitW := by
  rw [← K.unit_eq_r, ← Matrix.mul_assoc, K.embR_range, K.rhat_e_unitW]

/-- **The product of the code on its range, carried to the opened coordinates**, entrywise:
`Σ_(v, w) embR(v, h) embR(w, h') mulW(w', (v, w)) = Σ_g m(g, (h, h')) embR(w', g)`. -/
theorem mulW_embR_apply (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U)))
    (w' : openedIdx S (keptWord Y U)) (h h' : K.codeR.H) :
    ∑ v, ∑ w, K.embR v h * K.embR w h' * K.mulW w' (v, w) = ∑ g, K.codeR.m g (h, h') * K.embR w' g := by
  have e := congrFun (congrFun (K.mulW_embR hpass) w') (h, h')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [kroneckerMap_apply] at e
  refine (Eq.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring) e).trans ?_
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- **The unit of the code on its range, carried to the opened coordinates**, entrywise:
`Σ_g embR(x, g) η(g) = unitW(x)`. -/
theorem embR_unit_apply (x : openedIdx S (keptWord Y U)) :
    ∑ g, K.embR x g * K.codeR.η g () = K.unitW x () := by
  have e := congrFun (congrFun K.embR_unit x) ()
  rwa [Matrix.mul_apply] at e

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
