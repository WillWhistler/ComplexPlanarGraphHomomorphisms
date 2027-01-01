module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinStateRead
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePinCutChain
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported cut caps of a list of position pairs are the chain of the cut coevaluations (Section 15)

Lemma 15.16 (the pins of the points of positive rank in a word of `V` and `Vᵛ`), Lemma 15.17 (with several independent
pairs the merges are made one pair at a time), Section 15.

At the cell of a support pair (`RNatCell`), with `T` the transport to the openings of the base words:

* `copyPinListEquiv cs`: the coordinates of the word `(W Wᵛ)^n` of a list of `n` position pairs as `(Fin q × Fin q)^n`;
* `copyTransportE_pinCap_wireCut`: **the transported cut cap at a position pair `x` is the cut coevaluation**
  `wireCut 1 x` of the left shore;
* `copyTransportE_pinCaps_chain`: **the transported tensor product of the cut caps at a list of position pairs is the
  chain `midPinChain (wireCut 1)` of the cut coevaluations**, in the order of the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false


namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The entries of a chain beside the identity, regrouped, after a matrix. -/
theorem chain_kron_mul_apply {Pw Pw' Ta Wv : Type} [Fintype Pw'] [DecidableEq Pw'] [Fintype Ta] [DecidableEq Ta]
    [Fintype Wv] [DecidableEq Wv] (Ch : Matrix (X × Pw') X ℂ) (f : Pw → Pw')
    (Tk : Matrix (X × (Ta × Wv)) (X × (Ta × Wv)) ℂ) (t : X) (w : Pw) (τ : Ta) (v : Wv) (t₀ : X) (τ₀ : Ta)
    (v₀ : Wv) :
    ((Ch.submatrix (Prod.map id f) id ⊗ₖ (1 : Matrix (Ta × Wv) (Ta × Wv) ℂ)).submatrix
        (fun r : X × ((Pw × Ta) × Wv) => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id * Tk) (t, ((w, τ), v))
        (t₀, (τ₀, v₀)) = ∑ t₁, Ch (t, f w) t₁ * Tk (t₁, (τ, v)) (t₀, (τ₀, v₀)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Prod.map_apply, id, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Coordinates of a family over lists as powers**, from those of the empty list and of each step. -/
def listPowEquiv {α W : Type} (Gc : List α → Type) (nil : Gc [] ≃ Unit) (step : ∀ c cs, Gc (c :: cs) ≃ W × Gc cs) :
    ∀ cs : List α, Gc cs ≃ SymPlGH.Evaluation.Frames.CodeFamily.powTy W cs.length
  | [] => nil
  | c :: cs => (step c cs).trans ((Equiv.refl W).prodCongr (listPowEquiv Gc nil step cs))

/-- The identity on coordinates beside a type with one element, at the unit. -/
theorem one_prod_apply_of {W : Type} [DecidableEq W] (t t₀ : X) (x y : W) (h : ∀ a b : W, a = b) :
    (1 : Matrix (X × W) (X × W) ℂ) (t, x) (t₀, y) = if t = t₀ then 1 else 0 := by
  rw [Matrix.one_apply]
  by_cases e : t = t₀
  · subst e; simp [h x y]
  · simp [e]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.PPY

/-- The cuts `z^L_l z^R_r` of a list of position pairs. -/
abbrev copyCuts (cs : List PPY) : List (𝟙_ (FEWY) ⟶ 𝟙_ (FEWY)) := cs.map fun c => (FExtY).zL c.1 ≫ (FExtY).zR c.2

/-- The coordinates of the word `W Wᵛ` as `Fin q × Fin q`. -/
def copyPairEquiv : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj [false, true])) ≃ Fin q × Fin q :=
  (Equiv.cast (copy_pairWordTy Y)).trans ((Equiv.refl (Fin q)).prodCongr (Equiv.prodPUnit (Fin q)))

set_option maxHeartbeats 1000000 in
/-- The coordinates of the empty word of cuts are `Unit`. -/
theorem copy_nilWordTy :
    Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (ChainData.pinWordList (copyCuts Y [])))) = Unit := rfl

/-- **The coordinates of the word `(W Wᵛ)^n` of a list of `n` position pairs** as `(Fin q × Fin q)^n`, pair by
pair. -/
def copyPinListEquiv (cs : List PPY) :
    Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (ChainData.pinWordList (copyCuts Y cs)))) ≃
      powTy (Fin q × Fin q) cs.length :=
  listPowEquiv (fun cs => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (ChainData.pinWordList (copyCuts Y cs)))))
    (Equiv.cast (copy_nilWordTy Y))
    (fun _ cs => ((FWAY) [false, true] (ChainData.pinWordList (copyCuts Y cs))).trans
      ((copyPairEquiv Y).prodCongr (Equiv.refl _))) cs

/-- The cut coevaluation at a position pair on the passage of the reference past `L1`, with the cut read through
the transport. -/
theorem wireCut_eq_copyCut (c : PPY) :
    Y.M.wireCut Y.O 1 c =
      (ltensorMat ((outerCodeFamily _ _ Y.M.hL Y.M.hR).compPass Y.M.L1 Y.O.sort Y.O.res.ι)
          (copyCutMat Y ((FExtY).zL c.1 ≫ (FExtY).zR c.2) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ copyCoevMat (q := q))).submatrix id (fun t => (t, ())) := by
  have hm := mergeOne_adjoint_single_mul S.outer Y.O c (Y.M.refPin) Y.M.flipsL Y.M.flipsR
  rw [copyCutMat_pos, ← hm, copyCoevMat_eq]
  unfold OddSupportPair.ShoreMatrices.wireCut
  rw [one_smul]
  rfl

/-- **The transported cut cap at a position pair is the cut coevaluation of the left shore** at that pair. -/
theorem copyTransportE_pinCap_wireCut (c : PPY) (t : Fin Y.O.k) (y : Fin q × Fin q) (t₁ : Fin Y.O.k) :
    Y.M.wireCut Y.O 1 c (t, y) t₁ =
      copyTransportE Y ((FExtY).pinCap ((FExtY).zL c.1 ≫ (FExtY).zR c.2)) (t, (copyPairEquiv Y).symm y) (t₁, ()) :=
  (congrFun (congrFun (wireCut_eq_copyCut Y c) (t, y)) t₁).trans
    (congrFun (congrFun (copyTransportE_pinCap_std Y ((FExtY).zL c.1 ≫ (FExtY).zR c.2))
      (t, (copyPairEquiv Y).symm y)) (t₁, ())).symm

set_option maxHeartbeats 8000000 in
/-- **The transported tensor product of the cut caps at a list of position pairs is the chain of the cut
coevaluations of the left shore** at the pairs, in the order of the list (Section 15). -/
theorem copyTransportE_pinCaps_chain (cs : List PPY) :
    (copyTransportE Y ((FExtY).pinCaps (copyCuts Y cs))).submatrix (Prod.map id (copyPinListEquiv Y cs).symm)
        (fun t => (t, ())) =
      midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i) := by
  induction cs with
  | nil =>
    have h1 := copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y [])
    have hW : ∀ a b : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (ChainData.pinWordList (copyCuts Y [])))), a = b :=
      fun _ _ => (Equiv.cast (copy_nilWordTy Y)).injective (Subsingleton.elim _ _)
    ext ⟨t, u⟩ t₀
    refine (congrFun (congrFun h1 (t, (copyPinListEquiv Y []).symm u)) (t₀, ())).trans ?_
    exact one_prod_apply_of t t₀ _ _ hW
  | cons c cs ih =>
    have hstep := copyTransportE_appendIso_tensorHom' Y
      (show (FExtY).wordObj [] ⟶ _ from (FExtY).pinCap ((FExtY).zL c.1 ≫ (FExtY).zR c.2))
      (show (FExtY).wordObj [] ⟶ _ from (FExtY).pinCaps (copyCuts Y cs))
    ext ⟨t, y, w⟩ t₀
    refine (entry_of_rtensor_ltensorUnit _ _ _ _ _ _ (copy_compPass_unit Y) hstep t ((copyPairEquiv Y).symm y)
      ((copyPinListEquiv Y cs).symm w) t₀ ()).trans (Eq.trans ?_
      (midPinChain_succ_apply (Y.M.wireCut Y.O 1) cs.length (fun i => (c :: cs).get i) t y w t₀).symm)
    exact Finset.sum_congr rfl fun t₁ _ => congrArg₂ (· * ·) (copyTransportE_pinCap_wireCut Y c t y t₁).symm
      (congrFun (congrFun ih (t₁, w)) t₀)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
