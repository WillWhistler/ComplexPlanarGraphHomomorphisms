module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelations
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Fine.DensityPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relations of the relative units of the codes of the cell with the pairs (Lemma 15.17)

Lemma 15.17 (the bundle over the one-slot algebra `A` and its relative unit; the crossings with the old codes are
the old passage and its inverse), Section 13 (the frame of two slots of different sorts is the COPY algebra, the
crossings of the outer codes of different sorts being literal).

For a code of the cell given on a word (`CellWordCode`), on its range (`codeR`), with the relative unit scaled by the
unit scale `b` (`CellWordCode.relB`; the product carries the scale `a` with `a b = 1`):

* `frobeniusLeftAction_compress`: the left action of a compressed product on a compressed column in the range is the
  compression of the left action; `relLeft_generic`, `mixOpened_generic`, `rel_smul_generic`, `ofEquiv_pointProj`:
  the matrix algebra of the relations;
* `pairLeftMul_outer`: the left multiplication of the frame of the pair by a point is the diagonal point projection;
* `CellWordCode.relB_col`: the column of the scaled relative unit at a pair of points is the compression of the
  relative unit of the reads at the tuple of the pair;
* `CellWordCode.relLeft`: **the left multiplication by the image of a point of the pair is, in the opened coordinates,
  the point projection beside the identity of the base word** (`RelLeft` at the code);
* `CellWordCode.oldCable_eq_codePassOpened`, `CellWordCode.relMixOpened`: **an outer code passing the code is, in the
  opened coordinates, the outer code passing the pair of points and then the base word** (`RelMixOpened`);
* `cellCodes_relLeft`, `cellCodes_relMixOpened`, `cellCodes_relMix`: the relations `RelLeft`, `RelMixOpened` and
  `RelMix` at the new codes of the cell (`openedNewCodes` of `cellCodes`), with the scaled relative units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_trans ofEquiv_refl ofEquiv_mul mul_ofEquiv)
open scoped Kronecker

/-! ### Compressed left actions -/

section Compress

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- The unit inserted on the left of a compressed column, carried by the isometry. -/
theorem insertLeftUnit_compress (v : Matrix H K ℂ) (w : Matrix H Unit ℂ) :
    (v ⊗ₖ v) * insertLeftUnit (vᴴ * w) = insertLeftUnit (v * vᴴ * w) * v := by
  rw [Matrix.mul_assoc v]
  ext ⟨h₁, h₂⟩ k
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ite_mul, zero_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The left action of a compressed product on a compressed column in the range is the compression of the left
action.** -/
theorem frobeniusLeftAction_compress (m : Matrix H (H × H) ℂ) (v : Matrix H K ℂ) (w : Matrix H Unit ℂ)
    (hw : v * vᴴ * w = w) :
    frobeniusLeftAction (vᴴ * m * (v ⊗ₖ v)) (vᴴ * w) = vᴴ * frobeniusLeftAction m w * v := by
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc, insertLeftUnit_compress, hw]
  simp only [Matrix.mul_assoc]

end Compress

/-! ### Coordinates and columns -/

section Coords

variable {A T W Z : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype Z] [DecidableEq Z]

/-- **A point projection read through the coordinates of a pair beside a word**: the projection onto the tuple
`e₁ p` beside the identity, read through `e₁ × e₂`, is the projection onto `p` read through `1 × e₂`. -/
theorem ofEquiv_pointProj (e₁ : A ≃ T) (e₂ : W ≃ Z) (p : A) :
    ofEquiv (e₁.prodCongr e₂).symm * (diagonal (Pi.single (e₁ p) (1 : ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (ofEquiv ((Equiv.refl A).prodCongr e₂))ᴴ * (diagonal (Pi.single p (1 : ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ofEquiv ((Equiv.refl A).prodCongr e₂) * ofEquiv (e₁.prodCongr e₂).symm := by
  simp only [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨a, w⟩ ⟨t, z⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
    Pi.single_apply, id]
  by_cases h1 : a = e₁.symm t <;> by_cases h2 : w = e₂.symm z <;> by_cases h3 : t = e₁ p <;>
    simp_all [Equiv.eq_symm_apply]
  intro hap
  subst hap
  exact h3 h1.symm

/-- A matrix fixing `U` fixes every scaled column of `U`. -/
theorem mul_col_of_mul {R C X : Type} [Fintype R] (E : Matrix R R ℂ) (U : Matrix R C ℂ) (hU : E * U = U) (c : ℂ)
    (f : X → C) (t : X) :
    E * (Matrix.of fun h (_ : Unit) => (c • U.submatrix id f) h t) =
      Matrix.of fun h (_ : Unit) => (c • U.submatrix id f) h t := by
  ext h ⟨⟩
  have hh := congrFun (congrFun hU h) (f t)
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, id, smul_eq_mul] at hh ⊢
  rw [← hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The left action of a compressed product at a compressed column, read through an isometry**: the algebra of
the relation `RelLeft` at a code on its range. -/
theorem relLeft_generic {I H k : Type} [Fintype H] [DecidableEq H] [Fintype k] [DecidableEq k] [Fintype I]
    (m : Matrix H (H × H) ℂ) (emb : Matrix I H ℂ) (rI : Matrix H k ℂ) (E D1 : Matrix H H ℂ) (Q : Matrix I I ℂ)
    (w : Matrix H Unit ℂ) (hE : rI * rIᴴ = E) (hEr : E * rI = rI) (hw : E * w = w)
    (hL : frobeniusLeftAction m w = D1 * E) (hED : E * D1 = D1 * E) (hQ : emb * D1 = Q * emb) :
    emb * rI * frobeniusLeftAction (rIᴴ * m * (rI ⊗ₖ rI)) (rIᴴ * w) = Q * (emb * rI) * (1 : Matrix k k ℂ) := by
  rw [frobeniusLeftAction_compress m rI w (by rw [hE, hw]), hL]
  have h1 : emb * rI * (rIᴴ * (D1 * E) * rI) = emb * (rI * rIᴴ) * D1 * (E * rI) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hE, hEr, Matrix.mul_assoc emb E D1, hED, ← Matrix.mul_assoc emb D1 E, hQ, Matrix.mul_assoc (Q * emb) E rI,
    hEr, Matrix.mul_one, Matrix.mul_assoc]


/-- The column of a scaled product is the product with the scaled column. -/
theorem col_smul_mul {H k A : Type} [Fintype H] (b : ℂ) (M : Matrix k H ℂ) (X : Matrix H A ℂ) (p : A) :
    (Matrix.of fun h (_ : Unit) => (b • (M * X)) h p) = M * Matrix.of fun h (_ : Unit) => b * X h p := by
  ext h ⟨⟩
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **An isometry kept by a cable carries the compressed cable to the cable**: the algebra of the relation
`RelMixOpened` at a code on its range. -/
theorem mixOpened_generic {I H X : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype X]
    [DecidableEq X] (E : Matrix I H ℂ) (cab cab' : Matrix (I × X) (X × I) ℂ) (hE : Eᴴ * E = 1)
    (hR : cab * ((1 : Matrix X X ℂ) ⊗ₖ (E * Eᴴ)) = ((E * Eᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * cab) (hc : cab = cab') :
    (E ⊗ₖ (1 : Matrix X X ℂ)) * ((E ⊗ₖ (1 : Matrix X X ℂ))ᴴ * cab * ((1 : Matrix X X ℂ) ⊗ₖ E)) =
      cab' * ((1 : Matrix X X ℂ) ⊗ₖ E) := by
  subst hc
  have h1 : (E ⊗ₖ (1 : Matrix X X ℂ)) * (E ⊗ₖ (1 : Matrix X X ℂ))ᴴ = (E * Eᴴ) ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  have h2 : ((1 : Matrix X X ℂ) ⊗ₖ (E * Eᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ E) = (1 : Matrix X X ℂ) ⊗ₖ E := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hE, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, ← hR, Matrix.mul_assoc, h2]

/-- **A relation of a relative unit with passages holds for its multiples.** -/
theorem rel_smul_generic {Hc Pt Hs : Type} [Fintype Hc] [Fintype Pt] [Fintype Hs] [DecidableEq Hs]
    (X : Matrix (Hs × Hc) (Hc × Hs) ℂ) (Pp : Matrix (Hs × Pt) (Pt × Hs) ℂ) (r : Matrix Hc Pt ℂ) (c : ℂ)
    (h : X * (r ⊗ₖ (1 : Matrix Hs Hs ℂ)) = ((1 : Matrix Hs Hs ℂ) ⊗ₖ r) * Pp) :
    X * ((c • r) ⊗ₖ (1 : Matrix Hs Hs ℂ)) = ((1 : Matrix Hs Hs ℂ) ⊗ₖ (c • r)) * Pp := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, h]
end Coords

/-! ### The frame of the pair -/

/-- **The left multiplication of the frame of the pair by a point is the diagonal point projection**, the crossings of
the two outer codes being literal (Section 13). -/
theorem pairLeftMul_outer {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (S : ChargedSupportInputs D period pair) [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (p : S.outer.X false × S.outer.X true) :
    pairLeftMul S.outer p = diagonal (Pi.single p 1) := by
  have h := frobeniusLeftAction_frameMul_two (F := S.outer) ![false, true]
    (outer_cross_block (S := S) (b0 := false) (b1 := true) (by decide))
    (Matrix.of fun τ (_ : Unit) => if pairTupEquiv' S.outer τ = p then (1 : ℂ) else 0)
  unfold pairLeftMul
  rw [show (fun x => if pairTupEquiv' S.outer x = p then (1 : ℂ) else 0) =
    fun g => (Matrix.of fun τ (_ : Unit) => if pairTupEquiv' S.outer τ = p then (1 : ℂ) else 0) g () from rfl,
    leftMulM_col, h]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Equiv.apply_symm_apply,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
/-! ### The relative unit at a code of the cell -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

open scoped Notation.LObjY Notation.YB Notation.PcY Notation.CBaseY Notation.PTE

namespace CellWordCode

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The relative unit of a code on its range scaled by the unit scale** `b` (Lemma 15.17): the image of the pairs of
points under the unit of the code. -/
def relB : Matrix K.codeR.H (S.outer.X false × S.outer.X true) ℂ := K.b • K.relR

/-- **The coordinates of the opened word of the code as the pairs of points beside the base word.** -/
abbrev keptPairCoords :
    openedIdx S (keptWord Y U) ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) U) :=
  (Equiv.refl _).prodCongr (cellKeptEquiv Y U)

/-- The column of the relative unit of the reads at a tuple of the last two slots. -/
abbrev relCol (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) : Matrix K.code.H Unit ℂ :=
  Matrix.of fun h (_ : Unit) => K.reads.rel K.b h t

/-- The column of the scaled relative unit at a pair of points is the compression of the relative unit of the reads
at the tuple of the pair. -/
theorem relB_col (p : S.outer.X false × S.outer.X true) :
    (Matrix.of fun h (_ : Unit) => K.relB h p) = K.rangeIsoᴴ * K.relCol ((PTE) p) := by
  refine (col_smul_mul K.b K.rangeIsoᴴ _ p).trans (congrArg (K.rangeIsoᴴ * ·) ?_)
  ext h ⟨⟩
  exact congrArg (K.b * ·) (mul_rightUnitorMat_adj_apply _ h ((PTE) p))

/-- The column of the relative unit of the reads lies in the range of the code. -/
theorem code_P_relCol (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) : K.code.P * K.relCol t = K.relCol t :=
  mul_col_of_mul K.reads.E K.reads.U K.reads.unit_proj K.b (fun x => (x, ())) t

/-- **The left multiplication by the image of a point of the pair is, in the opened coordinates of the code, the
point projection beside the identity of the word** (Lemma 15.17, `RelLeft` at a code of the cell on its range). -/
theorem relLeft (p : S.outer.X false × S.outer.X true) :
    K.embR * frobeniusLeftAction K.codeR.m (Matrix.of fun h (_ : Unit) => K.relB h p) =
      (ofEquiv (keptPairCoords (Y := Y) (U := U)))ᴴ * (pairLeftMul S.outer p ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) *
        ofEquiv (keptPairCoords (Y := Y) (U := U)) * K.embR * K.codeR.P := by
  rw [K.relB_col p, pairLeftMul_outer S p]
  have hED : K.code.P * (show Matrix K.code.H K.code.H ℂ from
      diagonal (Pi.single ((PTE) p) (1 : ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U))
        (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      (show Matrix K.code.H K.code.H ℂ from diagonal (Pi.single ((PTE) p) (1 : ℂ)) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) * K.code.P := by
    have h := K.reads.E_left ((PTE) p)
    rw [leftMulR_copyReg] at h
    exact h
  exact relLeft_generic K.code.m K.emb K.rangeIso K.code.P _ _ (K.relCol ((PTE) p)) K.rangeIso_range
    ((congrArg (· * K.rangeIso) K.rangeIso_range).symm.trans (by rw [Matrix.mul_assoc, K.rangeIso_iso,
      Matrix.mul_one])) (K.code_P_relCol _)
    (K.reads.rel_leftMul_diag K.hab ((PTE) p)) hED
    (ofEquiv_pointProj ((PTE)) (cellKeptEquiv Y U) p)


/-- The passage of an outer code through the opened word of the code is its passage through the pair of points and
then through the base word, read through the coordinates of the pairs beside the base word. -/
theorem oldCable_eq_codePassOpened (s : Bool) :
    oldCable S s (keptWord Y U) = (codePassOpened S.outer (PcY) s ((CBaseY) U)).submatrix
      (Prod.map (keptPairCoords (Y := Y) (U := U)) id) (Prod.map id (keptPairCoords (Y := Y) (U := U))) := by
  have h := congrArg (fun Q => CodeFamily.Carrier.pass Q s) (oldCarrier_kept Y U)
  refine h.trans ?_
  rw [show codePassOpened S.outer (PcY) s ((CBaseY) U) = successiveCarrierPassage ((pinCarrier S).pass s)
    ((wordCar (PcY) ((CBaseY) U)).pass s) from congrArg (fun c => successiveCarrierPassage c _)
      (pinCarrier_pass S s).symm]
  rfl

/-- **An outer code passing the code is, in the opened coordinates, the outer code passing the pair of points and
then the base word** (Lemma 15.17, `RelMixOpened` at a code of the cell on its range). -/
theorem relMixOpened (s : Bool) :
    (K.embR ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) * oldMix S K.codeR (keptWord Y U) K.embR s =
      (show Matrix (openedIdx S (keptWord Y U) × S.outer.X s) (S.outer.X s × openedIdx S (keptWord Y U)) ℂ from
        (codePassOpened S.outer (PcY) s ((CBaseY) U)).submatrix (Prod.map (keptPairCoords (Y := Y) (U := U)) id)
          (Prod.map id (keptPairCoords (Y := Y) (U := U)))) * ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ K.embR) :=
  mixOpened_generic K.embR _ _ K.embR_iso ((matrixCarrierNaturality_iff_block _ _ _).mpr (K.oldE_R s))
    (oldCable_eq_codePassOpened s)

end CellWordCode

/-! ### The relations at the new codes of the cell -/

section Family

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))

end Family

end RNatCell

end SymPlGH.Evaluation.Odd.Record
