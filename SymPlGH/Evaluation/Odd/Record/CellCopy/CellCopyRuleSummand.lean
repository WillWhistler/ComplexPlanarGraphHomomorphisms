module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of the vacuum lift of the cell for a summand presented by another merged member (Section 15)

Lemma 15.16 (the summand is the compression to the regular range of an actual merged member),
Lemmas 15.17 and 15.16.

* `copyPairsSummand_rule_of_summand`: **the rule for a summand `J_c` of `X` whose scaled compression equals that of a
  map `X₀` with a scaled merged member**: the compression of the member is in the opened bank, so
  `copyOld_rule_of_compress_range` applies at `J_c`;
* `copyPairsSummand_rule_proj_summand`: the rule for the summand of `X′` carried into the word through a partial
  isometry `V`, when the summand of `isoWordConj V X′` is that of `X₀`, the summand of `X′` is idempotent and
  supported on `Vᴴ V`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc Notation.K_Pab Notation.Wab


/-- **The rule for a summand of the pairs at a word of all the shores, for the old cable of a strand** whose passages
are natural for every map satisfying a rule `Pn` that holds at the idempotent multiples of the actual maps. -/
theorem strandPairsSummand_rule_of_summand (Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop)
    (hP : ∀ {T : List Bool} {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, A ∈ (FActY).actual → ∀ t : ℂ,
      (t • A) ≫ (t • A) = t • A → Pn (t • A))
    (Zw : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Zw ⊗ U ⟶ U ⊗ Zw)
    (hnat : ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) →
      (Zw ◁ f) ≫ p U = p U ≫ (f ▷ Zw))
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    (X X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X cp * pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ X cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[Zw]) :
    (strandCopyOld Y Zw p U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X cp) =
      (pairsSummand S.outer Y.O J eJ X cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (strandCopyOld Y Zw p U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) := by
  have hmem := pairsSummand_smul_mem_compress S.outer Y.O J eJ (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
    (passcY) (BBY) a b X₀ cp hL hB (framePassage_rawAdjoinedMerge S.outer Y.O J eJ (Pab) cp) hR s hM
  rw [← hEq] at hmem
  have hx := mem_compress_reindex (u := (FBaseY) U) (w := .tensor a b) (BBY) e hc hbank hmem
  have hsx : s⁻¹ • Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      (s • pairsSummand S.outer Y.O J eJ X cp) = Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e)
        ((Equiv.refl (Fin Y.O.k)).prodCongr e) (pairsSummand S.outer Y.O J eJ X cp) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hs]
  have hidem : (s⁻¹ • Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      (s • pairsSummand S.outer Y.O J eJ X cp)) * (s⁻¹ • Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      ((Equiv.refl (Fin Y.O.k)).prodCongr e) (s • pairsSummand S.outer Y.O J eJ X cp)) =
      s⁻¹ • Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
        (s • pairsSummand S.outer Y.O J eJ X cp) := by
    rw [hsx, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hJ]
  have h := strandCopyOld_rule_of_compress_range Y Pn hP Zw p hnat hx s⁻¹ hidem (copy_wordObj_coiso Y _)
    (G := Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
      (pairsSummand S.outer Y.O J eJ X cp))
    (by rw [show BimCat.mat _ = _ from Fine.wmat_cmpHom_whole _ hx.1]; exact hsx) hEG
  exact cable_natural_reindex_both e F (strandCopyOld Y Zw p U) (pairsSummand S.outer Y.O J eJ X cp) h

/-- **The rule for a summand presented by another merged member** (Section 15): if the summand `J_c` of `X`
is the summand of a map `X₀` commuting with the left multiplications, the regular projection and the right actions,
with a scaled raw merged member, and `J_c` is idempotent and lies in the range of the realization of `U`, the old
cable is natural for `J_c`. -/
theorem copyPairsSummand_rule_of_summand (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x₀ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    (X X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X cp * pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ X cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[FXl[x₀]]) :
    (copyOld Y x₀ U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X cp) =
      (pairsSummand S.outer Y.O J eJ X cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (copyOld Y x₀ U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) :=
  strandPairsSummand_rule_of_summand Y (fun A => WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀)).wordPassage A)
    (fun hA t idem => copyVacRule Y lxfer x₀ hA t idem) FXl[x₀] (copyStrandPassF Y x₀)
    (fun f hf => copyStrandPassF_natural Y x₀ f hf)
    e hc hbank X X₀ cp hL hB hR s hs hM hEq hJ hEG F

/-- **The rule for the summand of `X′` carried into the word through a partial isometry, for the old cable of a
strand** whose passages are natural for every map satisfying a rule `Pn` that holds at the idempotent multiples of the
actual maps. -/
theorem strandPairsSummand_rule_proj_summand (Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop)
    (hP : ∀ {T : List Bool} {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, A ∈ (FActY).actual → ∀ t : ℂ,
      (t • A) ≫ (t • A) = t • A → Pn (t • A))
    (Zw : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Zw ⊗ U ⟶ U ⊗ Zw)
    (hnat : ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) →
      (Zw ◁ f) ≫ p U = p U ≫ (f ▷ Zw))
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    {A' : Type} [Fintype A'] [DecidableEq A'] (V : Matrix (Fine.wordTy (YB) a) A' ℂ)
    (X' : Matrix ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ℂ)
    (X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X' cp * pairsSummand S.outer Y.O J eJ X' cp =
      pairsSummand S.outer Y.O J eJ X' cp)
    (hl : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) *
        pairsSummand S.outer Y.O J eJ X' cp = pairsSummand S.outer Y.O J eJ X' cp)
    (hr : pairsSummand S.outer Y.O J eJ X' cp * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) =
        pairsSummand S.outer Y.O J eJ X' cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ (isoWordConj V X') cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[Zw]) :
    ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ
        (1 : Matrix Z Z ℂ)) * (strandCopyOld Y Zw p U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X' cp) =
      (pairsSummand S.outer Y.O J eJ X' cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
          (strandCopyOld Y Zw p U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) := by
  have hWm : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hS := pairsSummand_isoWordConj S.outer Y.O J eJ V X' cp
  have hJ2 : pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp * pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp =
      pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp := by
    rw [hS]
    calc _ = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) *
          (pairsSummand S.outer Y.O J eJ X' cp * (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) * pairsSummand S.outer Y.O J eJ X' cp)) *
          ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWm, hl, hJ]
  have key := strandPairsSummand_rule_of_summand Y Pn hP Zw p hnat e hc hbank (eJ := eJ) (isoWordConj V X') X₀ cp hL hB hR
    s hs hM hEq hJ2 hEG F
  rw [hS] at key
  exact cable_natural_compress_partial _ _ (by rw [hWm]; exact hl) (by rw [hWm]; exact hr) _ key

/-- **The rule for the summand of `X′` carried into the word through a partial isometry, presented by another merged
member** (Section 15): the summand of `isoWordConj V X′` is that of `X₀`, the summand of `X′` is idempotent and
supported on both sides on the initial projection `Vᴴ V`; the old cable compressed by `1 ⊗ (V ⊗ 1)` is natural for
the summand of `X′`. -/
theorem copyPairsSummand_rule_proj_summand (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x₀ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    {A' : Type} [Fintype A'] [DecidableEq A'] (V : Matrix (Fine.wordTy (YB) a) A' ℂ)
    (X' : Matrix ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ℂ)
    (X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X' cp * pairsSummand S.outer Y.O J eJ X' cp =
      pairsSummand S.outer Y.O J eJ X' cp)
    (hl : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) *
        pairsSummand S.outer Y.O J eJ X' cp = pairsSummand S.outer Y.O J eJ X' cp)
    (hr : pairsSummand S.outer Y.O J eJ X' cp * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) =
        pairsSummand S.outer Y.O J eJ X' cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ (isoWordConj V X') cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[FXl[x₀]]) :
    ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ
        (1 : Matrix Z Z ℂ)) * (copyOld Y x₀ U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X' cp) =
      (pairsSummand S.outer Y.O J eJ X' cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
          (copyOld Y x₀ U).submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) :=
  strandPairsSummand_rule_proj_summand Y (fun A => WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀)).wordPassage A)
    (fun hA t idem => copyVacRule Y lxfer x₀ hA t idem) FXl[x₀] (copyStrandPassF Y x₀)
    (fun f hf => copyStrandPassF_natural Y x₀ f hf)
    e hc hbank V X' X₀ cp hL hB hR s hs hM hEq hJ hl hr hEG F

end RNatCell

end SymPlGH.Evaluation.Odd.Record
