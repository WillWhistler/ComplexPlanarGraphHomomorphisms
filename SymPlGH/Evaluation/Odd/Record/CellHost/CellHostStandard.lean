module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Evaluation.Odd.Fine.FlatLeftTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The flat host at the cell is standard (Lemma 15.17)

Lemma 15.17,
Section 15 (the standardness lemma).

* `LiftVacuum.unit_gram_of_gram`: the unit of a vacuum algebra has the Gram `s λ`, `s` the closure scale and `λ` the
  Gram of the unit of the probe;
* `liftHost_unit_eq_tensor`: the unit of the twisted host is the tensor product of the units of the two vacua;
* `cellVacUnit_gram`: at the cell, the units of the two vacuum algebras have the Grams `|T| / s_t` and `|S| / s_f`;
* `cellHost_flatStandard`: **the flat unit of the twisted host at the cell is standard**: the host is the balanced
  product of the two vacuum letters; the second is free on the left of rank its Gram, its algebra being special
  dagger Frobenius with a standard flat unit (`Fine.leftTrace_of_flatStandard`), so the dimensions multiply
  (`Fine.flatStandard_tensorUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

section ReadVacua

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} {Pk : Type}
  {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk} {X : ∀ x, TotalZeroLift (S (side x))}

/-- **The Gram of the unit of a vacuum algebra** (Lemma 15.17): `s λ`, for a unit of the probe of Gram
`λ` and the closure scale `s`. -/
theorem LiftVacuum.unit_gram_of_gram {x : Ξ} (V : LiftVacuum X x) {lam : ℂ}
    (hgram : (S (side x)).probe.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint
      (S (side x)).probe.unit = lam • 𝟙 _) :
    (BimCat.mat V.alg.unit.hom.hom)ᴴ * BimCat.mat V.alg.unit.hom.hom = ((V.s : ℂ) * lam) • 1 := by
  have hproj : BimCat.mat V.ι.hom * (BimCat.mat V.ι.hom)ᴴ = BimCat.mat V.E.hom :=
    congrArg (fun f => BimCat.mat f.hom) V.proj
  have hfix : BimCat.mat V.E.hom * BimCat.mat (S (side x)).probe.unit.hom =
      BimCat.mat (S (side x)).probe.unit.hom := by
    have h : (S (side x)).probe.unit ≫ V.E = (S (side x)).probe.unit := by
      rw [← V.proj, ← Category.assoc, V.unit]
      exact V.state
    exact congrArg (fun f => BimCat.mat f.hom) h
  have hg : (BimCat.mat (S (side x)).probe.unit.hom)ᴴ * BimCat.mat (S (side x)).probe.unit.hom = lam • 1 :=
    congrArg (fun f => BimCat.mat f.hom) hgram
  have hk : star (RangeClosure.k' V.s) * RangeClosure.k' V.s = (V.s : ℂ) := by
    rw [RangeClosure.k', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt V.closure.pos.le]
  have key : (RangeClosure.k' V.s • ((BimCat.mat V.ι.hom)ᴴ * BimCat.mat (S (side x)).probe.unit.hom))ᴴ *
      (RangeClosure.k' V.s • ((BimCat.mat V.ι.hom)ᴴ * BimCat.mat (S (side x)).probe.unit.hom)) =
      ((V.s : ℂ) * lam) • 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.mat V.ι.hom), hproj, hfix, hg,
      smul_smul]
  exact key

end ReadVacua

section HostUnit

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The unit of the twisted host is the tensor product of the units of the two vacua.** -/
theorem liftHost_unit_eq_tensor :
    (liftHost real ru X hru fix hut law V symm).unit =
      (λ_ (𝟙_ (AWords (lobj X)))).inv ≫ ((V true).alg.unit ⊗ₘ (V false).alg.unit) := by
  rw [liftHost_unit_eq, liftHostUnit₀, ← Linear.comp_smul]
  congr 1
  exact (Record.smul_tensorHom_smul (C := AWords (lobj X)) (RangeClosure.k' (V true).s)
    (RangeClosure.k' (V false).s) _ _).symm

end HostUnit

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ Notation.Hut_cellJ Notation.Vac
  RNatCell.Notation.LObj RNatCell.Notation.AW Notation.HostL Notation.Pos

/-- **The Grams of the units of the two vacuum algebras at the cell** (Lemma 15.17): `|S| / s`. -/
theorem cellVacUnit_gram (p : Bool) :
    (BimCat.mat ((Vac) p).alg.unit.hom.hom)ᴴ * BimCat.mat ((Vac) p).alg.unit.hom.hom =
      ((((Vac) p).s : ℂ) * cellVacSupport M p) • 1 :=
  Detectors.Alpha.LiftVacuum.unit_gram_of_gram ((Vac) p)
    (cellProbeUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw p)

/-- **The flat unit of the twisted host at the cell is standard** (Lemma 15.17: the squared norm of its unit is its
dimension, as these identities multiply): the host is the balanced product of the two vacuum letters, whose units
are standard with the Grams `|T| / s_t` and `|S| / s_f`; the second vacuum algebra is special dagger Frobenius with a
standard flat unit, so its letter is free on the left of rank `|S| / s_f` (`Fine.leftTrace_of_flatStandard`). -/
theorem cellHost_flatStandard : Fine.FlatStandard (HostL).unit.hom.hom := by
  have e := congrArg (fun f => f.hom.hom) (Detectors.Alpha.liftHost_unit_eq_tensor (D := ExtC) (S := (ExtC).side)
    (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
    (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm)
  simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.tensorHom_hom,
    Detectors.Alpha.AWords.leftUnitor_inv_hom, ReadWords.tensorHom_hom, ReadWords.leftUnitor_inv_hom] at e
  rw [e]
  exact Fine.flatStandard_tensorUnit ((Vac) true).alg.unit.hom.hom ((Vac) false).alg.unit.hom.hom
    (cellVacUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellVacUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
    (cellLast_vacuum_flatStandard M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw true)
    (Fine.leftTrace_of_flatStandard ((Vac) false).alg.mul.hom.hom ((Vac) false).alg.unit.hom.hom
      (congrArg (fun h => h.hom.hom) ((Vac) false).alg.mul_assoc)
      (congrArg (fun h => h.hom.hom) ((Vac) false).alg.unit_mul)
      (congrArg (fun h => h.hom.hom) ((Vac) false).alg.mul_unit)
      (congrArg (fun h => h.hom.hom) ((Vac) false).alg.special)
      (congrArg (fun h => h.hom.hom) ((Vac) false).alg.frobenius)
      (cellLast_vacuum_flatStandard M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw false)
      (cellVacUnit_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        false))

end SymPlGH.Evaluation.Odd.Record
