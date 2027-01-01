module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacStandard
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The equal closures of the vacuum cups on the components at the cell (Section 15)

Lemma 15.16 (the fine cups are native trace cups. The two positive closures agree by
the block trace calculation), Lemma 15.17 (the squared norm of the unit of a vacuum is its dimension, and the
counit is tracial).

For two total-zero lifts with vacua on their letters over words read into the bimodules over a reference
(`ReadWords`):

* `lift_cutCupClosures`: **on every minimal natural projection `o`, the two closures of every arrow of a vacuum natural
  for both strands, cut by `o`, agree, when the flat units of the two vacua are standard**: the closures are natural
  closed arrows, so their cuts are multiples of `o` (minimality), and the multiples agree by the flat reading of the
  vacuum algebra (`Fine.cornerClosures_eq_of_flatStandard`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`:

* `cellLast_cutCupClosures`: the same for the two vacua at the cell (`CellLastCupClosures`), whose flat units are
  standard (`cellLast_vacuum_flatStandard`), the input of `cellLast_exists_rangeCentre`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

section ReadClosures

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} {Pk : Type}
  {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ (ReadWords.Words read))
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)

/-- **The equal closures of the vacuum cups on a minimal natural projection** (for Lemma 15.17): over words
read into the bimodules over a reference, if the flat units of the two vacuum algebras are standard, then on every
minimal natural projection `o` of the unit the two closures of every arrow of a vacuum natural for both strands, cut
by `o`, agree. -/
theorem lift_cutCupClosures {o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}
    (hproj : UnitProj (AWords.dagger (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) (lobj X)) o)
    (hnat : ∀ p, (liftStrand real ru X hru fix hut law p).Natural o)
    (hmin : ∀ z, (∀ p, (liftStrand real ru X hru fix hut law p).Natural z) → ∃ c : ℂ, o ≫ z ≫ o = c • o)
    (hstd : ∀ p, Fine.FlatStandard ((V p).alg.unit.hom.hom)) :
    LiftCupClosures real ru X hru fix hut law V o := by
  intro p f hf
  -- the cup of the vacuum is natural for both strands
  have hw : ∀ p', (liftStrand real ru X hru fix hut law p').Natural ((V p).alg.unit ≫
      (AWords.dagger (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) (lobj X)).adjoint (V p).alg.mul) :=
    fun p' => DetectorPassage.natural_comp ((V p).natUnit real ru hru fix hut law p')
      (DetectorPassage.natural_adjoint ((V p).natMul real ru hru fix hut law p'))
  obtain ⟨c, hc⟩ := hmin _ fun p' => DetectorPassage.natural_comp (hw p')
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (hf p'))
      (DetectorPassage.natural_adjoint (hw p')))
  obtain ⟨c', hc'⟩ := hmin _ fun p' => DetectorPassage.natural_comp (hw p')
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (hf p') _)
      (DetectorPassage.natural_adjoint (hw p')))
  -- the cuts of closed arrows by `o` are their cuts on both sides
  have hcut : ∀ z : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)), o ≫ z = o ≫ z ≫ o := fun z => by
    rw [unitEnd_comm z o, ← Category.assoc, hproj.idem]
  have hc_l := (hcut _).trans hc
  have hcR := (hcut _).trans hc'
  by_cases ho : o = 0
  · subst ho
    rw [Limits.zero_comp, Limits.zero_comp]
  have hA : lact o (V p).alg.obj = ract o (V p).alg.obj :=
    lact_eq_ract o (fun Y => (liftStrand real ru X hru fix hut law p).pass Y) (hnat p)
      ((liftStrand real ru X hru fix hut law p).unit)
  have hcc : c = c' :=
    Fine.cornerClosures_eq_of_flatStandard ((V p).alg.mul.hom.hom) ((V p).alg.unit.hom.hom)
      (congrArg (fun h => h.hom.hom) (V p).alg.mul_assoc) (congrArg (fun h => h.hom.hom) (V p).alg.unit_mul)
      (congrArg (fun h => h.hom.hom) (V p).alg.mul_unit) (congrArg (fun h => h.hom.hom) (V p).alg.special)
      (congrArg (fun h => h.hom.hom) (V p).alg.frobenius) (hstd p)
      (congrArg (fun h => h.hom.hom) hproj.idem) (congrArg (fun h => h.hom.hom) hproj.sa)
      (fun h0 => ho (InducedCategory.hom_ext (InducedCategory.hom_ext h0)))
      (congrArg (fun h => h.hom.hom) hA) f.hom.hom
      (congrArg (fun h => h.hom.hom) hc_l) (congrArg (fun h => h.hom.hom) hcR)
  exact hc_l.trans ((congrArg (fun s : ℂ => s • o) hcc).trans hcR.symm)

end ReadClosures

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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

open scoped Notation.ExtC RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ Notation.Hut_cellJ Notation.Vac
  RNatCell.Notation.LObj RNatCell.Notation.AW Notation.Strand_2

/-- **The equal closures of the cups of the two vacua at the cell on every minimal natural
projection** (for Lemma 15.17): the flat units of the two vacua are standard (`cellLast_vacuum_flatStandard`), so
`lift_cutCupClosures` applies. -/
theorem cellLast_cutCupClosures
    {o : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))} (hproj : UnitProj (AW) o)
    (hnat : ∀ p, (Strand p).Natural o) (hmin : ∀ z, (∀ p, (Strand p).Natural z) → ∃ c : ℂ, o ≫ z ≫ o = c • o) :
    CellLastCupClosures M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw o :=
  Detectors.Alpha.lift_cutCupClosures (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) hproj hnat
    hmin (cellLast_vacuum_flatStandard M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw)

end SymPlGH.Evaluation.Odd.Record
