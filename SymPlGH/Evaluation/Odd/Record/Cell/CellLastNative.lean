module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCentreRead
public import SymPlGH.Evaluation.Odd.Fine.CutCornerBraided
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The twisted vacuum at the cell with the native twist and its centre, read at the cell (Lemmas 15.16 and 15.17,
# Lemma 15.17)

Lemma 15.16 (the symmetric family of the total-zero lifts), Lemma 15.17 (the vacuum `C_0 = A_0 ⊗_τ D_0` of the two
vacua), Lemma 15.16 (the passage of the host through itself), Lemma 15.17 (the projection onto the crossed-central
part), Lemma 15.17 (the reading at the position pair of the cell).

For two total-zero lifts with vacua on their letters (`LiftVacuum`), over the realized alphabet of the lifts:

* `liftVacPassages_symm`: the symmetry of the crossings of the lifts (Section 15) is the symmetry of their strand
  passages;
* `liftVacuaNative`: **the two vacua as braided strands with the native twist**, the passage of the strand of the
  first lift through the letter of the second (`Chains.BraidedStrands.ofNative`);
* `liftVacPassages_actual`, `LiftVacuum.mul₀_actual`, `LiftVacuum.unit₀_actual`, `liftVacuaNative_mul_eq`,
  `liftVacuaNative_mul₀_actual`: the passages of the strands through words, the unscaled products and units of the
  vacua and the unscaled product of the host are actual, the product of the host being the product of the inverse
  square roots of the scales times the unscaled one;
* `liftVacua_centre_actual`: **the separability projection of the twisted host formed with its self-passage is
  actual** up to the product of the inverse scales of the two vacua: every map of the host is a composite of the
  passages of the strands, the inclusions of the letters and the products and units of the probes.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the realized alphabet of the two vacuum
lifts of the cell under the anchor rule `vacLaw` of Lemma 15.16 (`cellVacLift_anchorLaw`) and the symmetry `symm` of
Lemma 15.16 for the two vacuum lifts at the cell (`cellLastLiftSymm`):

* `cellLastBraidedN`, `cellLastHostN`: the two vacua at the cell as braided strands with the native twist, and the
  twisted vacuum of the whole lift at the cell with its self-passage (a `VacuumPassage`);
* `cellLastCentreN`: **the projection onto the centre of the twisted vacuum**, the loop projection of the regular
  bimodule (`cellLastCentreN_eq`, `cellLastCentreN_idem`, `cellLastCentreN_fixed_iff`); it is actual
  (`cellLastCentreN_actual`, the scales of the two vacua multiplying to the positive integer `s_R s_L`);
* `cellLastCentreReadN`: its reading at the cell, idempotent for a unitary corner (`cellLastCentreReadN_idem`) and a
  member between the openings of the palette words (`cellLastCentreReadN_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The vacua of two lifts with the native twist -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section VacuumParts

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  {X : ∀ x, TotalZeroLift (S (side x))}

/-- The unscaled product `(ι ⊗ ι) m ι^*` of the vacuum algebra of a lift is actual. -/
theorem LiftVacuum.mul₀_actual {x : Ξ} (W : LiftVacuum X x) :
    ((W.ιW ⊗ₘ W.ιW) ≫ (wordChain X (side x)).mul ≫ (AWords.dagger d (lobj X)).adjoint W.ιW) ∈
      (aWordsAct act (lobj X)).actual :=
  act.comp_mem (actual_tensorHom act W.actual W.actual)
    (act.comp_mem (side_mul_actual (S := S) (side x)) (act.adjoint_mem W.actual))

/-- The unscaled unit `η ι^*` of the vacuum algebra of a lift is actual. -/
theorem LiftVacuum.unit₀_actual {x : Ξ} (W : LiftVacuum X x) :
    ((wordChain X (side x)).unit ≫ (AWords.dagger d (lobj X)).adjoint W.ιW) ∈ (aWordsAct act (lobj X)).actual :=
  act.comp_mem (side_unit_actual (S := S) (side x)) (act.adjoint_mem W.actual)

end VacuumParts

section NativeCentre

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)

/-- **The symmetry of the lifts is the symmetry of their strand passages** (for Lemma 15.17). -/
theorem liftVacPassages_symm (symm : LiftSymm real X) : (liftVacPassages real ru X hru fix hut law V).Symm :=
  fun p p' => InducedCategory.hom_ext (symm p p')

/-- **The two vacua of the lifts as braided strands with the native twist** (Lemmas 15.16 and 15.17): the vacuum
algebras with the passages of the lifts, twisted by the passage of the strand of the first lift through the letter of
the second. -/
def liftVacuaNative (symm : LiftSymm real X) :
    Chains.BraidedStrands (fun x => (V x).alg) (liftVacPassages real ru X hru fix hut law V).nativeTwist :=
  Chains.BraidedStrands.ofNative (liftVacPassages real ru X hru fix hut law V)
    (fun p p' => (V p').natMul real ru hru fix hut law p) (fun p p' => (V p').natUnit real ru hru fix hut law p)
    (fun p p' T => liftStrand_braid real ru X hru fix hut law p p' T)
    (fun p p' => (V p).flipUnit real ru hru fix hut law (.inr (.inr p')))
    (fun p p' => (V p).flipMul real ru hru fix hut law (.inr (.inr p')))
    (liftVacPassages_symm real ru X hru fix hut law V symm)

/-- **The passages of the strands of the lifts through words are actual** (the realized letter passages, cabled). -/
theorem liftVacPassages_actual (p : Bool) (T : AWords (lobj X)) :
    (liftVacPassages real ru X hru fix hut law V).pass p T ∈ (aWordsAct act (lobj X)).actual :=
  ALetters.word_actual ((liftFamily real ru X hru fix hut law).letters p)
    (fun l => (liftFamily real ru X hru fix hut law).letters_actual p l) T

/-- **The product of the host of the vacua with the native twist** is the product of the inverse square roots of the
scales of the two vacua times the unscaled twisted product. -/
theorem liftVacuaNative_mul_eq (symm : LiftSymm real X) :
    (liftVacuaNative real ru X hru fix hut law V symm).host.mul =
      (RangeClosure.k (V true).s * RangeClosure.k (V false).s) •
        (SymPlGH.Evaluation.Odd.Fine.twist (V true).alg.obj (V false).alg.obj
            (liftVacPassages real ru X hru fix hut law V).nativeTwist ≫
          ((((V true).ιW ⊗ₘ (V true).ιW) ≫ (wordChain X (side true)).mul ≫
              (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
            (((V false).ιW ⊗ₘ (V false).ιW) ≫ (wordChain X (side false)).mul ≫
              (AWords.dagger d (lobj X)).adjoint (V false).ιW))) := by
  change SymPlGH.Evaluation.Odd.Fine.twist (V true).alg.obj (V false).alg.obj
      (liftVacPassages real ru X hru fix hut law V).nativeTwist ≫ ((V true).alg.mul ⊗ₘ (V false).alg.mul) = _
  rw [tensorHom_eq_smul (LiftVacuum.alg_mul (V true)) (LiftVacuum.alg_mul (V false)), Linear.comp_smul]
  rfl

/-- **The unscaled twisted product of the host with the native twist is actual.** -/
theorem liftVacuaNative_mul₀_actual :
    (SymPlGH.Evaluation.Odd.Fine.twist (V true).alg.obj (V false).alg.obj
        (liftVacPassages real ru X hru fix hut law V).nativeTwist ≫
      ((((V true).ιW ⊗ₘ (V true).ιW) ≫ (wordChain X (side true)).mul ≫
          (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
        (((V false).ιW ⊗ₘ (V false).ιW) ≫ (wordChain X (side false)).mul ≫
          (AWords.dagger d (lobj X)).adjoint (V false).ιW))) ∈ (aWordsAct act (lobj X)).actual := by
  have hτ := liftVacPassages_actual real ru X hru fix hut law V false (V true).alg.obj
  refine (aWordsAct act (lobj X)).comp_mem ?_
    (actual_tensorHom (aWordsAct act (lobj X)) (V true).mul₀_actual (V false).mul₀_actual)
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  exact (aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).associator_mem _ _ _)
    ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerLeft_mem _
      ((aWordsAct act (lobj X)).comp_mem (ChainData.associator_inv_actual (act := aWordsAct act (lobj X)) _ _ _)
        ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerRight_mem _ hτ)
          ((aWordsAct act (lobj X)).associator_mem _ _ _))))
      (ChainData.associator_inv_actual (act := aWordsAct act (lobj X)) _ _ _))

/-- A map actual on the corner of the identity of the unit is actual. -/
private theorem actual_of_cornerOne {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'} {act' : ActualClass d'} {Y Z : C'}
    {f : Y ⟶ Z} (h : CornerActual act' (𝟙 (𝟙_ C')) f) : f ∈ act'.actual := by
  have e : lact (𝟙 (𝟙_ C')) Y = 𝟙 Y := ChainCore.lact_id Y
  unfold CornerActual at h
  rwa [e, Category.id_comp] at h

/-- **The projection onto the centre of two vacua of lifts with the native twist is actual** (Lemma 15.17), up to the
product of the inverse scales of the two vacua (the products of the vacua are `c^(-1/2) m`, their units `c^(1/2) η`):
the native twist and the self-passage of the host are passages of the strands through words, actual by the realized
letter passages. -/
theorem liftVacua_centre_actual (symm : LiftSymm real X)
    (hs : ∀ {Y Z : C} {g : Y ⟶ Z}, g ∈ act.actual → (((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹) • g ∈ act.actual) :
    SymPlGH.Evaluation.Symmetric.sepMorW (AWords.dagger d (lobj X))
        (liftVacuaNative real ru X hru fix hut law V symm).host.mul
        (liftVacuaNative real ru X hru fix hut law V symm).host.unit
        (liftVacuaNative real ru X hru fix hut law V symm).hostCable.map ∈
      (aWordsAct act (lobj X)).actual := by
  set eA : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)) := 𝟙 _ with heA_def
  have heA : eA ∈ (aWordsAct act (lobj X)).actual := (aWordsAct act (lobj X)).id_mem _
  have hidemA : eA ≫ eA = eA := Category.id_comp _
  have hsaA : (AWords.dagger d (lobj X)).adjoint eA = eA := (AWords.dagger d (lobj X)).adjoint_id _
  have hcommH : lact eA ((V true).alg.obj ⊗ (V false).alg.obj) = ract eA ((V true).alg.obj ⊗ (V false).alg.obj) := by
    rw [ChainCore.lact_id, Detectors.ract_one]
  have hcomm : ∀ x, lact eA (V x).alg.obj = ract eA (V x).alg.obj := fun x => by
    rw [ChainCore.lact_id, Detectors.ract_one]
  have hη₀ : ∀ x, CornerActual (aWordsAct act (lobj X)) eA
      ((wordChain X (side x)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V x).ιW) :=
    fun x => CornerActual.of_actual heA (V x).unit₀_actual
  have hpass := liftVacPassages_actual real ru X hru fix hut law V
  have hmul := liftVacuaNative_mul_eq real ru X hru fix hut law V symm
  have hunit : (liftVacuaNative real ru X hru fix hut law V symm).host.unit =
      (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) •
        ((λ_ (𝟙_ (AWords (lobj X)))).inv ≫
          (((wordChain X (side true)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
            ((wordChain X (side false)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V false).ιW))) := by
    change (λ_ (𝟙_ (AWords (lobj X)))).inv ≫ ((V true).alg.unit ⊗ₘ (V false).alg.unit) = _
    rw [tensorHom_eq_smul (LiftVacuum.alg_unit (V true)) (LiftVacuum.alg_unit (V false)), Linear.comp_smul]
    rfl
  have hcable : (liftVacuaNative real ru X hru fix hut law V symm).hostCable.map ∈
      (aWordsAct act (lobj X)).actual := by
    change (α_ (V true).alg.obj (V false).alg.obj _).hom ≫ ((V true).alg.obj ◁ _) ≫
      (α_ (V true).alg.obj _ (V false).alg.obj).inv ≫ (_ ▷ (V false).alg.obj) ≫ (α_ _ (V true).alg.obj _).hom ∈ _
    exact (aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).associator_mem _ _ _)
      ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerLeft_mem _ (hpass false _))
        ((aWordsAct act (lobj X)).comp_mem (ChainData.associator_inv_actual (act := aWordsAct act (lobj X)) _ _ _)
          ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerRight_mem _ (hpass true _))
            ((aWordsAct act (lobj X)).associator_mem _ _ _))))
  -- the unscaled product and unit are actual
  have hmulC := CornerActual.of_actual heA (liftVacuaNative_mul₀_actual real ru X hru fix hut law V)
  have hunitC : CornerActual (aWordsAct act (lobj X)) eA
      ((λ_ (𝟙_ (AWords (lobj X)))).inv ≫
        (((wordChain X (side true)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V true).ιW) ⊗ₘ
          ((wordChain X (side false)).unit ≫ (AWords.dagger d (lobj X)).adjoint (V false).ιW))) := by
    refine (CornerActual.of_actual heA (ChainData.leftUnitor_inv_actual (act := aWordsAct act (lobj X)) _)).comp
      hidemA ?_
    rw [MonoidalCategory.tensorHom_def]
    exact ((hη₀ true).whiskerRight _).comp hidemA ((hη₀ false).whiskerLeft (hcomm true))
  rw [sepMorW_eq_smul _ hmul hunit]
  have hscale : RangeClosure.k' (V true).s * RangeClosure.k' (V false).s *
      (starRingEnd ℂ) (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
      (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
      (RangeClosure.k (V true).s * RangeClosure.k (V false).s) = ((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹ := by
    rw [← (V true).closure.scale_cube, ← (V false).closure.scale_cube, map_mul]
    ring
  rw [hscale]
  exact actual_of_cornerOne (CornerActual.smul (fun hg => hs hg)
    (CornerActual.sepMorW heA hidemA hsaA hcommH hmulC hunitC (CornerActual.of_actual heA hcable)))

end NativeCentre

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The twisted vacuum at the cell with the native twist -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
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

open scoped Notation.ExtC RNatCell.Notation.EDagC RNatCell.Notation.EActC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj

include symm in
/-- **The symmetry of the strand passages of the two vacuum lifts at the cell** (for Lemma 15.17). -/
theorem cellLastStrandsSymm :
    (Detectors.Alpha.liftVacPassages (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac)).Symm :=
  Detectors.Alpha.liftVacPassages_symm (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm

/-- **The two vacua at the cell of the last pair of slots as braided strands with the native twist**
(Lemmas 15.16 and 15.17): the vacuum algebras `A_0` (the mirror probe at `l₀`, `true`) and `D_0`
(the left probe at `r₀`,
`false`) on the letters of their lifts, with the passages of the lifts, twisted by the passage of the strand of `D_0`
through the letter of `A_0`. -/
noncomputable def cellLastBraidedN :=
  Detectors.Alpha.liftVacuaNative (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm

open scoped RNatCell.Notation.BraidedN

/-- **The twisted vacuum of the whole lift at the cell with the native twist and its self-passage**
(Lemmas 15.16 and 15.17, Lemma 15.17): the special dagger Frobenius algebra `A_0 ⊗_τ D_0` with the
cable of the strands through
itself. -/
noncomputable def cellLastHostN :=
  (BraidedN).vacuumPassage
    (cellLastStrandsSymm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm)

open scoped RNatCell.Notation.HostN

/-- **The projection onto the centre of the twisted vacuum at the cell** (Lemma 15.17): the loop projection of the
regular bimodule, `a ↦ w₁ · m(s(w₂ ⊗ a))` for the separability tensor `w = m^* η` and the self-passage `s`. -/
noncomputable def cellLastCentreN : (HostN).obj ⟶ (HostN).obj :=
  (HostN).regular.loopProj

open scoped Notation.CentreN

/-- **The projection onto the centre is the separability projection formed with the self-passage** (`sepMorW`). -/
theorem cellLastCentreN_eq :
    (CentreN) = sepMorW (Detectors.Alpha.AWords.dagger (EDagC) (LObj)) (HostN).mul (HostN).unit (HostN).self.map :=
  (HostN).regular_loopProj

/-- **The projection onto the centre of the twisted vacuum is idempotent** (Lemma 15.17). -/
theorem cellLastCentreN_idem : (CentreN) ≫ (CentreN) = (CentreN) :=
  (HostN).regular.loopProj_idem

/-- **A map into the twisted vacuum is fixed by the projection onto the centre exactly when it is crossed-central**
(Lemma 15.17): the left product equals the right product after the self-passage. -/
theorem cellLastCentreN_fixed_iff {Y : Detectors.Alpha.AWords (LObj)} (f : Y ⟶ (HostN).obj) :
    f ≫ (CentreN) = f ↔ ((HostN).obj ◁ f) ≫ (HostN).mul = ((HostN).obj ◁ f) ≫ (HostN).self.map ≫ (HostN).mul :=
  (HostN).regular.comp_loopProj_eq_iff f

/-- **The projection onto the centre of the twisted vacuum at the cell is actual** (Lemma 15.17): it is built from the
passages of the strands and the products and units of the probes, and the scales of the two vacua multiply to the
positive integer `s_R s_L`. -/
theorem cellLastCentreN_actual : (CentreN).hom ∈ (EActC).actual := by
  have hs : ∀ {Y Z : ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)}
      {g : Y ⟶ Z}, g ∈ (EActC).actual →
      ((((Vac) true).s : ℂ)⁻¹ * (((Vac) false).s : ℂ)⁻¹) • g ∈ (EActC).actual := by
    intro Y Z g hg
    have e : ((((Vac) true).s : ℂ)⁻¹ * (((Vac) false).s : ℂ)⁻¹) =
        ((cellVacScale M d true * cellVacScale M d false : ℕ) : ℂ) := by
      change ((((((cellVacScale M d true : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))⁻¹ *
        ((((((cellVacScale M d false : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))⁻¹ = _
      rw [Complex.ofReal_inv, Complex.ofReal_inv, inv_inv, inv_inv, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Nat.cast_mul]
    rw [e]
    exact cellExtAct_natCast M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      _ (Nat.mul_ne_zero (cellVacScale_pos M d true).ne' (cellVacScale_pos M d false).ne') hg
  have h := Detectors.Alpha.liftVacua_centre_actual (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm hs
  simp only [cellLastCentreN_eq]
  exact h

/-- **The reading at the cell of the projection onto the centre of the twisted vacuum** (Lemma 15.17): the
projection onto the bundle of the centre at the position pair of the cell. -/
noncomputable def cellLastCentreReadN :=
  cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (CentreN)

set_option hygiene false in
local notation "CReadN" => cellLastCentreReadN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw vacLaw symm

open scoped RNatCell.Notation.BD

set_option hygiene false in
local notation "HB" => cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw (HostN).obj

end SymPlGH.Evaluation.Odd.Record
