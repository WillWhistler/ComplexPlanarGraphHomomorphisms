module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePositions
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRangeActual

/-!
# The objects of a shore as range letters, from the actuality of its natural maps (Section 44)

Section 15 and Lemma 15.16 (the same construction on the other
shore).

The two shores of a support pair are the constructions over one side `σ` of the matrices (`ShoreMatrices.Side`): the
left shore `M.leftSide` and the mirror shore `M.rightSide`. Over an actual class `act₀` of words in base letters, the
inputs of the supported actuality of a shore at the position of a slot (`ShoreSideInputs`) are:

* the openings of the five carriers `D`, `A`, `W`, `Wᵛ`, `N` of the side as range letters;
* the position of the slot as an actual endomorphism of the unit;
* the range-actuality of the opened natural maps of the side: the self-passage `r` and the passage `s` of the S-host,
  the adjoint chart, the cap and the cup of the wire, the two actions of `N` on the wire, the units and the products
  of `N` and of `calA = F(D)`, and the seed;
* the closure of `act₀` under the scalars `|S|^(±1/2)` and `h^(1/2)` of the side.

From these the objects of the shore are range letters (`sideRange_Wd`, `sideRange_M`, `sideRange_Md`,
`sideRange_D`, `sideHostRange`), all ranges of range-actual projections (`rangeLetter_ofRangeActual`): the genuine
dual of the wire through the unitary comparison with `F(Wᵛ)`, the cut wire and its dual through the left and the right
action of the position, the descended probe algebra through the corner of the S-host, and the host through the tensor
comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Cuts

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)}

/-- **The left action of an actual endomorphism of the unit is range-actual** on every range. -/
theorem RangeActual.unitLeft {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : (InducedCategory.homMk z : @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty) ∈ act₀.actual)
    {X : C} (rX : ReadWords.RangeLetterData act₀ X) : RangeActual act₀ rX rX (Chains.unitLeft z X) := by
  have e : baseHom (d.adjoint rX.j ≫ Chains.unitLeft z X ≫ rX.j) =
      baseHom (d.adjoint rX.j ≫ rX.j) ≫
        Chains.unitLeft (InducedCategory.homMk z : @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty)
          rX.base := by
    ext
    change d.adjoint rX.j ≫ Chains.unitLeft z X ≫ rX.j = (d.adjoint rX.j ≫ rX.j) ≫ Chains.unitLeft z _
    rw [Chains.unitLeft_natural, Category.assoc]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem rX.proj (actual_unitLeft act₀ hz rX.base)

/-- **The right action of an actual endomorphism of the unit is range-actual** on every range. -/
theorem RangeActual.unitRight {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : (InducedCategory.homMk z : @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty) ∈ act₀.actual)
    {X : C} (rX : ReadWords.RangeLetterData act₀ X) : RangeActual act₀ rX rX (Chains.unitRight z X) := by
  have e : baseHom (d.adjoint rX.j ≫ Chains.unitRight z X ≫ rX.j) =
      baseHom (d.adjoint rX.j ≫ rX.j) ≫
        Chains.unitRight (InducedCategory.homMk z : @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty)
          rX.base := by
    ext
    change d.adjoint rX.j ≫ Chains.unitRight z X ≫ rX.j = (d.adjoint rX.j ≫ rX.j) ≫ Chains.unitRight z _
    rw [Chains.unitRight_natural, Category.assoc]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem rX.proj (actual_unitRight act₀ hz rX.base)

/-- **An actual class closed under a scalar**: every actual map multiplied by the scalar is actual. -/
def ScalarClosed (act₀ : ActualClass (ReadWords.dagger read₀ d)) (c : ℂ) : Prop :=
  ∀ {b b' : Word L₀} {g : @Quiver.Hom (ReadWords.Words read₀) _ b b'}, g ∈ act₀.actual → c • g ∈ act₀.actual

/-- **The scalars closing an actual class are closed under products.** -/
theorem ScalarClosed.mul {act₀ : ActualClass (ReadWords.dagger read₀ d)} {c c' : ℂ} (h : ScalarClosed act₀ c)
    (h' : ScalarClosed act₀ c') : ScalarClosed act₀ (c * c') := fun hg => by
  rw [mul_smul]
  exact h (h' hg)

/-- **A unitary into a range is a range letter.** -/
abbrev rangeLetterOfUnitaryInto {X Y : C} (rY : ReadWords.RangeLetterData act₀ Y) (u : X ⟶ Y)
    (iso : u ≫ d.adjoint u = 𝟙 X) (coiso : d.adjoint u ≫ u = 𝟙 Y) : ReadWords.RangeLetterData act₀ X :=
  rangeLetter_ofRangeActual rY u iso ((RangeActual.id rY).congr coiso.symm)

end Cuts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} (σ : M.Side)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (pN : CPass O.res V σ.N)

section Maps

/-- **The comparison of the genuine dual of the wire of a side with `F(Wᵛ)`** (Lemma 13.19 and Section 15): the unitary
built from the opened cap and cup of the wire. -/
abbrev sideDualW :
    BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter ⟶ (carrierData O.res σ.Wv hV hp pWv).letter :=
  dualCarrierHom O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right

/-- **The comparison of the dual of the cut wire with `F(Wᵛ)`** (Lemma 15.16): an isometry with range the right action
of the position. -/
abbrev sideDualCut :
    BimCat.dualObj (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) ⟶ (carrierData O.res σ.Wv hV hp pWv).letter :=
  dualCut O.res hV hp σ.W σ.Wv σ.cap_hom σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv) (passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pW pWv) pW)
    (passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (passesCarrier_tensor O.res hV hp _ _ pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv))
    copy_snake_left copy_snake_right (σ.pos O hV i) (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The opened cap `Wᵛ ⊗ W → 𝟙` of the wire of a side. -/
abbrev sideCarrierEv :
    (carrierData O.res σ.Wv hV hp pWv).letter ⊗ (carrierData O.res σ.W hV hp pW).letter ⟶
      𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  carrierEv O.res hV hp σ.W σ.Wv σ.cap_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pWv pW)

/-- The opened cup `𝟙 → W ⊗ Wᵛ` of the wire of a side. -/
abbrev sideCarrierCoev :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
      (carrierData O.res σ.W hV hp pW).letter ⊗ (carrierData O.res σ.Wv hV hp pWv).letter :=
  carrierCoev O.res hV hp σ.W σ.Wv σ.cup_hom pW pWv (passesCarrier_unitC O.res hV hp)
    (passesCarrier_tensor O.res hV hp _ _ pW pWv)

/-- The tensor comparison `F(D) ⊗ F(A) ≅ F(D ⊗ A)` of the host of a side. -/
abbrev sideHostIso :
    BimCat.tensorObj (carrierData O.res σ.D hV hp pD).letter (carrierData O.res σ.A hV hp pA).letter ≅
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)

/-- The adjoint of the inverse side host isomorphism is the forward map. -/
theorem adj_sideHostIso_inv :
    BimCat.adj (sideHostIso σ O hV hp pD pA).inv = (sideHostIso σ O hV hp pD pA).hom := by
  rw [show (sideHostIso σ O hV hp pD pA).inv = BimCat.adj (sideHostIso σ O hV hp pD pA).hom from rfl,
    BimCat.adj_adj_bim]

end Maps

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))

/-- **The host `Z = F(D ⊗ A)` of a side as a range**, through the unitary tensor comparison. -/
abbrev sideHostRange (rD : ReadWords.RangeLetterData act₀ (carrierData O.res σ.D hV hp pD).letter)
    (rA : ReadWords.RangeLetterData act₀ (carrierData O.res σ.A hV hp pA).letter) :
    ReadWords.RangeLetterData act₀
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  rangeLetterOfUnitaryInto (rangeTensor act₀ rD rA) (sideHostIso σ O hV hp pD pA).inv
    (by
      change _ ≫ BimCat.adj (sideHostIso σ O hV hp pD pA).inv = _
      rw [adj_sideHostIso_inv]
      exact Iso.inv_hom_id _)
    (by
      change BimCat.adj (sideHostIso σ O hV hp pD pA).inv ≫ _ = _
      rw [adj_sideHostIso_inv]
      exact Iso.hom_inv_id _)

set_option maxHeartbeats 300000 in
/-- **The inputs of the supported actuality of a shore** (Section 15 and Lemma 15.16) at the position of the slot `i` of
the own code of the side `σ`: the five carriers as range letters over `act₀`, the position as an actual endomorphism of
the unit, the range-actuality of the opened natural maps of the side, and the scalars of the side in `act₀`. -/
structure ShoreSideInputs (hi : O.sort i = σ.s) where
  rD : ReadWords.RangeLetterData act₀ (carrierData O.res σ.D hV hp pD).letter
  rA : ReadWords.RangeLetterData act₀ (carrierData O.res σ.A hV hp pA).letter
  rW : ReadWords.RangeLetterData act₀ (carrierData O.res σ.W hV hp pW).letter
  rWv : ReadWords.RangeLetterData act₀ (carrierData O.res σ.Wv hV hp pWv).letter
  rN : ReadWords.RangeLetterData act₀ (σ.shoreN O hV hp pN).obj
  pos : (InducedCategory.homMk (σ.posUnit O hV i) :
    @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty) ∈ act₀.actual
  /-- The opened self-passage `F(r)` of `D` (Lemma 15.16). -/
  openedR : RangeActual act₀ (rangeTensor act₀ rD rD) (rangeTensor act₀ rD rD)
    (tensorOpened O.res hV hp σ.r_hom pD pD (passesCarrier_tensor O.res hV hp _ _ pD pD) pD pD
      (passesCarrier_tensor O.res hV hp _ _ pD pD))
  /-- The opened passage `F(s) : F(D) ⊗ F(A) → F(A) ⊗ F(D)` (Lemma 15.16). -/
  openedS : RangeActual act₀ (rangeTensor act₀ rD rA) (rangeTensor act₀ rA rD)
    (tensorOpened O.res hV hp σ.s_hom pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA) pA pD
      (passesCarrier_tensor O.res hV hp _ _ pA pD))
  /-- The adjoint opened chart `F(G)^*` read through the tensor comparisons (Lemma 15.16). -/
  chartAdj : RangeActual act₀ (rangeTensor act₀ rW rWv) (rangeTensor act₀ rD rA)
    (((carrierTensorIso O.res σ.W σ.Wv hV hp pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)).hom ≫
      BimCat.adj (carrierHom O.res hV hp σ.chart_hom (passesCarrier_tensor O.res hV hp _ _ pD pA)
        (passesCarrier_tensor O.res hV hp _ _ pW pWv))) ≫ (sideHostIso σ O hV hp pD pA).inv)
  /-- The opened cap of the wire (Lemma 15.16). -/
  ev : RangeActual act₀ (rangeTensor act₀ rWv rW) (rangeUnit act₀) (sideCarrierEv σ O hV hp pW pWv)
  /-- The opened cup of the wire (Lemma 15.16). -/
  coev : RangeActual act₀ (rangeUnit act₀) (rangeTensor act₀ rW rWv) (sideCarrierCoev σ O hV hp pW pWv)
  /-- The right action of `N` on the wire. -/
  rightAct : RangeActual act₀ (rangeTensor act₀ rW rN) rW (σ.shoreRW O hV hp pW pN)
  /-- The left action of `N` on the wire. -/
  leftAct : RangeActual act₀ (rangeTensor act₀ rN rW) rW (σ.shoreLamW O hV hp pW pN)
  /-- The unit of `N`. -/
  Nunit : RangeActual act₀ (rangeUnit act₀) rN (σ.shoreN O hV hp pN).unit
  /-- The unit of `calA = F(D)`. -/
  cAunit : RangeActual act₀ (rangeUnit act₀) rD (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit
  /-- The product of `calA = F(D)`. -/
  cAmul : RangeActual act₀ (rangeTensor act₀ rD rD) rD (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul
  /-- The seed of the wire (Section 15). -/
  seed : RangeActual act₀ (rangeUnit act₀) rW (σ.shoreSeed O hV hp pW)
  smul_scale : ScalarClosed act₀ (chartUnitScale (Fin q) σ.S)
  smul_scale_inv : ScalarClosed act₀ (chartUnitScale (Fin q) σ.S)⁻¹
  smul_cw : ScalarClosed act₀ σ.shoreCW

variable {σ O hV hp i pD pA pW pWv pN act₀} {hi : O.sort i = σ.s}
  (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

/-- **The host of the side as a range** over the inputs. -/
abbrev ShoreSideInputs.hostRange :
    ReadWords.RangeLetterData act₀
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  sideHostRange σ O hV hp pD pA act₀ G.rD G.rA

/-- **The genuine dual `Wᵛ` of the wire as a range letter**, through the unitary comparison with `F(Wᵛ)`. -/
abbrev ShoreSideInputs.rangeWd :
    ReadWords.RangeLetterData act₀ (BimCat.dualObj (carrierData O.res σ.W hV hp pW).letter) :=
  rangeLetterOfUnitaryInto G.rWv (sideDualW σ O hV hp pW pWv)
    (dualCarrierHom_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- **The cut wire `M = pW` as a range letter** (Lemma 15.16): the range of the left action of the position. -/
abbrev ShoreSideInputs.rangeM :
    ReadWords.RangeLetterData act₀ (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) :=
  rangeLetter_ofRangeActual G.rW (BimCat.cutι _ _ _ _ _) (BimCat.cutι_iso _ _ _ _ _)
    ((RangeActual.unitLeft G.pos G.rW).congr (BimCat.cutι_range _ _ _ _ _).symm)

/-- **The dual `Mᵛ` of the cut wire as a range letter** (Lemma 15.16): the range of the right action of the position on
`F(Wᵛ)`. -/
abbrev ShoreSideInputs.rangeMd :
    ReadWords.RangeLetterData act₀ (BimCat.dualObj (BimCat.cutObj (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i))) :=
  rangeLetter_ofRangeActual G.rWv (sideDualCut σ O hV hp i pW pWv)
    (dualCut_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    ((RangeActual.unitRight G.pos G.rWv).congr
      (dualCut_range _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm)

/-- **The descended probe algebra `D = p calA` as a range letter** (Lemma 15.16): the range of the left action of the
position on `calA = F(D)`. -/
abbrev ShoreSideInputs.rangeD :
    ReadWords.RangeLetterData act₀ (σ.shoreHost O hV hp i pD pA pW pWv hi).E :=
  rangeLetter_ofRangeActual G.rD (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    ((RangeActual.unitLeft G.pos G.rD).congr (σ.shoreHost O hV hp i pD pA pW pWv hi).krange.symm)

/-- The isometry of the genuine dual of the wire into `F(Wᵛ)` is range-actual. -/
theorem ShoreSideInputs.j_wd : RangeActual act₀ G.rangeWd G.rWv (sideDualW σ O hV hp pW pWv) :=
  RangeActual.rangeι _ _ _ _

/-- The isometry of the cut wire into the wire is range-actual. -/
theorem ShoreSideInputs.jM :
    RangeActual act₀ G.rangeM G.rW (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i)
      (carrierData O.res σ.W hV hp pW).letter (σ.pos_idem O hV i) (σ.pos_star O hV i)) :=
  RangeActual.rangeι _ _ _ _

/-- The isometry of the dual of the cut wire into `F(Wᵛ)` is range-actual. -/
theorem ShoreSideInputs.j_md : RangeActual act₀ G.rangeMd G.rWv (sideDualCut σ O hV hp i pW pWv) :=
  RangeActual.rangeι _ _ _ _

/-- The isometry of the descended probe algebra into `calA` is range-actual. -/
theorem ShoreSideInputs.j_d : RangeActual act₀ G.rangeD G.rD (σ.shoreHost O hV hp i pD pA pW pWv hi).k :=
  RangeActual.rangeι _ _ _ _

end SymPlGH.Evaluation.Odd.Record
