module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreActChartMulAt
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealizeMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairAlphabet
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.MidCapsWords
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized product of the probe of a side under the middle caps (Section 15)

See Section 15.

* `ShoreSide.sideRealize_midCaps`: **the middle caps of two realized elements of the probe of a side** are
  `c c̄⁻¹ |q|^(-1/2)` times the realization of their product, `c` the chart unit scale of the side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.ShoreSide

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pN : CPass O.res V σ.N) (hi : O.sort i = e σ.s) (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  {Y : BimCat (cornerRefFrobenius hV)} (v : (carrierData O.res σ.W hV hp pW).letter ⟶ Y)

local notation "Sp" => σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi

/-- **The middle caps of two realized elements of the probe of a side** (Section 15): the inner `coev_Y^*` inside
the outer `ev_Y` give `c c̄⁻¹ |q|^(-1/2)` times the realization of the product of the probe. -/
theorem sideRealize_midCaps (hv : v ≫ BimCat.adj v = 𝟙 _) :
    (σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v ⊗ₘ σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v) ≫
        BimCat.ShorePackages.midCapsY Y =
      (chartUnitScale (Fin q) σ.S * (star (chartUnitScale (Fin q) σ.S))⁻¹ * hadamardClassScale (Fin q)) •
        ((Sp).probe.mulP ≫ σ.sideRealize O hV hp i pD pA pW pWv pN hi hcpi v) :=
  (Sp).realize_midCaps _ _ _ (σ.carryCut_iso O hV hp i pD pA pW pWv pN hi hcpi v hv) _
    (σ.actChart_mul_unitB O hV hp i pD pA pW pWv pN hi hcpi)

end SymPlGH.Evaluation.Odd.ShoreSide

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors ReadWords

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C} {act₁ : ActualClass (dagger B d)} {D₁ : ChainData (dagger B d) act₁}
  (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : ReadWords.Words B} (f : u ⟶ w), f ∈ act₁.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

/-- **The middle caps on the words with more letters** (Section 15): a realization `r` of a probe whose product is
realized by the middle contraction on the words gives, read on the words with more letters through `pairWords`, a
realization whose product is realized by the middle caps. -/
theorem inl_incl_midKWords {P : ReadWords.Words B} (r : P ⟶ (D₁.Wd ⊗ D₁.W) ⊗ (D₁.Wd ⊗ D₁.W))
    (mul : P ⊗ P ⟶ P) (μ : ℂ)
    (hr : (r ⊗ₘ r) ≫ midKOf ((dagger B d).adjoint (nestCup D₁.cup ((dagger B d).adjoint D₁.cap))) = μ • (mul ≫ r)) :
    ((inlHom (B' := B') r ≫ (D₁.inl act' hact finite').pairWords) ⊗ₘ
        (inlHom (B' := B') r ≫ (D₁.inl act' hact finite').pairWords)) ≫ (D₁.inl act' hact finite').midKWords =
      μ • (inlHom (B' := B') mul ≫ inlHom (B' := B') r ≫ (D₁.inl act' hact finite').pairWords) := by
  refine (D₁.inl act' hact finite').incl_midKWords (inlHom (B' := B') r) (inlHom (B' := B') mul) μ ?_
  have h := congrArg (inlHom (B' := B')) hr
  rw [show inlHom (B' := B') (μ • (mul ≫ r)) = μ • inlHom (B' := B') (mul ≫ r) from (inlHomₗ _ _).map_smul _ _] at h
  simp only [inlHom_comp, inlHom_tensorHom', midKOf, inlHom_whiskerLeft, inlHom_whiskerRight,
    inlHom_associator_hom, inlHom_associator_inv, inlHom_leftUnitor_hom, inlHom_adjoint, inlHom_nestCup] at h
  unfold midKOf
  exact h

end SymPlGH.Evaluation.Odd.Chains.ChainData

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

variable (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre RNatCell.Notation.Dat

set_option hygiene false in
local notation "RL" => (InducedCategory.homMk (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true r₀)
    pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)) :
  @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P false))
    (.tensor (.tensor (.letter .Wd) (.letter .W)) (.tensor (.letter .Wd) (.letter .W))))

/-- The cup of the wire of the cell is the adjoint genuine evaluation of the wire. -/
theorem cellWire_cup_hom : ((Dat).cup).hom = BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualEv := rfl

/-- The cap of the wire of the cell is the adjoint genuine coevaluation of the wire. -/
theorem cellWire_cap_hom : ((Dat).cap).hom =
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierData O.res M.L1 hV hp pL1).letter.dualCoev :=
  rfl

set_option maxHeartbeats 800000 in
/-- The product of the left probe of the cell is the product of the descended probe of its side. -/
theorem cellLeft_mul_hom : (((Dat).side false).probe.mul).hom =
    (M.leftSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _)).probe.mulP := rfl

set_option maxHeartbeats 1700000 in
/-- **The middle contraction of two realized elements of the left probe at the cell** (Section 15), in the words
of the cell. -/
theorem cellLeft_midKOf :
    (RL ⊗ₘ RL) ≫ midKOf ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger
        (F := cornerRefFrobenius hV))).adjoint (Detectors.nestCup (Dat).cup
          ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
            (Dat).cap))) =
      (chartUnitScale (Fin q) M.leftSide.S * (star (chartUnitScale (Fin q) M.leftSide.S))⁻¹ *
          hadamardClassScale (Fin q)) • (((Dat).side false).probe.mul ≫ RL) := by
  have hb := M.leftSide.sideRealize_midCaps O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _) (adj_id_iso _)
  have ecup : (Dat).cup = InducedCategory.homMk (BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualEv) := by
    ext
    exact cellWire_cup_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have ecap : (ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
      (Dat).cap = InducedCategory.homMk (carrierData O.res M.L1 hV hp pL1).letter.dualCoev := by
    ext
    rw [ReadWords.dagger_adjoint_hom,
      cellWire_cap_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
    exact (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint _
  have emul : ((Dat).side false).probe.mul = InducedCategory.homMk
      (M.leftSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _)).probe.mulP := by
    ext
    exact cellLeft_mul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have h1 : midKOf (A := (Dat).Wd ⊗ (Dat).W) (A' := (Dat).Wd ⊗ (Dat).W)
      ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        (Detectors.nestCup (Dat).cup
          ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
            (Dat).cap))) =
      midKOf (A := (Dat).Wd ⊗ (Dat).W) (A' := (Dat).Wd ⊗ (Dat).W)
      ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        (Detectors.nestCup
          (InducedCategory.homMk (BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualEv) :
            𝟙_ (ReadWords.Words (Pre).toShores.read) ⟶ (Dat).Wd ⊗ (Dat).W)
          (InducedCategory.homMk (carrierData O.res M.L1 hV hp pL1).letter.dualCoev :
            𝟙_ (ReadWords.Words (Pre).toShores.read) ⟶ (Dat).W ⊗ (Dat).Wd))) := by
    rw [ecap, ecup]
  refine (congrArg (fun K => (RL ⊗ₘ RL) ≫ K) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => _ • (f ≫ RL)) emul).symm
  ext
  exact hb

open scoped Notation.ExtC Notation.UReal_cellJ

/-- The realized unit of the left probe is its realization read on the words with the projection letters. -/
theorem cellLeft_incl_eq : ((UReal) false).incl = ReadWords.inlHom (B' := ReadWords.projRead) RL ≫
    ((Dat).inl _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
      (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _))).pairWords := rfl

/-- The product of the left probe on the words with the projection letters. -/
theorem cellLeft_mul_eq : ((ExtC).side false).probe.mul =
    ReadWords.inlHom (B' := ReadWords.projRead) ((Dat).side false).probe.mul := rfl

set_option maxHeartbeats 1400000 in
/-- **The middle caps realize the product of the left probe at the cell** (Section 15): the premise `hmul` of the
realized host product, at the left side. -/
theorem cellLeft_hmul :
    (((UReal) false).incl ⊗ₘ ((UReal) false).incl) ≫ (ExtC).midKWords =
      (chartUnitScale (Fin q) M.leftSide.S * (star (chartUnitScale (Fin q) M.leftSide.S))⁻¹ *
          hadamardClassScale (Fin q)) • (((ExtC).side false).probe.mul ≫ ((UReal) false).incl) := by
  have h := ChainData.inl_incl_midKWords (D₁ := Dat) _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _)) RL _ _
    (cellLeft_midKOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  have e1 := cellLeft_incl_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e2 := cellLeft_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  rw [e1, e2]
  exact h

set_option hygiene false in
local notation "RR" => (InducedCategory.homMk (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l₀)
    pDR pAL pR1 pRv pAR (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
    (M.srcWire O hV hp pR1 pL1)) :
  @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P true))
    (.tensor (.tensor (.letter .Wd) (.letter .W)) (.tensor (.letter .Wd) (.letter .W))))

set_option maxHeartbeats 1000000 in
/-- The product of the right probe of the cell is the product of the descended probe of its side. -/
theorem cellRight_mul_hom : (((Dat).side true).probe.mul).hom =
    (M.rightSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)).probe.mulP := rfl

set_option maxHeartbeats 1700000 in
/-- **The middle contraction of two realized elements of the right probe at the cell** (Section 15), in the words
of the cell. -/
theorem cellRight_midKOf :
    (RR ⊗ₘ RR) ≫ midKOf ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger
        (F := cornerRefFrobenius hV))).adjoint (Detectors.nestCup (Dat).cup
          ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
            (Dat).cap))) =
      (chartUnitScale (Fin q) M.rightSide.S * (star (chartUnitScale (Fin q) M.rightSide.S))⁻¹ *
          hadamardClassScale (Fin q)) • (((Dat).side true).probe.mul ≫ RR) := by
  have hb := M.rightSide.sideRealize_midCaps O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
    (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1)
    (M.srcWire_iso O hV hp pR1 pL1)
  have ecup : (Dat).cup = InducedCategory.homMk (BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualEv) := by
    ext
    exact cellWire_cup_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have ecap : (ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
      (Dat).cap = InducedCategory.homMk (carrierData O.res M.L1 hV hp pL1).letter.dualCoev := by
    ext
    rw [ReadWords.dagger_adjoint_hom,
      cellWire_cap_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
    exact (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint _
  have emul : ((Dat).side true).probe.mul = InducedCategory.homMk
      (M.rightSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)).probe.mulP := by
    ext
    exact cellRight_mul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have h1 : midKOf (A := (Dat).Wd ⊗ (Dat).W) (A' := (Dat).Wd ⊗ (Dat).W)
      ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        (Detectors.nestCup (Dat).cup
          ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
            (Dat).cap))) =
      midKOf (A := (Dat).Wd ⊗ (Dat).W) (A' := (Dat).Wd ⊗ (Dat).W)
      ((ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
        (Detectors.nestCup
          (InducedCategory.homMk (BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualEv) :
            𝟙_ (ReadWords.Words (Pre).toShores.read) ⟶ (Dat).Wd ⊗ (Dat).W)
          (InducedCategory.homMk (carrierData O.res M.L1 hV hp pL1).letter.dualCoev :
            𝟙_ (ReadWords.Words (Pre).toShores.read) ⟶ (Dat).W ⊗ (Dat).Wd))) := by
    rw [ecap, ecup]
  refine (congrArg (fun K => (RR ⊗ₘ RR) ≫ K) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => _ • (f ≫ RR)) emul).symm
  ext
  exact hb

/-- The realized unit of the right probe is its realization read on the words with the projection letters. -/
theorem cellRight_incl_eq : ((UReal) true).incl = ReadWords.inlHom (B' := ReadWords.projRead) RR ≫
    ((Dat).inl _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
      (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _))).pairWords := rfl

/-- The product of the right probe on the words with the projection letters. -/
theorem cellRight_mul_eq : ((ExtC).side true).probe.mul =
    ReadWords.inlHom (B' := ReadWords.projRead) ((Dat).side true).probe.mul := rfl

set_option maxHeartbeats 1400000 in
/-- **The middle caps realize the product of the right probe at the cell** (Section 15): the premise `hmul` of the
realized host product, at the right side. -/
theorem cellRight_hmul :
    (((UReal) true).incl ⊗ₘ ((UReal) true).incl) ≫ (ExtC).midKWords =
      (chartUnitScale (Fin q) M.rightSide.S * (star (chartUnitScale (Fin q) M.rightSide.S))⁻¹ *
          hadamardClassScale (Fin q)) • (((ExtC).side true).probe.mul ≫ ((UReal) true).incl) := by
  have h := ChainData.inl_incl_midKWords (D₁ := Dat) _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _)) RR _ _
    (cellRight_midKOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  have e1 := cellRight_incl_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e2 := cellRight_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  rw [e1, e2]
  exact h

end SymPlGH.Evaluation.Odd.Record
