module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradePasses
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductPassages
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockPassages
public import SymPlGH.Evaluation.Odd.Chains.LiftPad
public import SymPlGH.Evaluation.Odd.Chains.MateNatural
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passages of the word of the comparison code through the letters (Lemma 15.17)

Lemma 15.17 (the passages of a code of the cell through `W` and `Wᵛ`: unitary, actual, keeping
the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate of the passage
through `W`), Lemma 15.16, Section 15 (the passage of X through a physical word intertwines every
other probe's passage with its induced crossing on that probe), Section 15 (the joint crossing is
the identity through `W` and `Wᵛ`), Lemma 15.17 (`Λ` is made of the separability tensor, the two
actions and the passage of the vacuum).

* `Chains.objNatural_mate`: a map natural for two passages through `W` is natural for their genuine mates through
  `Wᵛ`;
* `lift_mate`: the passages of a total-zero lift through `W` and `Wᵛ` are genuine mates;
* `Detectors.lambdaCore_natural`, `Detectors.twistedMul_objNatural`, `Detectors.twistedUnit_objNatural`: the loop
  shape, the twisted product and the twisted unit of natural parts are natural.

At the cell of the last pair of slots, for the passage `(P_R P_L)` of a host letter through each letter:

* `cellVacLetter_objNatural`: **the passage of a vacuum lift through a probe is natural through `W` and `Wᵛ`**;
* `cellJVacPass_objNatural`, `cellLambda_objNatural`: **the passage of the vacuum through the host and the projection
  `Λ` onto the crossed commutant are natural for the passages of the host letter through the letters**.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map natural for two passages through `W` is natural for their genuine mates through `Wᵛ`**: the passages
through `Wᵛ` are the mates of the passages through `W` (`wireMate_unique`), and the mate is natural in the passing
object (`wireMate_natural`). -/
theorem objNatural_mate {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C)
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {A B : C} {p : Passage d A W} {pd : Passage d A Wd} {q : Passage d B W} {qd : Passage d B Wd}
    (hp : CupPasses cup p pd) (hq : CupPasses cup q qd) {g : A ⟶ B} (h : ObjNatural p q g) :
    ObjNatural pd qd g := by
  have ep : pd.map = wireMate (d := d) cup cap p.map :=
    wireMate_unique cup cap snake_Wd p.map p.unitary_left pd.map hp
  have eq : qd.map = wireMate (d := d) cup cap q.map :=
    wireMate_unique cup cap snake_Wd q.map q.unitary_left qd.map hq
  have hadj : (W ◁ g) ≫ d.adjoint q.map = d.adjoint p.map ≫ (g ▷ W) := by
    unfold ObjNatural at h
    have e1 : d.adjoint p.map ≫ (g ▷ W) ≫ q.map = W ◁ g := by
      rw [h, ← Category.assoc, p.unitary_right, Category.id_comp]
    calc (W ◁ g) ≫ d.adjoint q.map = (d.adjoint p.map ≫ (g ▷ W) ≫ q.map) ≫ d.adjoint q.map := by rw [e1]
      _ = d.adjoint p.map ≫ (g ▷ W) := by simp only [Category.assoc, q.unitary_left, Category.comp_id]
  unfold ObjNatural
  rw [ep, eq]
  exact wireMate_natural cup cap g p.map q.map hadj

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

section Generic

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The loop shape of natural parts is natural**: for a passage `p` of `X`, a unit flipped by `p`, an endomorphism,
a product and a coproduct natural for `p` and a crossing natural for `p ⊗ p`. -/
theorem lambdaCore_natural {X Z : C} {p : Passage d X Z} {η : 𝟙_ C ⟶ X} {e : X ⟶ X} {μ : X ⊗ X ⟶ X}
    {δ : X ⟶ X ⊗ X} {v : X ⊗ X ⟶ X ⊗ X} (hη : ObjNatural (Passage.ofUnit Z) p η) (he : ObjNatural p p e)
    (hμ : ObjNatural (p.tensorLeft p) p μ) (hδ : ObjNatural p (p.tensorLeft p) δ)
    (hv : ObjNatural (p.tensorLeft p) (p.tensorLeft p) v) :
    ObjNatural p p ((λ_ X).inv ≫ ((η ≫ e ≫ δ ≫ (e ⊗ₘ e)) ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ (v ≫ (X ◁ e) ≫ μ)) ≫
      (e ▷ X) ≫ μ) :=
  (ObjNatural.leftUnitor_inv p).comp ((ObjNatural.whiskerRight p (hη.comp (he.comp (hδ.comp
    (ObjNatural.tensor he he))))).comp ((ObjNatural.associator p p p).comp ((ObjNatural.whiskerLeft p
      (hv.comp ((ObjNatural.whiskerLeft p he).comp hμ))).comp ((ObjNatural.whiskerRight p he).comp hμ))))

/-- **The twisted product of two products natural for two passages, through a twist natural for them, is natural**
for the passage of the tensor product. -/
theorem twistedMul_objNatural (AR AL : FrobeniusAlgebra d) {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj} {Z : C}
    {pR : Passage d AR.obj Z} {pL : Passage d AL.obj Z} (hR : pR.MulNatural AR) (hL : pL.MulNatural AL)
    (hτ : ObjNatural (pL.tensorLeft pR) (pR.tensorLeft pL) τ) :
    ObjNatural ((pR.tensorLeft pL).tensorLeft (pR.tensorLeft pL)) (pR.tensorLeft pL) (Fine.twistedMul AR AL τ) :=
  (objNatural_twist pR pL hτ).comp
    (ObjNatural.tensor ((mulNatural_iff AR pR).1 hR) ((mulNatural_iff AL pL).1 hL))

/-- **The twisted unit of two units flipped by two passages is flipped by the passage of the tensor product.** -/
theorem twistedUnit_objNatural (AR AL : FrobeniusAlgebra d) {Z : C} {pR : Passage d AR.obj Z}
    {pL : Passage d AL.obj Z} (hR : pR.UnitFlip AR) (hL : pL.UnitFlip AL) :
    ObjNatural (Passage.ofUnit Z) (pR.tensorLeft pL) (Fine.twistedUnit AR AL) :=
  (ObjNatural.leftUnitor_inv (Passage.ofUnit Z)).comp
    (ObjNatural.tensor ((unitFlip_iff AR pR).1 hR) ((unitFlip_iff AL pL).1 hL))

end Generic

section Lifts

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- **The passages of a total-zero lift through `W` and `Wᵛ` are genuine mates** when the powers of its probe pass
the cup literally. -/
theorem lift_mate {s : D.ProbeSide} (X : TotalZeroLift s)
    (hpow : ((s.powerPassage true X.n).cable (s.powerPassage false X.n)).Transparent D.cup) :
    CupPasses D.cup (X.letterPassage false) (X.letterPassage true) := by
  have hc := ObjNatural.cable (X.passes true) (X.passes false)
  rw [Alpha.cupPasses_iff]
  exact Passage.transparent_congr (restrict_cable_map _ _ X.incl X.incl_iso (X.passes true) (X.passes false) hc).symm
    (transparent_restrict _ X.incl X.incl_iso hc D.cup hpow)

end Lifts

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Corner


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.JUnit

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.LPs

without_info_trees
open scoped Notation.QP

without_info_trees
open scoped Notation.VLL

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFix

without_info_trees
open scoped Notation.PLaw

without_info_trees
open scoped Notation.PFam_2

without_info_trees
open scoped Notation.PLL

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The passage of a vacuum lift through a probe -/

/-- The passages of a vacuum lift through `W` and `Wᵛ` are genuine mates. -/
theorem cellVacLift_mate (x : Bool) :
    CupPasses (ExtC).cup (((Lifts) x).letterPassage false) (((Lifts) x).letterPassage true) :=
  Detectors.lift_mate ((Lifts) x) (Alpha.cup_transparent_power (D := ExtC) (S := (ExtC).side) x 1)

/-- **The passage of a vacuum lift through a probe is natural through `W` and `Wᵛ`** (Section 15): through
`W` by the anchor of the seed, through `Wᵛ` by the genuine mates. -/
theorem cellVacLetter_objNatural (x c b : Bool) :
    ObjNatural ((((Lifts) x).letterPassage b).tensorLeft (LPs c b)) ((LPs c b).tensorLeft (((Lifts) x).letterPassage b))
      (((VFam).letters x (.inr (.inl c))).map) := by
  have hW : ObjNatural ((((Lifts) x).letterPassage false).tensorLeft (LPs c false))
      ((LPs c false).tensorLeft (((Lifts) x).letterPassage false)) (((VFam).letters x (.inr (.inl c))).map) :=
    Alpha.liftLetter_objNatural (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) (Law) x c
  cases b
  · exact hW
  · exact Chains.objNatural_mate (ExtC).cup (ExtC).cap (ExtC).snake_Wd
      (Fine.cupPasses_tensorLeft (cellVacLift_mate M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw x) (Alpha.side_laws (ExtC) c).mate)
      (Fine.cupPasses_tensorLeft (Alpha.side_laws (ExtC) c).mate (cellVacLift_mate M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)) hW

/-- The letter of a vacuum lift in its probe is natural from the passage of the lift to the passage of the probe. -/
theorem cellLastιC_objNatural (x b : Bool) :
    ObjNatural (((Lifts) x).letterPassage b) (LPs x b)
      (cellLastιC M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x) :=
  SymPlGH.Evaluation.Odd.Record.cellLastι_letterNatural ..

/-- The letters of the two vacuum lifts in the host are natural from the passages of the lifts to the passage of
the host letter. -/
theorem cellJVacIncl_objNatural (b : Bool) :
    ObjNatural (VLL b) (QP b)
      (cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) :=
  ObjNatural.tensor
    (cellLastιC_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      true b)
    (cellLastιC_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      false b)

/-- **The passage of the vacuum through the host is natural through each letter.** -/
theorem cellJVacCable_objNatural (b : Bool) :
    ObjNatural ((VLL b).tensorLeft (QP b)) ((QP b).tensorLeft (VLL b))
      (cellJVacCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer).map := by
  have h := fun x c => cellVacLetter_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer x c b
  unfold cellJVacCable
  exact objNatural_tensorLeft_map (objNatural_cable_map (h true true) (h true false))
    (objNatural_cable_map (h false true) (h false false))

/-- **The passage of the vacuum through the host, written on the host, is natural for the passages of two host
letters.** -/
theorem cellJVacPass_objNatural (b : Bool) :
    ObjNatural ((QP b).tensorLeft (QP b)) ((QP b).tensorLeft (QP b))
      (cellJVacPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer) := by
  have hi := cellJVacIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw b
  exact (ObjNatural.whiskerRight (QP b) hi.adjoint).comp ((cellJVacCable_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL
    pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer b).comp (ObjNatural.whiskerLeft (QP b) hi))

/-! ### The host and `Λ` -/

/-- **The product of the host is natural for the passages of host letters** (for Lemma 15.17). -/
theorem cellJHostMul_objNatural (b : Bool) :
    ObjNatural ((QP b).tensorLeft (QP b)) (QP b) (Fine.twistedMul (ExtC).Q (ExtC).P (CrossE)) :=
  Detectors.twistedMul_objNatural (ExtC).Q (ExtC).P
    (cellProbe_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true b)
    (cellProbe_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false
      b)
    (cellLastCross_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw
      hVe hpe hVz b)

/-- **The unit of the host is flipped by the passages of the host letter.** -/
theorem cellJHostUnit_objNatural (b : Bool) :
    ObjNatural (Passage.ofUnit ((ExtC).letter b)) (QP b) (Fine.twistedUnit (ExtC).Q (ExtC).P) :=
  Detectors.twistedUnit_objNatural (ExtC).Q (ExtC).P
    (cellProbe_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true b)
    (cellProbe_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false b)

/-- **The vacuum of the host is natural for the passages of the host letter.** -/
theorem cellJVacE_objNatural (b : Bool) :
    ObjNatural (QP b) (QP b) (cellJVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw) := by
  cases b
  · exact ObjNatural.tensor
      (cellVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  · exact ObjNatural.tensor
      (cellVacE_toWd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellVacE_toWd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)

/-- **The projection `Λ` onto the crossed commutant is natural for the passages of the host letter** (Lemma 15.17):
its parts are. -/
theorem cellLambda_objNatural (b : Bool) : ObjNatural (QP b) (QP b) (LamC) := by
  have hm := cellJHostMul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀
    hw hVe hpe hVz b
  unfold cellLambda
  exact Detectors.objNatural_smul _ (Detectors.lambdaCore_natural
    (cellJHostUnit_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw b)
    (cellJVacE_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    hm hm.adjoint
    (cellJVacPass_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer b))

/-! ### The total-zero lifts and the range `J′` -/

/-- The passages of a total-zero lift through `W` and `Wᵛ` are genuine mates. -/
theorem cellPDDLift_mate (x : Bool) :
    CupPasses (ExtC).cup (((PLift) x).letterPassage false) (((PLift) x).letterPassage true) :=
  Detectors.lift_mate ((PLift) x) (Alpha.cup_transparent_power (D := ExtC) (S := (ExtC).side) x 2)

/-- **The passage of a total-zero lift through a probe is natural through `W` and `Wᵛ`** (for Lemma 15.17). -/
theorem cellPDDLetter_objNatural (x c b : Bool) :
    ObjNatural ((((PLift) x).letterPassage b).tensorLeft (LPs c b)) ((LPs c b).tensorLeft (((PLift) x).letterPassage b))
      (((PFam).letters x (.inr (.inl c))).map) := by
  have hW : ObjNatural ((((PLift) x).letterPassage false).tensorLeft (LPs c false))
      ((LPs c false).tensorLeft (((PLift) x).letterPassage false)) (((PFam).letters x (.inr (.inl c))).map) :=
    Alpha.liftLetter_objNatural (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (PLift) (fun k => ((UReal) k).unit_retract) (PFix) (Hut) (PLaw) x c
  cases b
  · exact hW
  · exact Chains.objNatural_mate (ExtC).cup (ExtC).cap (ExtC).snake_Wd
      (Fine.cupPasses_tensorLeft (cellPDDLift_mate M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw x) (Alpha.side_laws (ExtC) c).mate)
      (Fine.cupPasses_tensorLeft (Alpha.side_laws (ExtC) c).mate (cellPDDLift_mate M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)) hW

/-- **The inclusion of a total-zero lift into the square of its probe is natural** from the passage of the lift to
the passage of the square. -/
theorem cellJSq_objNatural (x b : Bool) :
    ObjNatural (((PLift) x).letterPassage b) ((LPs x b).tensorLeft (LPs x b))
      (cellJSq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x) :=
  (objNatural_restrict _ ((PLift) x).incl ((PLift) x).incl_iso (((PLift) x).passes b)).comp
    (ObjNatural.whiskerLeft (LPs x b) (ObjNatural.rightUnitor (LPs x b)))

/-- **The middle crossing of two host letters is natural** (for Lemma 15.17). -/
theorem cellJMid_objNatural (b : Bool) :
    ObjNatural ((QP b).tensorLeft (QP b)) (((LPs true b).tensorLeft (LPs true b)).tensorLeft
      ((LPs false b).tensorLeft (LPs false b)))
      (cellJMid M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz) :=
  objNatural_twist (LPs true b) (LPs false b)
    (cellLastCross_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw hVe hpe hVz b)

/-- **The inclusion of `X_t ⊗ X_f` into two host letters is natural** from the passage of the lift word to the
passage of the two host letters. -/
theorem cellJIncl_objNatural (b : Bool) : ObjNatural (PLL b) ((QP b).tensorLeft (QP b)) (Incl) :=
  (ObjNatural.tensor
    (cellJSq_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      true b)
    (cellJSq_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false
      b)).comp
    (cellJMid_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe
      hVz b).adjoint

/-- **The range `J′` before compression is natural for the passages of the lift word** (Lemma 15.17). -/
theorem cJRangeY_objNatural (b : Bool) :
    ObjNatural (PLL b) (PLL b) (cJRangeY M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀
      r₀ hr₀ hw h_vv lxfer hVe hpe hVz) := by
  have hi := cellJIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀
    hw hVe hpe hVz b
  have hl := cellLambda_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz b
  unfold cJRangeY
  exact hi.comp ((ObjNatural.tensor hl hl).comp hi.adjoint)

/-- **The range `J′` is natural for the passages of two host letters** (Lemma 15.17). -/
theorem cJRange_objNatural (b : Bool) : ObjNatural ((QP b).tensorLeft (QP b)) ((QP b).tensorLeft (QP b)) (Rg) := by
  have hi := cellJIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀
    hw hVe hpe hVz b
  exact hi.adjoint.comp ((cJRangeY_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz b).comp hi)

/-- **The passage of `X_t ⊗ X_f` through the host is natural through each letter.** -/
theorem cellJPass_objNatural (b : Bool) :
    ObjNatural ((PLL b).tensorLeft (QP b)) ((QP b).tensorLeft (PLL b))
      (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer).map := by
  have h := fun x c => cellPDDLetter_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer x c b
  unfold cellJPass
  exact objNatural_tensorLeft_map (objNatural_cable_map (h true true) (h true false))
    (objNatural_cable_map (h false true) (h false false))

/-- **The product before scaling is natural for the passages of host letters**: the passage of the pair through
the third letter and the products of the host are. -/
theorem cJMulRaw_objNatural (b : Bool) :
    ObjNatural (((QP b).tensorLeft (QP b)).tensorLeft ((QP b).tensorLeft (QP b))) ((QP b).tensorLeft (QP b))
      (cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz) := by
  have hi := cellJIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀
    hw hVe hpe hVz b
  have hm := cellJHostMul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀
    hw hVe hpe hVz b
  have h3 : ObjNatural (((QP b).tensorLeft (QP b)).tensorLeft (QP b)) ((QP b).tensorLeft ((QP b).tensorLeft (QP b)))
      (cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe
        hpe hVz) :=
    (ObjNatural.whiskerRight (QP b) hi.adjoint).comp ((cellJPass_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer b).comp (ObjNatural.whiskerLeft (QP b) hi))
  unfold cJMulRaw
  exact (ObjNatural.associator_inv _ _ _).comp ((ObjNatural.whiskerRight (QP b) h3).comp
    ((ObjNatural.associator _ _ _).comp ((ObjNatural.whiskerLeft (QP b) (ObjNatural.associator _ _ _)).comp
      ((ObjNatural.associator_inv _ _ _).comp (ObjNatural.tensor hm hm)))))


end Corner

end SymPlGH.Evaluation.Odd.Record
