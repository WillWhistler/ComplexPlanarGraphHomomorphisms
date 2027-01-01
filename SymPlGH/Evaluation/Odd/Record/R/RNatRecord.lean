module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCups
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRead
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The record datum of a support pair (Section 44)

Lemma 13.19 (one physical boundary at the palette; the opened carriers of the letters),
Section 44 (the table of columns on the twisted lines of the slot permutations).

At the matrices of a support pair:

* `rnatLetter`: the eight base letters of the two shores, numbered;
* `rnatDatum`: **the record datum of a support pair**, with the sorts `Bool` of the outer codes, the regular summand of
  the dimension of the slot resolution, one letter for each base letter with the dimension of its carrier, and zero
  data;
* `rnatPlacement`, `rnatMatch`: **the record placement of the outer codes and the base letters on the local palette**,
  matched with the bank of the base letters;
* `rnatRecLetter`, `rnat_h_letter`: the letters `W`, `Wᵛ` of the chains read on the record letters of `V`, `Vᵛ`;
* `famTwistRealized`, `famStateMem_twistedCupRec`: **the twisted unitaries of the letters are realized** by the slot
  exchanges, and **the twisted cups of the letters are realized states** of the record placement (Lemma 13.27 and
  Section 44);
* `famRealProj`: **the column projections of the table on the twisted lines are actual up to scale** (Section 44) when
  the record matrices of the leaves are realized;
* `famLineGram`, `famLineProj`: **the Gram and projection hypotheses of the table** (Section 44): the Gram
  from the realized leaves alone, the projection hypothesis from the realized leaves and the projection rule of the
  passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **The base letters of the two shores, numbered**: the charged letters `V`, `Vᵛ`, `A_L`, `A_R`, `R1`, `Rv` and the
fine letters `D_L`, `D_R`. -/
def rnatLetter : Fin 8 ≃ ShoreCharged ⊕ Bool where
  toFun := ![.inl .V, .inl .Vd, .inl .AL, .inl .AR, .inl .R1, .inl .Rv, .inr false, .inr true]
  invFun
    | .inl .V => 0
    | .inl .Vd => 1
    | .inl .AL => 2
    | .inl .AR => 3
    | .inl .R1 => 4
    | .inl .Rv => 5
    | .inr false => 6
    | .inr true => 7
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (_ | _ | _ | _ | _ | _) | (_ | _) <;> rfl

variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer)

/-- **The record datum of a support pair**: the sorts `Bool` of the outer codes, the regular summand of the dimension
of the slot resolution, one letter for each base letter with the dimension of its carrier, and zero data. -/
def rnatDatum : RecordDatum L where
  sorts := Bool
  slots := S.outer.slotCount O.sort
  rdim := O.k
  mul := 0
  unit := 0
  slotAction _ := 0
  letters := 8
  letterDim a := Fintype.card (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)) (rnatLetter a))
  dual := id
  letterSort _ := false
  passage _ := 0
  reader _ _ := 0
  coupons := 0
  couponIn k := k.elim0
  couponOut k := k.elim0
  coupon k := k.elim0
  cup _ := 0
  cap _ := 0
  root := 0
  reading := 0
  conj := RingHom.id _

/-- The coordinates of the letters of the record datum of a support pair, as those of the carriers of their base
letters. -/
def rnatCoord (a : Fin 8) :
    Fin ((rnatDatum L M xfer O).letterDim a) ≃
      baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)) (rnatLetter a) :=
  (Fintype.equivFin _).symm

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The record placement of a support pair**: the outer codes at their class charts and the base letters on the pins
of their shores, on the local palette, each letter of the record placed as its base letter. -/
def rnatPlacement :
    SlotPlacementData (rnatDatum L M xfer O) S.outer (Rp := FramedCyclicPresentation.localPalette D period) :=
  Fine.PaletteFrameData.toPlacement (D := rnatDatum L M xfer O)
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots) rnatLetter (rnatCoord L M xfer O) (outerCodeChart_typed S.charts)
    (fun a => baseChart_typed _ _ (rnatLetter a))

/-- **The record placement of a support pair is matched with the bank of the base letters**: its members between
opened words of letters are the nonzero multiples of the members of the bank at the sorts of the slots. -/
def rnatMatch :
    PlacementMatch (rnatPlacement L M xfer O positive conj keep roots)
      (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
        conj keep roots finite O.sort) :=
  Fine.PaletteFrameData.placementMatch (D := rnatDatum L M xfer O)
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots) rnatLetter (rnatCoord L M xfer O) (outerCodeChart_typed S.charts)
    (fun a => baseChart_typed _ _ (rnatLetter a)) O.sort (fun h => local_adjoint C conj keep h)
    (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
      positive conj keep roots)
    ((baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots).raysFinite O.sort (fun word => C.finite_markedRays_of_rawType finite word))

/-- The record letters of the letters `W`, `Wᵛ` of the wire: those of the base letters `V`, `Vᵛ`. -/
def rnatRecLetter (b : Bool) : Fin 8 := if b then 1 else 0

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

/-- **The letters `W`, `Wᵛ` of the chains of a cell are read on the record letters of `V`, `Vᵛ`**: the base word of
each letter is the letter of the words at its record letter. -/
theorem rnat_h_letter (b : Bool) :
    ReadWords.baseWord (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
        a).base)
      ((famCellInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).chainData.letter
        b) =
      .letter ((rnatMatch L M xfer O positive conj keep roots).letter (rnatRecLetter b)) := by
  cases b <;> rfl

variable (h_vv : V * Vᴴ = 1)

open scoped Notation.Tlf Notation.mN Notation.hN Notation.SN

/-- **The twisted unitaries of the letters of a support pair are realized** (Lemma 13.27 rule 2): by the slot exchanges
`α_g ⊗ 1` of the record placement, since the letters carry the slot action of their lines. -/
theorem famTwistRealized (b : Bool) (g : SlotPerm (S.outer.slotCount O.sort)) :
    TwistRealized (mN) rnatRecLetter (hN) (Tlf) b g :=
  twistRealized_of_letterTwisted (mN) rnatRecLetter (hN) (Tlf) (outerCode_cross xfer S.charts S.hL S.hR) h_vv id
    (fun _ => rfl) (famLetterTwisted M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀)
    b g

/-- **The twisted cups of the letters of a support pair are realized states** (Section 44): the hypothesis on
the twisted cups of the induction over the expressions on the lines, at the record placement of the support pair. -/
theorem famStateMem_twistedCupRec (b : Bool) (g : SlotPerm (S.outer.slotCount O.sort)) :
    (SN).StateMem O.sort O.res
      (.prod (.prod .ref (.word (recWord rnatRecLetter [b]))) (.prod .ref (.word (recWord rnatRecLetter [!b]))))
      (twistedCupRec (mN) (Tlf) rnatRecLetter (hN) b g) :=
  stateMem_twistedCupRec (mN) rnatRecLetter (hN) (Tlf) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR) (outerCode_unit xfer S.charts roots)
    (fun u => Fine.PaletteFrameData.toPlacement_passMem _ _ _ _ _ O.sort
      (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer
        C positive conj keep roots) u)
    h_vv (fun h => local_adjoint C conj keep h) b g
    (famTwistRealized L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv b g)

/-- **The column projections of the table of a support pair are actual up to scale when the record matrices of the
leaves are realized** (Section 44): the hypothesis `RealProj` of the table on the twisted lines of the slot
permutations. The bends are realized by `famStateMem_twistedCupRec`; the record bank memberships are those of the
outer codes and of the passages of the frame through the base letters. -/
theorem famRealProj {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶
      (ReadWords.functor (ReadWords.extRead
        (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
        (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read)).obj
        ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i))) :
    (Tlf).RealProj (m := mm) (ll := ll) (lw := lw) (lst := lst) :=
  realProj_of_letterTwisted (mN) rnatRecLetter (hN) (Tlf) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR) (outerCode_unit xfer S.charts roots)
    (fun u => Fine.PaletteFrameData.toPlacement_passMem _ _ _ _ _ O.sort
      (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer
        C positive conj keep roots) u)
    h_vv (fun h => local_adjoint C conj keep h) id (fun _ => rfl)
    (famLetterTwisted M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀) hleaf

open scoped Notation.ActN Notation.FmN Notation.rlN Notation.ExtN

/-- **The Gram hypothesis of the table of a support pair** (Sections 13 and 44): the Gram of each expression on the
twisted lines is a positive multiple of a projection when the record matrices of the leaves are realized, since its
column projection is then a realized actual map up to scale and the actual maps have finitely many rays. -/
theorem famLineGram {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶
      (ReadWords.functor (ReadWords.extRead (ActN) (FmN).toShores.read)).obj ((ExtN).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i))) :
    Pair.LineGram BimCat.bimMonoidalDagger ((Tlf).lineData mm ll lw lst) :=
  (Tlf).lineGram_of_real (ReadWords.extAct_finite _ _ _ _ _
      (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots))
    (famRealProj L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv hleaf)

/-- **The projection hypothesis of the table of a support pair** (Lemma 15.16 and Section 44): every column projection
`U U†` of the table on the twisted lines is natural for the realized passages of a family of objects through the words,
when the record matrices of the leaves are realized and the passages satisfy the projection rule of Lemma 15.16: each
passage is natural for the idempotent nonzero multiples of the supported actual maps of the words, as the passages of
the lift detectors are. -/
theorem famLineProj {Ξ : Type} {Xo : Ξ → ReadWords.Words (ReadWords.extRead (ActN) (FmN).toShores.read)}
    (rp : ∀ x T, Structure.Passage (ReadWords.dagger (ReadWords.extRead (ActN) (FmN).toShores.read)
      BimCat.bimMonoidalDagger) (Xo x) ((ExtN).wordObj T))
    (rule : ∀ x T (A : (ExtN).wordObj T ⟶ (ExtN).wordObj T) (c : ℂ),
      A ∈ (ReadWords.extAct (FmN).toShores.read (fun a => (rlN a).base) (fun a => (rlN a).j) (fun a => (rlN a).iso)
        (fun a => (rlN a).proj)).actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
          SymPlGH.Evaluation.Odd.Detectors.PassNatural (rp x T) (rp x T) (c⁻¹ • A))
    {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶
      (ReadWords.functor (ReadWords.extRead (ActN) (FmN).toShores.read)).obj ((ExtN).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i))) :
    Pair.WordPassages.LineProj (fun x => (Tlf).wordPassages (lst := lst) (rp x)) :=
  (Tlf).lineProj_of_real rp rule
    (famRealProj L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv hleaf)
    (famLineGram L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv hleaf)
    (Pair.linePos_bimCat _)

end SymPlGH.Evaluation.Odd.Record
