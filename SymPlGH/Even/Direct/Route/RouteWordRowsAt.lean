module

public import SymPlGH.Even.Direct.Route.RouteCapRows
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteDatumRange
public import SymPlGH.Even.Direct.Route.RouteLiftNatural
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The supports of the read cups and the caps of the walk at the datum of the route

Section 14 (the genuine cups and caps are natural for every passage and its mate) and Lemmas 14.36 and 14.37, read at
the lifts of the route (Lemma 14.24).

At the typed datum of the route (`routeTD`) over its untyped datum (`routeDatumAt`), in the field of its letters, the
laws of the read cups and the read caps of the walk hold: the copy reorders are a twist (`routeTwist_laws`) of the
lifted letters and of their readers (`routeTD_twistsLetters`, `routeTD_twistsReaders`); the coupons output their output
letters at the lifts (`routeAt_couponLetters`, from `kindCouponOut_letters`); the genuine cups and caps of the letters
are natural at every lift (`routeAt_cupForced`, `routeAt_capForced`, from `routeLiftNatural_datumCup` and
`routeLiftNatural_datumCap`), untwisted under the mate law (`routeAt_cupUntwisted`, `routeAt_capUntwisted`) and the
identity pairings (`routeAt_cupMapRep`, `routeAt_capMapRep`). So the supports of the caps and the read cups of the walk
are the word tables of `routeCap_suppAt_iff` and `routeCup_suppAt_iff` at the lifts of the route
(`routeAtCap_suppAt_iff`, `routeAtCup_suppAt_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))

set_option quotPrecheck false in
local notation "Rf" => rangeSection (routeLetters X).K
set_option quotPrecheck false in
local notation "Rc" => starRingEnd (routeLetters X).K.K
set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RDat₀" =>
  (routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RL" => (routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) s : LiftedLetters
    ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letters
    (Equiv.Perm (ClassVariant D DL DR C)))
set_option quotPrecheck false in
local notation "RAct" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option quotPrecheck false in
local notation "RMat" =>
  routeMat (routeDatumAt X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "𝐜" => letterCapOf (R := RDat₀) (routeDatumAt X R).lo
  ((routeDatumAt X R).lo_dual_datum (f := Rf) (conj := Rc))
set_option quotPrecheck false in
local notation "𝐮" => letterCupOf (R := RDat₀) (routeDatumAt X R).lo
  ((routeDatumAt X R).lo_dual_datum (f := Rf) (conj := Rc))

/-! ## The laws of the letters at the route -/

/-- **The coupons output their output letters at the lifts of the route**: the coupon outputs at the lifts of the
outputs by kind of the typed datum. -/
theorem routeAt_couponLetters (readers : Fin (RDat₀).letters → ℕ)
    (hreaders : ∀ l a, (RDat).readerCount ((RL).lo l a) = readers a) (un : Fin (RDat).letters → Fin (RDat₀).letters)
    (hun : ∀ x, (RDat).readerCount x = readers (un x)) (hunlo : ∀ l a, un ((RL).lo l a) = a)
    (I : (RL).CouponImage (RMat)) (hpos : ∀ a, 0 < (RDat).readerCount a) :
    ∀ ρ k g (tu : TSel readers), tu.letters = (RDat₀).signature.input k →
      (couponOutLOf (RL) readers hreaders un hun I (kindCouponOut (RDat) hpos) ρ k g tu).letters =
        (RDat₀).signature.output k :=
  fun ρ k g tu htu => letters_couponOutLOf (RL) readers hreaders un hun I (kindCouponOut (RDat) hpos) hunlo
    (kindCouponOut_letters (RDat) hpos) ρ k g tu htu

/-- **The genuine caps of the letters are natural at every lift of the route** (Section 14 and Lemma 14.24). -/
theorem routeAt_capForced (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (laws : (RDat).Laws) (a : Letter) :
    ForcedBy (fun k => ∀ ρ, (RDat).LiftNatural laws (RL).dim (RL).σ ((RL).passage laws) (RMat) (routeTwist X R) ρ k)
      (𝐜 a) :=
  (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr
    (routeLiftNatural_datumCap (TD := routeTD X R) (C := routeDatumAt X R) (laws := laws) mate
      (routeTwist_laws X R).one (routeDatum_rangeSection X R) (routeTD_rangeSection X R) _))

/-- **The genuine cups of the letters are natural at every lift of the route** (Section 14 and Lemma 14.24). -/
theorem routeAt_cupForced (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (laws : (RDat).Laws) (a : Letter) :
    ForcedBy (fun k => ∀ ρ, (RDat).LiftNatural laws (RL).dim (RL).σ ((RL).passage laws) (RMat) (routeTwist X R) ρ k)
      (𝐮 a) :=
  (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr
    (routeLiftNatural_datumCup (TD := routeTD X R) (C := routeDatumAt X R) (laws := laws) mate
      (routeTwist_laws X R).one (routeDatum_rangeSection X R) (routeTD_rangeSection X R) _))

/-- **The genuine caps of the letters are untwisted at the route** under the mate law. -/
theorem routeAt_capUntwisted (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (a : Letter) :
    Expr.Untwisted (RL).σ (𝐜 a) :=
  untwisted_letterCapOf (R := RDat₀) (RL).σ (routeDatumAt X R).lo
    ((routeDatumAt X R).lo_dual_datum (f := Rf) (conj := Rc))
    (routeLifted_σ_lo_dual (routeTD X R) Rf Rc s (routeDatumAt X R) mate) a

/-- **The genuine cups of the letters are untwisted at the route** under the mate law. -/
theorem routeAt_cupUntwisted (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (a : Letter) :
    Expr.Untwisted (RL).σ (𝐮 a) :=
  untwisted_letterCupOf (R := RDat₀) (RL).σ (routeDatumAt X R).lo
    ((routeDatumAt X R).lo_dual_datum (f := Rf) (conj := Rc))
    (routeLifted_σ_lo_dual (routeTD X R) Rf Rc s (routeDatumAt X R) mate) a

/-- **The genuine cap of a letter is the identity pairing at the lifts of the route.** -/
theorem routeAt_capMapRep (a : Letter) : MapRep (RL).dim (RMat) (𝐜 a) (capRep 1) :=
  mapRep_letterCapOf (R := RDat₀) (routeDatumAt X R).lo _ ((routeDatumAt X R).capsGenuine (routeDatum_rangeSection X R))
    a

/-- **The genuine cup of a letter is the identity pairing at the lifts of the route.** -/
theorem routeAt_cupMapRep (a : Letter) : MapRep (RL).dim (RMat) (𝐮 a) (cupRep 1) :=
  mapRep_letterCupOf (R := RDat₀) (routeDatumAt X R).lo _ ((routeDatumAt X R).cupsGenuine (routeDatum_rangeSection X R))
    a

/-! ## The supports of the caps and the read cups at the route -/

section Walk

variable {laws : ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Laws}
  {M : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) laws} (W : WordLines M)
  (readers : Fin ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).letters → ℕ)
  (hreaders : ∀ l a, ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount
    ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s).lo l a) = readers a)
  (un : Fin ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).letters →
    Fin ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).letters)
  (hun : ∀ x, ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s).lo l a) = a)
  (I : (routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s).CouponImage
    (routeMat (routeDatumAt X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)))
  (hpos : ∀ a, 0 < ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount a)
  (hsize : ∀ b, 0 < M.size b) {d : ℕ}
  (code : ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d)
  (hr : ∀ a, ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).signature
    (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)))
  (ws : WordProgram) (wp : CExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).signature → List ℕ)
  (Asel : SelAlg ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K))) {Z : Type} (O : Z → ℕ → Asel.Sel)
  (AL : Z → LiftSelAlg ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).letters readers
    ((routeTD X R).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms (Equiv.Perm (ClassVariant D DL DR C))
    ((routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s).moveSel readers hreaders))
  (Dz : Z → Prop) (VC : WordClasses (routeLifted (routeTD X R) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s) M)

set_option quotPrecheck false in
local notation "RX" => (routeDatumAt X R).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) rail table₀
set_option quotPrecheck false in
local notation "RCo" => couponOutLOf (RL) readers hreaders un hun I (kindCouponOut (RDat) hpos)

include hunlo in
/-- **The support of a cap of the walk at the datum of the route at a column is the union over the classes of the
tuples at which its selected input word carries the reached column into the class** (`routeCap_suppAt_iff` at the
twist of the copy reorders, the coupon outputs by kind and the genuine caps of the route): the twist, the coupon
outputs and the genuine caps of the letters satisfy their laws at the route. -/
theorem routeAtCap_suppAt_iff (hcons : ∀ n, s (n, false) = tablePerm D DL DR C X.fixed X.finite (n, false))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((RDat).readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c')
    (v : RowVisit (RDat₀).signature (Equiv.Perm (ClassVariant D DL DR C)) Z (fun z => (AL z).Sel) d)
    {w : ℕ × Bool} (hn : v.node = .cap w) {E : Σ u v, OExpr (RDat₀).signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars (RX) ws v.node = some (E, qs))
    (hy : ∀ z, Dz z → v.y z = [])
    (hlet : ∀ z, Dz z → TSel.letters ((AL z).den (v.σ z)) =
      (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map (routeDatumAt X R).lo)
    (hlab : ∀ z, Dz z → ∃ ℓ : Expr.Labels (RDat).Perms readers
        (wordCapAt (routeDatumAt X R).lo 𝐜 rail (portWordAt ws w)),
      (RDat).LiftConsistentNode laws (RL).dim (RL).σ ((RL).passage laws) (RMat) (routeTwist X R) RAct readers v.ρ
        (wordCapAt (routeDatumAt X R).lo 𝐜 rail (portWordAt ws w)) ℓ ∧
      Agrees code hrL (wordCapAt (routeDatumAt X R).lo 𝐜 rail (portWordAt ws w)) ℓ
        (wordCoords ws (RX) wp (.cap w)) (oracleTurns hr Asel (O z) v.node v.off))
    (hwp : railWord rail (portWordAt ws w) = false → wp (.cap w) =
      (readsSlots ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map (routeDatumAt X R).lo)).map (· + 1))
    (hsl : railWord rail (portWordAt ws w) = false → ∀ z, Dz z →
      (Asel.den (O z v.off)).map (fun x => x.2.val) = ((AL z).den (v.σ z)).map fun x => x.2.val)
    (hdiag : ∀ z, Dz z → TurnDiag (portWordAt ws w).length (TSel.pos ((AL z).den (v.σ z))))
    (hl : ∀ z, Dz z → ∀ x ∈ (RL).selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift (RL).σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map (routeDatumAt X R).lo) v.ρ),
        M.isLine x.1)
    (hcls : ∀ z, Dz z → ∀ c, (RL).Reached M v.ρ c → ∀ b,
      M.leftOf ((RL).selWord readers hreaders ((AL z).den (v.σ z))
        (leftLift (RL).σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map (routeDatumAt X R).lo) v.ρ))
          c = some b →
        (VC.classOf (leftLift (RL).σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map
          (routeDatumAt X R).lo) v.ρ) b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W (RL) readers hreaders (RMat) (routeTwist X R) RAct RCo hsize code hr hrL (RX) ws wp Asel
        O AL Dz col z ↔
      Dz z ∧ ∃ K : Fin VC.classes, (RL).Reached M v.ρ col ∧ Dz z ∧
        (M.leftOf ((RL).selWord readers hreaders ((AL z).den (v.σ z)) (leftLift (RL).σ E.1 v.ρ)) col).bind
          (VC.classOf (leftLift (RL).σ E.1 v.ρ)) = some K :=
  routeCap_suppAt_iff (routeTD X R) Rf Rc s (routeDatumAt X R) W readers hreaders (routeTwist X R) RAct RCo hsize
    code hr hrL rail table₀ ws wp Asel O AL Dz VC (routeTwist_laws X R) (routeTD_twistsLetters X R s hcons mate laws)
    (routeTD_twistsReaders X R s readers hreaders)
    (routeAt_couponLetters X R s readers hreaders un hun hunlo I hpos) (routeAt_capForced X R s mate laws)
    (routeAt_capUntwisted X R s mate) (routeAt_capMapRep X R s) mate (routeTD_rangeSection X R)
    (routeLetters X).conj_emb hpos hrow v hn hE hy hlet hlab hwp hsl hdiag hl hcls col z

include hunlo in
/-- **The support of a read cup of the walk at the datum of the route at a column is the union over the classes of the
tuples at which its selected output word carries the reached column into the class** (`routeCup_suppAt_iff` at the
twist of the copy reorders, the coupon outputs by kind and the genuine cups of the route). -/
theorem routeAtCup_suppAt_iff (inProgram outP : CExpr (RDat₀).signature → Equiv.Perm (ClassVariant D DL DR C))
    (HoutL : (z : Z) → CExpr (RDat₀).signature → List (Fin d) → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      (AL z).Sel → (AL z).Sel)
    (hcons : ∀ n, s (n, false) = tablePerm D DL DR C X.fixed X.finite (n, false))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((RDat).readerCount x)) (c : Fin M.blocks), ∃ c', 0 < M.mult x j c c')
    (v : RowVisit (RDat₀).signature (Equiv.Perm (ClassVariant D DL DR C)) Z (fun z => (AL z).Sel) d)
    {w : ℕ × Bool} (hn : v.node = .cup w) {E : Σ u v, OExpr (RDat₀).signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars (RX) ws v.node = some (E, qs))
    (hy : ∀ z, Dz z → v.y z = []) (hlet : ∀ z, Dz z → TSel.letters ((AL z).den (v.σ z)) = [])
    (hlab : ∀ z, Dz z → ∃ ℓ : Expr.Labels (RDat).Perms readers (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)),
      (RDat).LiftConsistentNode laws (RL).dim (RL).σ ((RL).passage laws) (RMat) (routeTwist X R) RAct readers v.ρ
        (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)) ℓ
        (wordCoords ws (RX) wp (.cup w)) (oracleTurns hr Asel (O z) v.node v.off))
    (hout : ∀ z, Dz z → ∀ ℓ : Expr.Labels (RDat).Perms readers (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)),
      (RDat).LiftConsistentNode laws (RL).dim (RL).σ ((RL).passage laws) (RMat) (routeTwist X R) RAct readers v.ρ
        (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)) ℓ →
      Agrees code hrL (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)) ℓ
        (wordCoords ws (RX) wp (.cup w)) (oracleTurns hr Asel (O z) v.node v.off) →
      (RL).outSelL readers hreaders RCo v.ρ (readCup (routeDatumAt X R).lo 𝐮 (portWordAt ws w)) ℓ [] =
        v.outSel readers code RAct inProgram outP ws AL HoutL z)
    (hdiag : ∀ z, Dz z → TurnDiag (portWordAt ws w).length (v.outSel readers code RAct inProgram outP ws AL HoutL z).pos)
    (hl : ∀ z, Dz z → ∀ x ∈ (RL).selWord readers hreaders (v.outSel readers code RAct inProgram outP ws AL HoutL z)
      (leftLift (RL).σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map (routeDatumAt X R).lo) v.ρ),
        M.isLine x.1)
    (hcls : ∀ z, Dz z → ∀ c, (RL).Reached M v.ρ c → ∀ b,
      M.leftOf ((RL).selWord readers hreaders (v.outSel readers code RAct inProgram outP ws AL HoutL z)
        (leftLift (RL).σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map (routeDatumAt X R).lo) v.ρ))
          c = some b →
        (VC.classOf (leftLift (RL).σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map
          (routeDatumAt X R).lo) v.ρ) b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W (RL) readers hreaders (RMat) (routeTwist X R) RAct RCo hsize code hr hrL (RX) ws wp Asel
        O AL Dz col z ↔
      Dz z ∧ ∃ K : Fin VC.classes, (RL).Reached M v.ρ col ∧ Dz z ∧
        (M.leftOf ((RL).selWord readers hreaders (v.outSel readers code RAct inProgram outP ws AL HoutL z)
          (leftLift (RL).σ E.2.1 v.ρ)) col).bind (VC.classOf (leftLift (RL).σ E.2.1 v.ρ)) = some K :=
  routeCup_suppAt_iff (routeTD X R) Rf Rc s (routeDatumAt X R) W readers hreaders (routeTwist X R) RAct RCo hsize
    code hr hrL rail table₀ ws wp Asel O AL Dz VC inProgram outP HoutL (routeTwist_laws X R)
    (routeTD_twistsLetters X R s hcons mate laws) (routeTD_twistsReaders X R s readers hreaders)
    (routeAt_couponLetters X R s readers hreaders un hun hunlo I hpos) (routeAt_cupForced X R s mate laws)
    (routeAt_cupUntwisted X R s mate) (routeAt_cupMapRep X R s) mate (routeTD_rangeSection X R)
    (routeLetters X).conj_emb hpos hrow v hn hE hy hlet hlab hout hdiag hl hcls col z

end Walk

end SymPlGH.Record.Direct
