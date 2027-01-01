module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Even.Direct.Route.RouteLabelledOp
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataOf
public import SymPlGH.Even.Direct.Route.RouteTDCouponsAt
/-!
# Moving a name commutes with the operation, at the typed datum of the route (Section 14.10, Lemma 14.54)

The same statements as at the expansion (`Section14MovingNamesExpansion`), at the typed datum of the route
(`routeTD`, with the untyped datum `routeDatumAt`, the twists `routeTwist`, the Morita lines `routeML`). At a cyclic
presentation of finite raw type the family of the labelled frame of the route has a common Mal'tsev operation
(`routeLabelledOp_exists`); `routeOp` is one, and at it:

* **(ML1)** `routeInv_preserved`, `routeInv_frameFor`: the set `Inv` of every closed text of the route is preserved,
  and the grouped frame printer, a polynomial-time program, prints a witness set of it; `routeRecord_support_subset`:
  the lifted record of the route vanishes outside `Inv`;
* **(ML2)–(ML5)** at every operation of the family, so at `routeOp` (`routeOp_family`): `route_ML2_permitted`,
  `route_ML2`, `route_ML2_inv`, `route_ML3`, `route_ML4`, `route_ML5`, and on `Inv` `routeInv_ML3`, `routeInv_ML4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐓𝐋𝐔" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "𝐡𝐫" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐫𝐝" => routeReaders X
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
local notation "𝐥𝐚𝐰𝐬₀" => (routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
  (routeLetters X).conj_emb

/-! ## The operation of the family -/

/-- **An operation preserving the supports of all members of the family of the labelled frame** of the expansion, on
the slot legs of width `q'`: the operation `φ` of finite type of Section 14.10, to which "preserved" refers. -/
def RouteFamilyOp {q' : ℕ} (hq : (routeTDatum X).slotWidth ≤ q') (op : Fin q' → Fin q' → Fin q' → Fin q') : Prop :=
  ∀ m (F : (Fin m → Fin q') → (routeLetters X).K.K),
    F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (routeTDatum X) hq (routeTD_laws X (routeTyping X))) (routeTwist X (routeTyping X))
      (𝔞)).functions m → PreservesRelation op (fun a => F a ≠ 0)

/-- The sort map of the copy permutation of a lift. -/
def routePi (t : Equiv.Perm (ClassVariant D DL DR C)) : Equiv.Perm (routeTDatum X).sorts :=
  Classical.choose ((routeSlotTwistR X).sort t)

theorem routePi_spec (t : Equiv.Perm (ClassVariant D DL DR C)) (x : Σ s, Fin ((routeTDatum X).slots s)) :
    (𝔱𝔰 t x).1 = routePi X t x.1 :=
  Classical.choose_spec ((routeSlotTwistR X).sort t) x

variable {X}
variable {q' : ℕ} (hq : (routeTDatum X).slotWidth ≤ q') {op : Fin q' → Fin q' → Fin q' → Fin q'}

/-! ## Lemma 14.53 at the expansion -/

/-- **The permitted lists of the expansion are preserved** (Lemma 14.53(a)): the slot blocks of the permitted lists of
every coupon at every class. -/
theorem routePermittedL_preserved (hop : RouteFamilyOp X hq op) (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons)
    (β : (𝐓𝐋).ExtClass (routeML X)) :
    PreservesRelation op (SlotBlockRel (routeTDatum X) hq
      ((𝐓𝐋).permitted (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β)) :=
  routePermitted_preserved (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) 𝐥𝐚𝐰𝐬₀ hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X)) (textLabelCode (routeTDatum X))
    (readerCount_le_textLabelCount (routeTDatum X)) hop k β

/-- **The graphs of the permitted lists of the expansion are preserved** (Lemma 14.53(b)): at every sort, the triples
of the slot block of a permitted list of a coupon at a class, a slot of the sort and its image under the stored list
with the twist of the coupon there. -/
theorem routeLActionGraph_preserved (hop : RouteFamilyOp X hq op) (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons)
    (β : (𝐓𝐋).ExtClass (routeML X)) (x : (routeTDatum X).sorts) :
    PreservesRelation op (ActionGraphRel (routeTDatum X) hq (𝔱𝔰)
      ((𝐓𝐋).permitted (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β)
      (nodeTwist (𝐓𝐋).σ (((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.input k) (((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.output k) β.lift) x) :=
  routeActionGraph_preserved_all (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) 𝐥𝐚𝐰𝐬₀ hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeLifted_dim_pos X) (routeSlotTwistR X) hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters) ((fun l a ha _ c => routeTD_total_old (routeML X) (routeML_isLine X) (routeML_col X) (routePerm X) l a ha _ c))
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X)) k β x

/-- **The slots of every sort of the expansion are preserved.** -/
theorem routeLSortSlots_preserved (hop : RouteFamilyOp X hq op) (x : (routeTDatum X).sorts) :
    PreservesRelation op (SortSlotsRel (routeTDatum X) hq x) :=
  routeReadSorts_preserved_all (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeLifted_dim_pos X) hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters) ((fun l a ha _ c => routeTD_total_old (routeML X) (routeML_isLine X) (routeML_col X) (routePerm X) l a ha _ c))
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X)) x

/-! ## (ML1): the set `Inv` of a closed text of the expansion -/

section Inv

attribute [local instance] Classical.propDecidable

variable (Xe : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature) (ws : WordProgram)
  {c : CExpr ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature} {e₀ : OExpr ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars Xe ws c = some (⟨[], [], e₀⟩, ps))

/-- The twist of an occurrence of the text. -/
abbrev routeOccTwist : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar e₀ (CExpr.selectOf Xe ws hE))) →
    Equiv.Perm (ClassVariant D DL DR C) :=
  occTwist (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (routeML X)

/-- **The set `Inv` of a closed text of the expansion** (Section 14.10, 'Permitted lists'): the tuples whose block at
every occurrence is the slot block of a permitted list of its coupon at the class of its node, moved by the twist of
the occurrence, and whose leg at every reader (a start) is a slot of the sort of its letter. -/
def routeInv (words : List GroupWordNode) :
    (Fin (∑ j, (𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q') → Prop :=
  (𝐓𝐋𝐔).TextDomain (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ (𝔱𝔰)
    (routeOccTwist Xe ws hE) (fun g => routePi X (routeOccTwist Xe ws hE g))
    (fun g y => routePi_spec X _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (occPermitted (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫))
    (fun _ => Finset.mem_univ _) words

/-- **(ML1), preservation: the set `Inv` is preserved** by every Mal'tsev operation preserving the supports of the
family of the labelled frame of the expansion. -/
theorem routeInv_preserved (hmal : IsMalTsev op) (hop : RouteFamilyOp X hq op) (words : List GroupWordNode) :
    PreservesRelation op (routeInv hq Xe ws hE words) := by
  unfold routeInv
  exact routeTextDomain_preserved (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) 𝐥𝐚𝐰𝐬₀ hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeLifted_dim_pos X) (routeSlotTwistR X) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters) ((fun l a ha _ c => routeTD_total_old (routeML X) (routeML_isLine X) (routeML_col X) (routePerm X) l a ha _ c))
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X)) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE _ _ _ words

instance routePrincipal : (routeTDatum X).PrincipalReaders :=
  EvenDatumCore.principalReaders (routeTD X (routeTyping X)) _ _

/-- **(ML1), the witness set: a polynomial-time program prints a witness set of `Inv`** from the tokens of the text and
its word program (the grouped frame printer of the domain of the text), for every Mal'tsev operation preserving the
supports of the family of the labelled frame of the expansion. -/
theorem routeInv_frameFor (letterP : SymPlGH.Complexity.Structured.Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = (Xe.letterOf x).val) (default : Fin q') (hmal : IsMalTsev op)
    (hop : RouteFamilyOp X hq op) (words : List GroupWordNode) :
    SymPlGH.Record.RecordFrameFor (routeInv hq Xe ws hE words)
      ((textFrameP (routeTD_laws X (routeTyping X)) (𝐓𝐋𝐔) (routeML X) Xe letterP letter_run hq
        (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) default op).run (c.tokens, ws)) := by
  unfold routeInv
  exact textFrameP_for (routeTD_laws X (routeTyping X)) (𝐓𝐋𝐔) (routeML X) Xe letterP letter_run hq
    (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) default op (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE
    (𝔱𝔰) _ _ _ _ words (routeTD_slotWidth_pos X (routeML X)) hmal
    (fun κ => routePermittedL_preserved hq hop κ.1 κ.2) (routeLSortSlots_preserved hq hop)

/-- **The table `F` vanishes outside `Inv`** (Section 14.10, 'Permitted lists'): a tuple of blocks at which the record
of the expansion on the variables of the text does not vanish lies in `Inv`. -/
theorem routeRecord_support_subset (words : List GroupWordNode)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q')
    (hz : blockRecord ((𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE))
      (fun j => (RecordCodeLegs.ofSlots (routeTDatum X) hq (routeTD_laws X (routeTyping X))).kindBlocks
        (textLabelCode (routeTDatum X)) ((𝐓𝐋𝐔).liftKindAt 1 e₀ (CExpr.selectOf Xe ws hE j)).kindIndex)
      (marginal (CExpr.selectOf Xe ws hE)
        (Expr.tupleRecord (textLabelCode (routeTDatum X)) (routeLiftRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
          (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (𝐫𝐝) (𝐡𝐫) 1 e₀))) z ≠ 0) :
    routeInv hq Xe ws hE words z := by
  unfold routeInv
  exact (𝐓𝐋𝐔).support_subset_textDomain (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ
    (𝔱𝔰) _ _ _ _ _ (fun _ => Finset.mem_univ _) words (textLabelCode (routeTDatum X))
    (routeReaders_le_textLabelCount X) _
    (fun ℓ hℓ f => permitted_occIdx_of_twRecord (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws)
      (fun c' _ _ hc => outPC_expandVars (𝐓𝐋𝐔) Xe ws c' hc) hE (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeTwist_laws X (routeTyping X))
      𝔥𝔗
      (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) ℓ hℓ f) z hz

/-- The layout of a closed text of the expansion, whose domain is `Inv`. -/
abbrev routeLayout (words : List GroupWordNode) :
    TwistLayout ((routeTDatum X).sortFrame hq Finset.univ)
      (∑ j, (𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) j) :=
  (𝐓𝐋𝐔).textLayout (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ (𝔱𝔰)
    (routeOccTwist Xe ws hE) (fun g => routePi X (routeOccTwist Xe ws hE g))
    (fun g y => routePi_spec X _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (occPermitted (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫))
    (fun _ => Finset.mem_univ _) words

/-- The slot operation of the frame of all sorts of the expansion. -/
theorem routeLTwistOperation (hmal : IsMalTsev op) (hop : RouteFamilyOp X hq op) :
    TwistOperation ((routeTDatum X).sortFrame hq Finset.univ) op :=
  routeSortFrame_twistOperation_all (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeLifted_dim_pos X) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters) ((fun l a ha _ c => routeTD_total_old (routeML X) (routeML_isLine X) (routeML_col X) (routePerm X) l a ha _ c))
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X))

set_option maxHeartbeats 1600000 in
/-- **The layout of the text is closed under the slot operation**: its allowed lists at an occurrence are the stored
lists of the permitted lists of its coupon at the class of its node, with the twist of the coupon there. -/
theorem routeLayout_closed (hmal : IsMalTsev op) (hop : RouteFamilyOp X hq op) (words : List GroupWordNode) :
    (routeLTwistOperation hq hmal hop).Closed (routeLayout hq Xe ws hE words) :=
  routeSortFrame_closed_all (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫) (routeML X) 𝐥𝐚𝐰𝐬₀ hq (routeTwist_laws X (routeTyping X))
    𝔥𝔗
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeLifted_dim_pos X) (routeSlotTwistR X) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters) ((fun l a ha _ c => routeTD_total_old (routeML X) (routeML_isLine X) (routeML_col X) (routePerm X) l a ha _ c))
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X)) _
    (fun o => (occCoupon (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE o,
      (𝐓𝐋𝐔).nodeClassAt (routeML X) e₀ (CExpr.selectOf Xe ws hE ((𝐓𝐋𝐔).occIdx e₀ (CExpr.selectOf Xe ws hE) o) : ℕ)))
    (fun _ => rfl)

/-- **(ML3) on `Inv`**: for a product `W` of the lists of the leaves and their inverses in a fixed order (a word of the
free group on the occurrences) and `s` the label at a start or a fixed number, the map `z ↦ W(z)(s(z))` on `Inv`
commutes with `φ`: its value at `φ(z₁, z₂, z₃)` is `φ` of its values at `z₁`, `z₂`, `z₃`. -/
theorem routeInv_ML3 (hmal : IsMalTsev op) (hop : RouteFamilyOp X hq op) (words : List GroupWordNode)
    (W : FreeGroup ℕ) (s : Fin (routeLayout hq Xe ws hE words).starts ⊕ ((routeTDatum X).sortFrame hq Finset.univ).Slot)
    (dflt : (s : Fin (routeLayout hq Xe ws hE words).starts) →
      Fin (((routeTDatum X).sortFrame hq Finset.univ).size ((routeLayout hq Xe ws hE words).code s)))
    {z₁ z₂ z₃ : Fin (∑ j, (𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q'}
    (h₁ : routeInv hq Xe ws hE words z₁) (h₂ : routeInv hq Xe ws hE words z₂) (h₃ : routeInv hq Xe ws hE words z₃) :
    (routeLayout hq Xe ws hE words).freeLabel W s dflt (TwistLayout.combineAt op z₁ z₂ z₃) =
      op ((routeLayout hq Xe ws hE words).freeLabel W s dflt z₁) ((routeLayout hq Xe ws hE words).freeLabel W s dflt z₂)
        ((routeLayout hq Xe ws hE words).freeLabel W s dflt z₃) := by
  have hr : ∀ z, routeInv hq Xe ws hE words z → ∃ lists pos, (routeLayout hq Xe ws hE words).Reads z lists pos :=
    fun z hz => by
      obtain ⟨lists, pos, h, -⟩ := hz.1
      exact ⟨lists, pos, h⟩
  exact TwistLayout.freeLabel_combine (routeLTwistOperation hq hmal hop) ((routeTDatum X).sortFrame_label_injective hq
    Finset.univ) (routeLayout_closed hq Xe ws hE hmal hop words) W s dflt (hr _ h₁) (hr _ h₂) (hr _ h₃)

/-- **(ML4) on `Inv`**: the bijection `a` of the global slots that a product `W` of the lists of the leaves and their
inverses takes at a point `z` of `Inv` (at the lists that `z` reads) commutes with `φ` on the slots of one code:
`a(φ(x₁, x₂, x₃)) = φ(a(x₁), a(x₂), a(x₃))`. -/
theorem routeInv_ML4 (hmal : IsMalTsev op) (hop : RouteFamilyOp X hq op) (words : List GroupWordNode)
    (W : FreeGroup ℕ)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (routeTD_laws X (routeTyping X)) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q'}
    (hz : routeInv hq Xe ws hE words z) :
    ∃ lists pos, (routeLayout hq Xe ws hE words).Reads z lists pos ∧
      ∀ x₁ x₂ x₃ x : ((routeTDatum X).sortFrame hq Finset.univ).Slot, x₁.1 = x.1 → x₂.1 = x.1 → x₃.1 = x.1 →
        ((routeTDatum X).sortFrame hq Finset.univ).label x =
          op (((routeTDatum X).sortFrame hq Finset.univ).label x₁)
            (((routeTDatum X).sortFrame hq Finset.univ).label x₂)
            (((routeTDatum X).sortFrame hq Finset.univ).label x₃) →
        ((routeTDatum X).sortFrame hq Finset.univ).label
            (FreeGroup.lift ((routeLayout hq Xe ws hE words).leafOf lists) W x) =
          op (((routeTDatum X).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((routeLayout hq Xe ws hE words).leafOf lists) W x₁))
            (((routeTDatum X).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((routeLayout hq Xe ws hE words).leafOf lists) W x₂))
            (((routeTDatum X).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((routeLayout hq Xe ws hE words).leafOf lists) W x₃)) := by
  obtain ⟨lists, pos, hR, -⟩ := hz.1
  have hinj := (routeTDatum X).sortFrame_label_injective hq Finset.univ
  have hT := routeLTwistOperation hq hmal hop
  obtain ⟨l, -, hq4⟩ := TwistLayout.reads_combine hT hinj (routeLayout_closed hq Xe ws hE hmal hop words) hR hR hR
  have hl : l = lists := by
    funext f
    have key := hq4 f.val
    obtain ⟨κ, -, -, -, -, hc⟩ := key
    refine Equiv.ext fun x => ?_
    have h1 := hc x x x x rfl rfl rfl (hmal.1 _ _).symm
    simp only [TwistLayout.quad, TwistLayout.leafOf, f.isLt, ↓reduceDIte] at h1
    rw [hmal.1] at h1
    exact hinj h1
  subst hl
  obtain ⟨_, _, _, _, _, hc⟩ := TwistLayout.freeValue_commutes hT hinj hq4 W
  exact ⟨l, pos, hR, hc⟩

end Inv

/-! ## (ML2)–(ML5) at the permitted lists of the expansion -/

section Lists

variable (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons) (β : (𝐓𝐋).ExtClass (routeML X))

/-- The permitted lists of a coupon at a class (Section 14.10, 'Permitted lists'). -/
abbrev routePermittedL : Set (routeTDatum X).Perms :=
  (𝐓𝐋).permitted (routeML X) (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝)
    ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β

/-- The twist of a coupon at a class. -/
abbrev routeCouponTwist : Equiv.Perm (ClassVariant D DL DR C) :=
  nodeTwist (𝐓𝐋).σ (((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.input k) (((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.output k) β.lift

/-- The action of a permitted list on the global slots: its stored list with the twist of the coupon. -/
abbrev routeMove (g : (routeTDatum X).Perms) : Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s)) :=
  twSlotList (𝔱𝔰) g (routeCouponTwist k β)

/-- The numbers of a wire: the slots of the sort `s`, as labels. -/
theorem route_WireRel_eq (s : (routeTDatum X).sorts) :
    WireRel (slotLabel (routeTDatum X) hq) (sortSlots (routeTDatum X) s) =
      SortSlotsRel (routeTDatum X) hq s := by
  funext t
  apply propext
  constructor
  · rintro ⟨⟨s', i⟩, hs, rfl⟩
    change s' = s at hs
    subst hs
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨s, i⟩, rfl, rfl⟩

/-- A permitted list moves the slots of `s` onto the slots of the image sort of the twist of the coupon. -/
theorem routeMove_mem_iff (s : (routeTDatum X).sorts) (g : (routeTDatum X).Perms)
    (x : Σ s, Fin ((routeTDatum X).slots s)) :
    routeMove k β g x ∈ sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s) ↔
      x ∈ sortSlots (routeTDatum X) s := by
  change (𝔱𝔰 (routeCouponTwist k β) x).1 = _ ↔ x.1 = s
  rw [routePi_spec]
  exact (routePi X _).injective.eq_iff

variable {hq} (hop : RouteFamilyOp X hq op)
include hop

/-- **(ML2), first assertion**: the place-by-place combination of three permitted lists of one leaf is a permitted
list. -/
theorem route_ML2_permitted {g₁ g₂ g₃ : (routeTDatum X).Perms} (h₁ : g₁ ∈ routePermittedL k β)
    (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β) :
    ∃ g ∈ routePermittedL k β, ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p) :=
  movingNames_M2_permitted (routePermittedL_preserved hq hop k β) h₁ h₂ h₃

/-- **(ML2), the identity**: for three numbers of one wire (slots of one sort), the combined permitted list carries
their combination to the combination of their images. -/
theorem route_ML2 (s : (routeTDatum X).sorts) {g₁ g₂ g₃ g : (routeTDatum X).Perms}
    (h₁ : g₁ ∈ routePermittedL k β) (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β)
    (hcomb : ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p))
    (i₁ i₂ i₃ i : Fin ((routeTDatum X).slots s))
    (hi : slotLabel (routeTDatum X) hq ⟨s, i⟩ = op (slotLabel (routeTDatum X) hq ⟨s, i₁⟩)
      (slotLabel (routeTDatum X) hq ⟨s, i₂⟩) (slotLabel (routeTDatum X) hq ⟨s, i₃⟩)) :
    slotLabel (routeTDatum X) hq (routeMove k β g ⟨s, i⟩) =
      op (slotLabel (routeTDatum X) hq (routeMove k β g₁ ⟨s, i₁⟩))
        (slotLabel (routeTDatum X) hq (routeMove k β g₂ ⟨s, i₂⟩))
        (slotLabel (routeTDatum X) hq (routeMove k β g₃ ⟨s, i₃⟩)) :=
  permitted_combine_slot (routeLActionGraph_preserved hq hop k β s) h₁ h₂ h₃ hcomb i₁ i₂ i₃ i hi

/-- **(ML2), for the inverses**: the inverse of the combined list carries the combination of three slots of the image
sort to the combination of their preimages. -/
theorem route_ML2_inv (s : (routeTDatum X).sorts) {g₁ g₂ g₃ g : (routeTDatum X).Perms}
    (h₁ : g₁ ∈ routePermittedL k β) (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β)
    (hcomb : ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p))
    {y₁ y₂ y₃ y : Σ s, Fin ((routeTDatum X).slots s)}
    (hy₁ : y₁ ∈ sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s))
    (hy₂ : y₂ ∈ sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s))
    (hy₃ : y₃ ∈ sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s))
    (hyc : slotLabel (routeTDatum X) hq y = op (slotLabel (routeTDatum X) hq y₁)
      (slotLabel (routeTDatum X) hq y₂) (slotLabel (routeTDatum X) hq y₃)) :
    slotLabel (routeTDatum X) hq ((routeMove k β g).symm y) =
      op (slotLabel (routeTDatum X) hq ((routeMove k β g₁).symm y₁))
        (slotLabel (routeTDatum X) hq ((routeMove k β g₂).symm y₂))
        (slotLabel (routeTDatum X) hq ((routeMove k β g₃).symm y₃)) := by
  have hΓ := routeLActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := routeLSortSlots_preserved hq hop s
  rw [← route_WireRel_eq] at hW
  exact movingNames_M2_inv ((routeTDatum X).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => routeMove_mem_iff k β s g' x) h₁ h₂ h₃ hcomb hy₁ hy₂ hy₃ hyc

/-- **(ML4), one list**: a permitted list commutes with `φ` on the slots of one sort, onto the slots of the image
sort. -/
theorem route_ML4_list (hmal : IsMalTsev op) (s : (routeTDatum X).sorts) {g : (routeTDatum X).Perms}
    (hg : g ∈ routePermittedL k β) :
    MovesWire op (slotLabel (routeTDatum X) hq) (sortSlots (routeTDatum X) s)
      (sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s))
      (routeMove k β g) (routeMove k β g) (routeMove k β g) (routeMove k β g) := by
  have hΓ := routeLActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  exact movingNames_M4_list hmal ((routeTDatum X).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ
    (fun g' _ x => routeMove_mem_iff k β s g' x) hg

/-- **(ML4), the inverse of one list**: the inverse of a permitted list commutes with `φ` on the slots of the image
sort. -/
theorem route_ML4_inv (hmal : IsMalTsev op) (s : (routeTDatum X).sorts) {g : (routeTDatum X).Perms}
    (hg : g ∈ routePermittedL k β) :
    MovesWire op (slotLabel (routeTDatum X) hq)
      (sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s)) (sortSlots (routeTDatum X) s)
      (routeMove k β g).symm (routeMove k β g).symm (routeMove k β g).symm (routeMove k β g).symm := by
  have hΓ := routeLActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := routeLSortSlots_preserved hq hop s
  rw [← route_WireRel_eq] at hW
  exact movingNames_M4_inv hmal ((routeTDatum X).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => routeMove_mem_iff k β s g' x) hg

/-- **(ML2) as a move**: three permitted lists of one leaf and their combination move the slots of a sort onto the
slots of the image sort compatibly with `φ`. -/
theorem route_ML2_move (s : (routeTDatum X).sorts) {g₁ g₂ g₃ g : (routeTDatum X).Perms}
    (h₁ : g₁ ∈ routePermittedL k β) (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β)
    (hg : g ∈ routePermittedL k β)
    (hcomb : ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (routeTDatum X) hq) (sortSlots (routeTDatum X) s)
      (sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s))
      (routeMove k β g₁) (routeMove k β g₂) (routeMove k β g₃) (routeMove k β g) := by
  have hΓ := routeLActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  exact movesWire_list ((routeTDatum X).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ
    (fun g' _ x => routeMove_mem_iff k β s g' x) h₁ h₂ h₃ hg hcomb

/-- **(ML2) for the inverses, as a move.** -/
theorem route_ML2_move_inv (s : (routeTDatum X).sorts) {g₁ g₂ g₃ g : (routeTDatum X).Perms}
    (h₁ : g₁ ∈ routePermittedL k β) (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β)
    (hg : g ∈ routePermittedL k β)
    (hcomb : ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (routeTDatum X) hq)
      (sortSlots (routeTDatum X) (routePi X (routeCouponTwist k β) s)) (sortSlots (routeTDatum X) s)
      (routeMove k β g₁).symm (routeMove k β g₂).symm (routeMove k β g₃).symm (routeMove k β g).symm := by
  have hΓ := routeLActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := routeLSortSlots_preserved hq hop s
  rw [← route_WireRel_eq] at hW
  exact movesWire_inv ((routeTDatum X).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => routeMove_mem_iff k β s g' x) h₁ h₂ h₃ hg hcomb

/-- **(ML5)**: two permitted lists of one leaf that agree at one slot of a sort agree at every slot of that sort. -/
theorem route_ML5 (hmal : IsMalTsev op) (s : (routeTDatum X).sorts) {g h : (routeTDatum X).Perms}
    (hg : g ∈ routePermittedL k β) (hh : h ∈ routePermittedL k β) (a : Fin ((routeTDatum X).slots s))
    (hagree : routeMove k β g ⟨s, a⟩ = routeMove k β h ⟨s, a⟩) (b : Fin ((routeTDatum X).slots s)) :
    routeMove k β g ⟨s, b⟩ = routeMove k β h ⟨s, b⟩ :=
  permitted_eq_on_sort hmal (routeLActionGraph_preserved hq hop k β s) hg hh a hagree b

end Lists

/-! ## (ML3), (ML4): products of permitted lists and their inverses -/

section Products

/-- A factor of a product: a permitted list of a coupon at a class, or its inverse, acting on the global slots. -/
def routeFactor (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons) (β : (𝐓𝐋).ExtClass (routeML X)) (inv : Bool)
    (g : (routeTDatum X).Perms) : (Σ s, Fin ((routeTDatum X).slots s)) → Σ s, Fin ((routeTDatum X).slots s) :=
  if inv then (routeMove k β g).symm else routeMove k β g

/-- The sort to which a factor carries the slots of `s`; it depends on the product alone, not on the lists. -/
def routeFactorSort (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons) (β : (𝐓𝐋).ExtClass (routeML X)) (inv : Bool)
    (s : (routeTDatum X).sorts) : (routeTDatum X).sorts :=
  if inv then (routePi X (routeCouponTwist k β)).symm s else routePi X (routeCouponTwist k β) s

variable {hq} (hop : RouteFamilyOp X hq op)
include hop

/-- **One factor of a product moves its sort compatibly with `φ`**: the factor at three points and at their
combination, the lists at the combination being the combined lists (ML2). -/
theorem routeFactor_moves (k : Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons) (β : (𝐓𝐋).ExtClass (routeML X))
    (inv : Bool) (s : (routeTDatum X).sorts) {g₁ g₂ g₃ g : (routeTDatum X).Perms}
    (h₁ : g₁ ∈ routePermittedL k β) (h₂ : g₂ ∈ routePermittedL k β) (h₃ : g₃ ∈ routePermittedL k β)
    (hg : g ∈ routePermittedL k β)
    (hcomb : ∀ p, (routeTDatum X).slotBlock hq g p =
      op ((routeTDatum X).slotBlock hq g₁ p) ((routeTDatum X).slotBlock hq g₂ p)
        ((routeTDatum X).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (routeTDatum X) hq) (sortSlots (routeTDatum X) s)
      (sortSlots (routeTDatum X) (routeFactorSort k β inv s))
      (routeFactor k β inv g₁) (routeFactor k β inv g₂) (routeFactor k β inv g₃) (routeFactor k β inv g) := by
  cases inv
  · exact route_ML2_move k β hop s h₁ h₂ h₃ hg hcomb
  · have key := route_ML2_move_inv k β hop ((routePi X (routeCouponTwist k β)).symm s) h₁ h₂ h₃ hg hcomb
    rw [Equiv.apply_symm_apply] at key
    exact key

/-- **(ML3)**: a product of permitted lists of leaves and of their inverses, in a fixed order, read value by value,
commutes with `φ`. The factor `j` is a list of the coupon `k j` at the class `β j` (its inverse when `inv j`); the
sorts `w` through which the product passes are fixed by the product alone. At three points, whose lists at the
leaves are `g₁`, `g₂`, `g₃`, and at their combination, whose lists are the combined lists `g` (ML2), the four values of
the product move the slots of `w 0` onto the slots of the last sort, and the value at the combination of three slots is
the combination of the three values. A start is a slot of `w 0`; a fixed number is the case of three equal slots. -/
theorem route_ML3 (r : ℕ) (k : Fin r → Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons)
    (β : ∀ j, (𝐓𝐋).ExtClass (routeML X)) (inv : Fin r → Bool) (w : Fin (r + 1) → (routeTDatum X).sorts)
    (hw : ∀ j, w j.succ = routeFactorSort (k j) (β j) (inv j) (w j.castSucc))
    (g₁ g₂ g₃ g : Fin r → (routeTDatum X).Perms) (h₁ : ∀ j, g₁ j ∈ routePermittedL (k j) (β j))
    (h₂ : ∀ j, g₂ j ∈ routePermittedL (k j) (β j)) (h₃ : ∀ j, g₃ j ∈ routePermittedL (k j) (β j))
    (hg : ∀ j, g j ∈ routePermittedL (k j) (β j))
    (hcomb : ∀ j p, (routeTDatum X).slotBlock hq (g j) p =
      op ((routeTDatum X).slotBlock hq (g₁ j) p) ((routeTDatum X).slotBlock hq (g₂ j) p)
        ((routeTDatum X).slotBlock hq (g₃ j) p))
    {x₁ x₂ x₃ x : Σ s, Fin ((routeTDatum X).slots s)} (hx₁ : x₁.1 = w 0) (hx₂ : x₂.1 = w 0) (hx₃ : x₃.1 = w 0)
    (hx : x.1 = w 0)
    (e : slotLabel (routeTDatum X) hq x = op (slotLabel (routeTDatum X) hq x₁)
      (slotLabel (routeTDatum X) hq x₂) (slotLabel (routeTDatum X) hq x₃)) :
    (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x).1 = w (Fin.last r) ∧
    slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x) =
      op (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g₁ j)) x₁))
        (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g₂ j)) x₂))
        (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g₃ j)) x₃)) := by
  have hm := MovesWire.chain (op := op) (enc := slotLabel (routeTDatum X) hq) r
    (fun j => sortSlots (routeTDatum X) (w j)) _ _ _ _ (fun j => by
      have := routeFactor_moves hop (k j) (β j) (inv j) (w j.castSucc) (h₁ j) (h₂ j) (h₃ j) (hg j) (hcomb j)
      rw [← hw j] at this
      exact this)
  exact ⟨hm.maps x hx, movingNames_M3 hm hx₁ hx₂ hx₃ hx e⟩

/-- **(ML4)**: every product of permitted lists of leaves and of their inverses, in a fixed order, commutes with `φ`
on the slots of one sort: `a(φ(x₁, x₂, x₃)) = φ(a(x₁), a(x₂), a(x₃))`. -/
theorem route_ML4 (hmal : IsMalTsev op) (r : ℕ) (k : Fin r → Fin ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature.coupons)
    (β : ∀ j, (𝐓𝐋).ExtClass (routeML X)) (inv : Fin r → Bool) (w : Fin (r + 1) → (routeTDatum X).sorts)
    (hw : ∀ j, w j.succ = routeFactorSort (k j) (β j) (inv j) (w j.castSucc))
    (g : Fin r → (routeTDatum X).Perms) (hg : ∀ j, g j ∈ routePermittedL (k j) (β j))
    {x₁ x₂ x₃ x : Σ s, Fin ((routeTDatum X).slots s)} (hx₁ : x₁.1 = w 0) (hx₂ : x₂.1 = w 0) (hx₃ : x₃.1 = w 0)
    (hx : x.1 = w 0)
    (e : slotLabel (routeTDatum X) hq x = op (slotLabel (routeTDatum X) hq x₁)
      (slotLabel (routeTDatum X) hq x₂) (slotLabel (routeTDatum X) hq x₃)) :
    slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x) =
      op (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x₁))
        (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x₂))
        (slotLabel (routeTDatum X) hq (chain r (fun j => routeFactor (k j) (β j) (inv j) (g j)) x₃)) :=
  (route_ML3 hop r k β inv w hw g g g g hg hg hg hg
    (fun j p => (malTsev_idem hmal ((routeTDatum X).slotBlock hq (g j) p)).symm) hx₁ hx₂ hx₃ hx e).2

end Products

/-! ## The operation of the route -/

section Op

variable (X)

variable (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

/-- **The operation `φ` of the route** (Section 14.10, 'Permitted lists'; Lemma 12.1(b) at the family of Lemma 14.35):
a Mal'tsev operation preserving the supports of all members of the family of the labelled frame of the route, at a
cyclic presentation of finite raw type. -/
def routeOp : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth :=
  Classical.choose (routeLabelledOp_exists X Cp finite (routeTD_couponsMem X (routeTyping X)) (routeML X)
    (routeML_isLine X) (routeML_col X) (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)))

theorem routeOp_spec : IsMalTsev (routeOp X Cp finite) ∧ RouteFamilyOp X (le_refl _) (routeOp X Cp finite) := by
  obtain ⟨_, hmal, hfam⟩ := Classical.choose_spec (routeLabelledOp_exists X Cp finite
    (routeTD_couponsMem X (routeTyping X)) (routeML X) (routeML_isLine X) (routeML_col X)
    (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)))
  exact ⟨hmal, hfam⟩

theorem routeOp_malTsev : IsMalTsev (routeOp X Cp finite) := (routeOp_spec X Cp finite).1

theorem routeOp_family : RouteFamilyOp X (le_refl _) (routeOp X Cp finite) := (routeOp_spec X Cp finite).2

/-- **Lemma 14.54 (ML1) at the route**, at the operation of the route: for every closed text of the route, the set
`Inv` is preserved, the grouped frame printer, a polynomial-time program on the tokens of the text and its word
program, prints a witness set of it, and the lifted record of the route vanishes outside it. -/
theorem lemma_14_54_route_ML1 (Xe : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature)
    (ws : WordProgram) {c : CExpr ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature}
    {e₀ : OExpr ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Xe ws c = some (⟨[], [], e₀⟩, ps))
    (letterP : SymPlGH.Complexity.Structured.Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = (Xe.letterOf x).val) (words : List GroupWordNode) :
    PreservesRelation (routeOp X Cp finite) (routeInv (le_refl _) Xe ws hE words) ∧
    SymPlGH.Record.RecordFrameFor (routeInv (le_refl _) Xe ws hE words)
      ((textFrameP (routeTD_laws X (routeTyping X)) (𝐓𝐋𝐔) (routeML X) Xe letterP letter_run (le_refl _)
        (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (𝐫𝐝) (𝐡𝐫)
        ⟨0, routeTD_slotWidth_pos X (routeML X)⟩ (routeOp X Cp finite)).run (c.tokens, ws)) :=
  ⟨routeInv_preserved (le_refl _) Xe ws hE (routeOp_malTsev X Cp finite) (routeOp_family X Cp finite) words,
    routeInv_frameFor (le_refl _) Xe ws hE letterP letter_run _ (routeOp_malTsev X Cp finite)
      (routeOp_family X Cp finite) words⟩

end Op

end SymPlGH.Paper.MovingNames
