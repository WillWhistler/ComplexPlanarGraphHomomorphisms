module

public import SymPlGH.Paper.Section14PermittedListsPrinted
public import SymPlGH.Even.Direct.Route.RoutePermitted
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields

/-!
# Lemma 14.53 in full, at the route

Lemma 14.53 states for a leaf `Λ`: (a) the set `𝒮_Λ` of its permitted lists, each written as the tuple of its values,
is the support of the table of a diagram of the scheme of the family; (b) for every wire of the family so is the set
of the triples `(g, x, g(x))`; both are therefore preserved.

At the route the diagram of (a) is the test of the permitted lists (`LoopCaps.permTestE`): the bent coupon glued to
its mirror and enclosed in the loops of a word reaching the class, built from the genuine cups and caps of the route
(`routeLoopCaps`) and its mirror coupons (`routeMirrors`), over the signature with mirrors in which the coupon is kept
(`RecordDatum.embedIdx`). The diagram of (b) is the test of the graph (`LoopCaps.agTestE`), probed by a label wire of
the family, an old letter of the route (its typed letter is a line at every lift). For both, the record of the diagram
is zero or a member of the family of the labelled frame (`liftRecordMem`), its support read at the coupon (and at the
two ends of the wire) is the set of (a) (of (b)), and both sets are preserved
(`routeTD_permitted_and_actionGraph_preserved_printed`).

* `routeTD_permitted_support`: **(a)** the record of the test of the permitted lists is in the family, and its
  support is `𝒮_Λ`;
* `routeTD_actionGraph_support`: **(b)** for every label wire, the record of the test of the graph is in the family,
  and its support is the set of the triples `(g, x, g(x))`;
* `lemma_14_53_printed`: **Lemma 14.53** as printed: (a), (b) and the preservation of both.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PermittedSupports

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝔗" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The signature of the untyped datum of the route. -/
local notation "𝔖" => routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The signature with mirrors of the untyped datum of the route. -/
local notation "𝔖ₘ" => routeSignatureM (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The matrices of the coupons of the route. -/
local notation "𝔪" => routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The matrices of the coupons of the route with mirrors. -/
local notation "𝔪ₘ" => routeMatM (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The genuine cups and caps of the route, the kit of the loop transport. -/
local notation "𝔎" => routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))

set_option hygiene false in
/-- The mirror coupons of the route. -/
local notation "𝔐" => routeMirrors (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (route_laws₀ X)

set_option hygiene false in
/-- Every expression over the signature with mirrors has mirrors. -/
local notation "𝔤" => routeMirrors_good (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)) (route_laws₀ X)

set_option hygiene false in
/-- The readers of the typed letters at every lift. -/
local notation "𝔥" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-- **Lemma 14.53 (a) at the route: the permitted lists are the support of the table of a diagram of the scheme.**
For every coupon `k` and class `β`, every word `w` bending the coupon and every word `W` reaching the class, the
record of the test of the permitted lists (the bent coupon glued to its mirror in the loops of `W`) is zero or a
member of the family of the labelled frame, and a list is permitted exactly when it is the list at the coupon of a
labelling of the test with a nonzero record. -/
theorem routeTD_permitted_support
    (k : Fin (𝔖).coupons) (β : (𝔗).ExtClass (routeML X)) (w : List (Fin (2 * (routeKeyData X
      (routeTyping X)).names.length)))
    (hw : dualRev (𝔎).dual w = (𝔖ₘ).input ((𝔘).embedIdx k))
    (W : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root 𝔗 (routeML X)) =
      LiftedLetters.ExtClass.word ((𝔖ₘ).input ((𝔘).embedIdx k)) β) :
    LiftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeTD_laws X (routeTyping X))
        (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
        (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝔥
        (textLabelCode (routeTDatum X))
        ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
        ((𝔎).permTestMask 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) ∧
    ∀ g : (routeTDatum X).Perms,
      g ∈ (𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
          ((𝔗).liftedReader (routeReaders X) 𝔥) k β ↔
        ∃ ℓ : Expr.Labels (routeTDatum X).Perms (routeReaders X)
            ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W),
          Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
              ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) ℓ
              ((𝔎).permTestCoord 𝔐 ((𝔘).embedIdx k) w hw
                (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) =
            textLabelCode (routeTDatum X) g ∧
          twRecord (routeTDatum X) (routeTD_laws X (routeTyping X)) 𝔗 𝔪ₘ (routeTwist X (routeTyping X))
              (routeReaders X) ((𝔗).liftedReader (routeReaders X) 𝔥)
              ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
              (Expr.twInvAt (𝔗).σ 𝔞 1
                ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
                ((𝔎).permTestMask 𝔐 ((𝔘).embedIdx k) w hw
                  (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) ℓ) ≠ 0 := by
  refine ⟨liftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
    (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
    (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeTwist_laws X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (routeReaders X) 𝔥 (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)) _ _, ?_⟩
  intro g
  rw [← routePermitted_embedIdx (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (routeReaders X) 𝔥 (routeML X) k β]
  exact permitted_iff_permTest (𝔎) 𝔐 (routeML X) (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
    (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
    ((𝔘).embedIdx k) w hw _ β W hW g

/-- **Lemma 14.53 (b) at the route: the graphs of the permitted lists are supports of tables of diagrams of the
scheme.** For every label wire `a` of the family (an old letter of the route), every coupon `k` and class `β`, every
word `w` bending the coupon, every word `Xw` of strands beside the wire and every word `W` reaching the class, the
record of the test of the graph is zero or a member of the family of the labelled frame, and a list `g` and numbers
`i` (below the coupon) and `j` (beside it) of the wire are the codes of a labelling of the test with a nonzero record
exactly when `g` is permitted and `j = g(i)`, the image of `i` under `g` read at the lift of the wire. -/
theorem routeTD_actionGraph_support
    (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
    (ha : (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (k : Fin (𝔖).coupons) (β : (𝔗).ExtClass (routeML X))
    (w : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
    (hw : dualRev (𝔎).dual w = (𝔖ₘ).input ((𝔘).embedIdx k))
    (Xw W : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root 𝔗 (routeML X)) =
      LiftedLetters.ExtClass.word ((𝔖ₘ).input ((𝔘).embedIdx k)) β) :
    LiftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (routeTD_laws X (routeTyping X))
        (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
        (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝔥
        (textLabelCode (routeTDatum X))
        ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
        ((𝔎).agTestMask 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ∧
    ∀ (g : (routeTDatum X).Perms) (i j : Fin (routeReaders X a)),
      (∃ ℓ : Expr.Labels (routeTDatum X).Perms (routeReaders X)
          ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W),
        Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
            ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
            ((𝔎).agCoordK 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) =
          textLabelCode (routeTDatum X) g ∧
        (Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
            ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
            ((𝔎).agCoordR₁ 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)).val =
          i.val ∧
        (Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
            ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
            ((𝔎).agCoordR₂ 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)).val =
          j.val ∧
        twRecord (routeTDatum X) (routeTD_laws X (routeTyping X)) 𝔗 𝔪ₘ (routeTwist X (routeTyping X))
            (routeReaders X) ((𝔗).liftedReader (routeReaders X) 𝔥)
            ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
            (Expr.twInvAt (𝔗).σ 𝔞 1
              ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
              ((𝔎).agTestMask 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ) ≠
          0) ↔
      g ∈ (𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
          ((𝔗).liftedReader (routeReaders X) 𝔥) k β ∧
        j = (𝔗).moveReader 𝔥 g (leftLift (𝔗).σ [a]
          (leftLift (𝔗).σ (Xw ++ ((𝔖).output k ++ w)) (leftLift (𝔗).σ W 1))) a i := by
  refine ⟨liftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
    (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
    (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeTwist_laws X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    (routeReaders X) 𝔥 (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)) _ _, ?_⟩
  intro g i j
  have key := routeTD_actionGraph_iff_agTest_labelWire (𝔎) 𝔐 (routeML X) (routeML_isLine X) (routeML_col X)
    (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
    (routeSlotTwistR X).twists_readers (routeLifted_dim_pos X) a ha ((𝔘).embedIdx k) w hw Xw
    (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) β W hW g i j
  rw [routePermitted_embedIdx (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (routeReaders X) 𝔥 (routeML X) k β] at key
  refine key.trans (and_congr Iff.rfl ?_)
  rw [(𝔘).output_embedIdx k]
  rfl

/-- **Lemma 14.53 (Step: the permitted lists and their graphs are supports)**, at the route, under the one printed
hypothesis that the operation preserves the supports of the members of the family of the labelled frame:

* **(a)** for every coupon `k` and class `β`, the set `𝒮_Λ` of the permitted lists, each list written as the tuple of
  its values, is the support of the table of a diagram of the scheme: for every word `w` bending the coupon and every
  word `W` reaching the class, the record of the test of the permitted lists is zero or a member of the family, and a
  list is permitted exactly when it is the list at the coupon of a labelling of the test with a nonzero record;
* **(b)** for every wire `a` of the family (an old letter of the route), so is the set of the triples `(g, i, g(i))`
  with `g` permitted and `i` a number of the wire: the record of the test of the graph is zero or a member of the
  family, and `g`, `i`, `j` are the codes of a labelling with a nonzero record exactly when `g` is permitted and
  `j = g(i)`;
* **both are therefore preserved**: the slot blocks of `𝒮_Λ`, and its action graph at every sort. -/
theorem lemma_14_53_printed
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    (hop : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
        (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (𝔖).coupons) (β : (𝔗).ExtClass (routeML X)) :
    -- (a): `𝒮_Λ` is the support of the table of a diagram of the scheme
    (∀ (w : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
      (hw : dualRev (𝔎).dual w = (𝔖ₘ).input ((𝔘).embedIdx k))
      (W : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
      (_ : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root 𝔗 (routeML X)) =
        LiftedLetters.ExtClass.word ((𝔖ₘ).input ((𝔘).embedIdx k)) β),
      LiftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
          (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
          (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝔥
          (textLabelCode (routeTDatum X))
          ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
          ((𝔎).permTestMask 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) ∧
      ∀ g : (routeTDatum X).Perms,
        g ∈ (𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
            ((𝔗).liftedReader (routeReaders X) 𝔥) k β ↔
          ∃ ℓ : Expr.Labels (routeTDatum X).Perms (routeReaders X)
              ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W),
            Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
                ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
                ℓ ((𝔎).permTestCoord 𝔐 ((𝔘).embedIdx k) w hw
                  (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) =
              textLabelCode (routeTDatum X) g ∧
            twRecord (routeTDatum X) (routeTD_laws X (routeTyping X)) 𝔗 𝔪ₘ
                (routeTwist X (routeTyping X)) (routeReaders X) ((𝔗).liftedReader (routeReaders X) 𝔥)
                ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
                (Expr.twInvAt (𝔗).σ 𝔞 1
                  ((𝔎).permTestE 𝔐 ((𝔘).embedIdx k) w hw
                    (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W)
                  ((𝔎).permTestMask 𝔐 ((𝔘).embedIdx k) w hw
                    (𝔤 (Expr.bentE (𝔎).dual (𝔎).cupE ((𝔘).embedIdx k) w hw)) W) ℓ) ≠ 0) ∧
    -- (b): for every wire of the family, the triples `(g, i, g(i))` are the support of the table of a diagram
    (∀ (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
      (_ : (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
      (w : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
      (hw : dualRev (𝔎).dual w = (𝔖ₘ).input ((𝔘).embedIdx k))
      (Xw W : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
      (_ : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root 𝔗 (routeML X)) =
        LiftedLetters.ExtClass.word ((𝔖ₘ).input ((𝔘).embedIdx k)) β),
      LiftRecordMem (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
          (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
          (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 𝔥
          (textLabelCode (routeTDatum X))
          ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
          ((𝔎).agTestMask 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ∧
      ∀ (g : (routeTDatum X).Perms) (i j : Fin (routeReaders X a)),
        (∃ ℓ : Expr.Labels (routeTDatum X).Perms (routeReaders X)
            ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W),
          Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
              ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
              ((𝔎).agCoordK 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) =
            textLabelCode (routeTDatum X) g ∧
          (Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
              ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
              ((𝔎).agCoordR₁ 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)).val =
            i.val ∧
          (Expr.codeTuple (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
              ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W) ℓ
              ((𝔎).agCoordR₂ 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)).val =
            j.val ∧
          twRecord (routeTDatum X) (routeTD_laws X (routeTyping X)) 𝔗 𝔪ₘ
              (routeTwist X (routeTyping X)) (routeReaders X) ((𝔗).liftedReader (routeReaders X) 𝔥)
              ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
              (Expr.twInvAt (𝔗).σ 𝔞 1
                ((𝔎).agTestE 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
                ((𝔎).agTestMask 𝔐 a ((𝔘).embedIdx k) w hw Xw (𝔤 ((𝔎).agState a ((𝔘).embedIdx k) w hw Xw)) W)
                ℓ) ≠ 0) ↔
        g ∈ (𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
            ((𝔗).liftedReader (routeReaders X) 𝔥) k β ∧
          j = (𝔗).moveReader 𝔥 g (leftLift (𝔗).σ [a]
            (leftLift (𝔗).σ (Xw ++ ((𝔖).output k ++ w)) (leftLift (𝔗).σ W 1))) a i) ∧
    -- both are therefore preserved
    PreservesRelation op (SlotBlockRel (routeTDatum X) (le_refl _)
      ((𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
        ((𝔗).liftedReader (routeReaders X) 𝔥) k β)) ∧
    ∀ x : (routeTDatum X).sorts,
      PreservesRelation op (ActionGraphRel (routeTDatum X) (le_refl _)
        (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        ((𝔗).permitted (routeML X) 𝔪 (routeTwist X (routeTyping X)) (routeReaders X)
          ((𝔗).liftedReader (routeReaders X) 𝔥) k β)
        (nodeTwist (𝔗).σ ((𝔖).input k) ((𝔖).output k) β.lift) x) :=
  ⟨fun w hw W hW => routeTD_permitted_support X k β w hw W hW,
    fun a ha w hw Xw W hW => routeTD_actionGraph_support X a ha k β w hw Xw W hW,
    (routeTD_permitted_and_actionGraph_preserved_printed X hop k β).1,
    (routeTD_permitted_and_actionGraph_preserved_printed X hop k β).2⟩

end SymPlGH.Paper.PermittedSupports
