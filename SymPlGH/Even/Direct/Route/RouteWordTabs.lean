module

public import SymPlGH.Even.Direct.WordTabRel
public import SymPlGH.Even.Direct.TupleCodesP
public import SymPlGH.Even.Direct.DatumLetterP
public import SymPlGH.Even.Direct.Route.RouteOccClosure
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.Route.RouteSlotTwist
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteVisibleClasses
public import SymPlGH.Even.Direct.Route.RouteTDPrograms
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteLetterSorts
public import SymPlGH.Even.Direct.Route.RouteSortFrame
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.Route.RouteDatumRange
public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.Even.EvenTableVariants
public import SymPlGH.Evaluation.Odd.Record.WordClassesRestrict
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The segment of the word tables at the route

Lemma 14.36 (the word tables of the typed program, keyed by the members of
the subgroup of the text), read at the datum of the typed names of the route (Lemmas 14.24, 14.35 and 14.37), with the
quotient lemma of Section 12.

The objects are those of the route: the lifted letters of the route on the letters of its untyped datum, the copy
reorders and their slot twist read with the readers of the untyped letters (`routeSlotTwistR`), the visible classes of
the reached pairs (`routeWordClasses`), the expansion of the texts of the route, and at a context the compressed
expression and the word program of its state, its start marks, its shared group words and its decorated program.

* `routeWordTabSegment`, `routeWordTabSegment_congruent`: **the segment of the labels of the word tables at the
  route**, its query read by the programs of the datum letters, of the start numbers and of the values of the group
  words, and its labels are label congruences on the domain;
* `routeWordTabs_denotesAt_pre`, `routeWordTabs_rel_tab`, `routeWordTabs_rel_preserved`: **the definitions of the word
  tables at the route denote the relations of the fold, the relation at a key is its table, and the relations are
  preserved**;
* `routeWordTabDefsP`, `routeWordTabDefsP_run`: **the definitions of the word tables at the route as a program**, the
  stored pairs of the occurrences generating the subgroup of the text (`routeOccData_closure`);
* `routeWordClassTestR`: the class condition on the lifted words of line letters from a reached block, read on the
  visible classes of the reached pairs (`routeWordClassTest_preserved`, `restrict_bind_eq_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## A slot twist read with other counts of readers -/

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **A slot twist is one at every count of the readers of the lifted letters.** -/
theorem slotTwist_of_readers {readers readers' : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
    (hreaders' : ∀ l a, R.readerCount (T.lo l a) = readers' a) (hτ : SlotTwist T A act readers hreaders τ) :
    SlotTwist T A act readers' hreaders' τ := by
  obtain rfl : readers = readers' := funext fun a => (hreaders 1 a).symm.trans (hreaders' 1 a)
  exact hτ

end Readers

/-! ## The classes of the reached pairs on the codes of the positions -/

section Restrict

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {p : H → Fin M.blocks → Prop}
  (hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c')
  (hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
    ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d)

/-- **A block satisfying the predicate is in a restricted class exactly when it is in the class of its
representative**, re-numbered. -/
theorem restrict_bind_eq_some {o : Option (Fin M.blocks)} {l : H} (ho : ∀ d, o = some d → p l d)
    (K : Fin (VC.restrict hconst hclosed).classes) :
    o.bind ((VC.restrict hconst hclosed).classOf l) = some K ↔
      o.bind (VC.classOf l) = some ((WordClasses.restrictIdx VC p).symm K).1 := by
  cases o with
  | none => simp
  | some d =>
      simp only [Option.bind_some]
      rw [WordClasses.restrict_classOf (hp := ho d rfl)]
      have hK : WordClasses.restrictCode VC p ((WordClasses.restrictIdx VC p).symm K).1 = some K := by
        rw [WordClasses.restrictCode_of VC p ((WordClasses.restrictIdx VC p).symm K).2]
        exact congrArg some (Equiv.apply_symm_apply _ K)
      constructor
      · intro h
        obtain ⟨K₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        rw [h₁, WordClasses.restrictCode_inj VC p h₂ hK]
      · intro h
        rw [h, Option.bind_some, hK]

end Restrict

/-! ## The objects of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The lifted letters of the route on the letters of its names. -/
local notation "𝔏" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

/-- **The slot twist of the route at the readers of its untyped letters** (Lemma 14.24): the copy reorders and
the conjugations of the copies, read with the readers `routeReaders`. -/
theorem routeSlotTwistR : SlotTwist 𝔗 (routeTwist X (routeTyping X))
    (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))) :=
  slotTwist_of_readers _ (routeTD_slotTwist X (routeTyping X) (routePerm X))

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)

/-- **The letters of the route have positive dimension**: an old letter that of the letter of its key, a physical
letter `q`. -/
theorem routeLifted_dim_pos (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :
    0 < (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X)).dim a := by
  show 0 < (routeTable X (routeTyping X)).alphabet.dim (routeKeyData X (routeTyping X)).names[nameOf a]
  have hn : (routeKeyData X (routeTyping X)).names[nameOf a] ∈ (routeKeyData X (routeTyping X)).names :=
    List.getElem_mem _
  by_cases h : (routeKeyData X (routeTyping X)).names[nameOf a] ∈ (routeTable X (routeTyping X)).oldLetters
  · rw [← routeName_dim_key X (routeTyping X) h]
    exact (routeLetters X).dim_pos _ (((routeLetters X).mem_oldLetters _).mpr ⟨_, rfl⟩)
  · rw [routeName_dim_of_not_old X (routeTyping X) hn h]
    exact Fin.pos (Classical.arbitrary (Fin q))

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

include M in
/-- **The readers of the untyped letters of the route are positive**: a letter of positive dimension has a reader. -/
theorem routeReaders_pos (a : Fin (𝔘).letters) : 0 < routeReaders X a := by
  have key : ∀ a' : Fin (2 * (routeKeyData X (routeTyping X)).names.length), 0 < routeReaders X a' := fun a' => by
    have h := readerCount_pos_of_dim (routeTD_laws X (routeTyping X)) M ((𝔏).lo 1 a')
      (by rw [(𝔏).dim_lo]; exact routeLifted_dim_pos X a')
    rwa [routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) 1 a'] at h
  exact key a

variable (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

include hML hcol hrow in
/-- **The lines of the route are total and closed under the dual** (Lemmas 14.35 and 14.36). -/
theorem routeWordTotalLines : (𝔏).TotalLines M dualAt :=
  routeTotalLines (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeTD_laws X (routeTyping X)) M (tablePerm_dual D DL DR C X.fixed X.finite) hcol hrow
    (fun x hx => routeTD_isLine_dual_of M hML x hx) (routeLifted_dim_pos X)

set_option hygiene false in
/-- The kit of the loop transport at the route. -/
local notation "𝔎" => routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))

set_option hygiene false in
/-- The typed letters of the route are twisted by the copy reorders. -/
local notation "𝔱" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))

set_option hygiene false in
/-- The visible classes of the route. -/
local notation "𝔙" => (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))).visibleClasses
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (routeTwist_laws X (routeTyping X))
  (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTD_laws X (routeTyping X))) (routeWordTotalLines X M hML hcol hrow)

/-- **The visible classes of the reached pairs of the route** (Lemma 14.36, with the decision of the reached pairs). -/
abbrev routeWordClasses : WordClasses 𝔗 M :=
  (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
    (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))).visibleReached
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTD_laws X (routeTyping X)))
    (routeWordTotalLines X M hML hcol hrow)

/-- **Every representative of the visible classes of the reached pairs of the route is reached.** -/
theorem routeWordClasses_rep (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    (𝔗).Reached M ((routeWordClasses X M hML hcol hrow).rep K').1 ((routeWordClasses X M hML hcol hrow).rep K').2 :=
  LoopCaps.visibleReached_rep_reached 𝔎 (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱
    (routeWordTotalLines X M hML hcol hrow) K'

/-- **Every reached pair of the route has a visible class of the reached pairs.** -/
theorem routeWordClasses_isSome {l : Equiv.Perm (ClassVariant D DL DR C)} {c : Fin M.blocks} (h : (𝔗).Reached M l c) :
    ((routeWordClasses X M hML hcol hrow).classOf l c).isSome :=
  LoopCaps.visibleReached_classOf_isSome 𝔎 (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱
    (routeWordTotalLines X M hML hcol hrow) h

/-- **The letters of the route and their duals** (Lemma 14.24): the permutation of a dual letter is the inverse,
the typed letter of a dual letter is the dual of the typed letter, typed letters are lifted letters, and their untyped
letters are the letters. -/
theorem routeWord_hmate : ∀ y, (𝔗).σ ((𝔛).letterOf (dualLetter y)) = ((𝔗).σ ((𝔛).letterOf y))⁻¹ :=
  routeLifted_σ_lo_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeDatumAt X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)

/-- Typing the dual letter is dualizing the typed letter. -/
theorem routeWord_hdual : ∀ y l, routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) (dualLetter y)
    ((𝔗).σ ((𝔛).letterOf y) * l) =
    dualLetter (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) y l) :=
  routeTypedLetter_dual (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite)

/-- The datum letter of the typed letter of `y` at the lift `l` is the typed datum letter of the
    letter of `y` at `l`. -/
theorem routeWord_hlo : ∀ y l, ((routeTD X (routeTyping X)).lo
    (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) y l) : Fin (routeTDatum X).letters) =
      (𝔗).lo l ((𝔛).letterOf y) :=
  lo_routeTypedLetter (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeDatumAt X (routeTyping X))

/-- Untyping the datum letter of the typed letter of `y` gives the letter of `y`. -/
theorem routeWord_hun : ∀ y l, (routeUntyped X (routeTyping X)
    ((routeTD X (routeTyping X)).lo (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) y l)) :
      Fin (𝔘).letters) = (𝔛).letterOf y := fun y l => by
  rw [routeWord_hlo X y l]
  exact routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l _

/-- The sort of a typed letter in the datum, in closed form. -/
theorem routeWord_hsd : ∀ y, ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).letterSort ((routeTD X (routeTyping X)).lo (dualLetter y)) =
      ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).letterSort ((routeTD X (routeTyping X)).lo y) := fun y => by
  show (routeTD X (routeTyping X)).inputs.letterSort ((routeTD X (routeTyping X)).lo (dualLetter y)) =
    (routeTD X (routeTyping X)).inputs.letterSort ((routeTD X (routeTyping X)).lo y)
  rw [(routeTD X (routeTyping X)).lo_dual]
  exact ((routeTD X (routeTyping X)).letterSort_dual _).symm

/-- **The class condition at the route is preserved on the lifted words of line letters from a reached block**
(Lemma 14.36): `routeWordClassTest_preserved` read on the classes of the reached pairs. -/
theorem routeWordClassTestR
    (H : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (W : List (Fin (𝔘).letters)) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) (hr : (𝔗).Reached M ρ c)
    (hW : ∀ y ∈ (𝔗).word W (leftLift (𝔗).σ W ρ), M.isLine y) :
    PreservesRelation op fun t : Fin ((𝔗).word W (leftLift (𝔗).σ W ρ)).length → Fin (routeTDatum X).slotWidth =>
      ∃ pos, t = posCode (le_refl _) ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos ∧
        (M.leftOf (selectedAt ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos) c).bind
          ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W ρ)) = some K' := by
  obtain ⟨U, posU, hl, hU, hUc⟩ := id hr
  have key := routeWordClassTest_preserved (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (le_refl _) (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTD_laws X (routeTyping X)))
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
    (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)
    H (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
    (routeWordTotalLines X M hML hcol hrow) hmal hop' U W hl posU hU hUc hW
    ((WordClasses.restrictIdx 𝔙 ((𝔗).Reached M)).symm K').1
  have e : ∀ t : Fin ((𝔗).word W (leftLift (𝔗).σ W ρ)).length → Fin (routeTDatum X).slotWidth,
      (∃ pos, t = posCode (le_refl _) ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos ∧
        (M.leftOf (selectedAt ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos) c).bind
          ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W ρ)) = some K') ↔
      (∃ pos, t = posCode (le_refl _) ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos ∧
        (M.leftOf (selectedAt ((𝔗).word W (leftLift (𝔗).σ W ρ)) pos) c).bind
          ((𝔙).classOf (leftLift (𝔗).σ W ρ)) =
          some ((WordClasses.restrictIdx 𝔙 ((𝔗).Reached M)).symm K').1) := fun t =>
    exists_congr fun pos => and_congr_right fun _ =>
      restrict_bind_eq_some 𝔙
        (LoopCaps.visibleClasses_reached_const 𝔎 (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M (routeTwist_laws X (routeTyping X)) 𝔱
          (routeWordTotalLines X M hML hcol hrow))
        (fun a _ i hx _ _ hc hcd => LiftedLetters.Reached.step a i hx hc hcd) (fun d hd => hr.append W pos hW hd) K'
  intro t₁ t₂ t₃ h₁ h₂ h₃
  exact (e _).mpr (key t₁ t₂ t₃ ((e _).mp h₁) ((e _).mp h₂) ((e _).mp h₃))

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)

/-- **The codes of a tuple at the route as a program** (`routeCodesProgram` on the code legs of the route). -/
abbrev routeWordCodesProgram := routeCodesProgram (routeCodeLegs X) (textLabelCode (routeTDatum X)) KDP

/-- **The leaves of a tuple at the route as a program** (`routeLeavesProgram` at the tokens and the words of the state with
the readers at the cuts). -/
abbrev routeWordLeavesProgram :=
  routeLeavesProgram 𝔗 (routeCodeLegs X) (textLabelCode (routeTDatum X)) 𝔛
    (nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeLetter_run X (routeTyping X) _ _ 𝔛 fun _ => rfl)
    (CompileProg.routeTokensWordsProgram (S := (𝔘).signature) (routeKeyData X (routeTyping X)).names stP cutsP NTP) KDP

/-- **The values of the group words at a tuple at the route** (Lemma 14.37), in the twisted product,
at the leaves of the
tuple. -/
abbrev routeWordPV (x : Ctx) (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) (g : ℕ) : 𝔊 :=
  pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (S x).words
    (fun j => ((routeWordLeavesProgram X stP cutsP NTP KDP).run (x, List.ofFn z)).getD j (1, 1)) g

variable (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

/-- **The datum letters of the route as a program** (`nameLetterProgram` of the names of the route). -/
theorem routeWordLetter_run (y : ℕ × Bool) : (nameLetterProgram (routeKeyData X (routeTyping X)).names).run y =
    ((𝔛).letterOf y).val :=
  routeLetter_run X (routeTyping X) _ _ 𝔛 (fun _ => rfl) y

/-- **The tokens and the words of the text of the state of a context at the route as a program.** -/
abbrev routeWordTWP := CompileProg.routeTokensWordsProgram (S := (𝔘).signature)
    (routeKeyData X (routeTyping X)).names stP cutsP NTP

/-- **The offsets of the variables of the text of the state of a context at the route as a program**
(`liftOffsetsProgram` on the tokens and the words of the text). -/
abbrev routeWordOffsProgram :=
  (liftOffsetsProgram 𝔗 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeWordLetter_run X)).comp
    (routeWordTWP X stP cutsP NTP)

/-- **The reading of the starts at a tuple at the route** (Lemmas 14.34 and 14.37; every start and circle has
the sort prescribed by its local index and lift): the start marks of the state read at the codes of the tuple at the
letters reading as many slots as the letter of the first start of their label (`startFits`), the slot `0` at the other
letters; the values of the decorations read off the values of the group words. -/
abbrev routeWordStarts (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (x : Ctx)
    (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) : DecoReading 𝔘 :=
  guardStarts (startsReading 𝔛 (𝔴 x) letterCup hpos₀ (mk x) (𝔠 x) ((routeWordCodesProgram X KDP).run (x, List.ofFn z)) []
    (fun h => (routeWordPV X arity stP cutsP NTP KDP S x z h).left))
    (startFits (𝔘).readerCount ((routeWordOffsProgram X stP cutsP NTP).run x) (mk x).1) hpos₀

variable (PP : Program Ctx DecoProgram bits decoProgramBits)

/-- **The typed program of a context at the route as a program** (`typedDecoProgramProgram` at the route). -/
abbrev routeWordPTP :=
  (typedDecoProgramProgram (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X)) 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names)
    (routeLetter_run X (routeTyping X) _ _ 𝔛 fun _ => rfl)
    (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (routeTypedLetterProgram (routeKeyData X (routeTyping X)).names (routePerm X))
    (routeTypedLetterProgram_run (routeKeyData X (routeTyping X)).names (routePerm X) (routeDatumAt X (routeTyping X)))).comp
    PP

/-- **The typed program computed is the typed program of the context** (`routeTypedDecoProgramP_run`). -/
theorem routeWordPTP_run (x : Ctx) :
    (routeWordPTP X PP).run x = typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x) :=
  routeTypedDecoProgramP_run X (routeTyping X) _ _ (routePerm X) 𝔛 (fun _ => rfl) (PP.run x)

/-- **The program reads the leaves of the tuple** at the codes of the tuple, on the compressed expression of the state
with the readers at the cuts. -/
theorem routeWordLeavesProgram_getD (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx) (zs : List (Fin (routeTDatum X).slotWidth)) (j : ℕ) :
    ((routeWordLeavesProgram X stP cutsP NTP KDP).run (x, zs)).getD j (1, 1) =
      liftLeaf 𝔗 (textLabelCode (routeTDatum X)) (EvenProg.outPC 𝔗 𝔛 (𝔴 x)) (𝔠 x)
        ((routeWordCodesProgram X KDP).run (x, zs)) j := by
  have h1 := routeTokensWordsProgram_run (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb x
  simp only [routeWordLeavesProgram, routeLeavesProgram, Program.comp_run, Program.fanout_run, projectFirst_run]
  erw [h1, leafListProgram_run]
  exact leafList_getD 𝔗 _ _ _ _ j

variable (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))
  (LNP SFP : Program Ctx (List Bool) bits (listBitEncoding BB))

/-- **The start numbers of the labels at their letters at a tuple at the route as a program** (`fitStartNumProgram`). -/
abbrev routeWordSNP := fitStartNumProgram (𝔘).readerCount MKP (routeWordOffsProgram X stP cutsP NTP) (routeWordCodesProgram X KDP)

/-- **The values of the group words at a tuple at the route as a program** (`pvTupleProgram`). -/
abbrev routeWordPVP := pvTupleProgram 𝔞 (routeWordLeavesProgram X stP cutsP NTP KDP) WP

/-- **The twists of the decorations of the nodes at the route**, read off the typing table (`routeKappaL`). -/
abbrev routeWordKappa (x : Ctx) : ℕ → Equiv.Perm (ClassVariant D DL DR C) :=
  routeKappaL 𝔗 𝔛 (𝔴 x) (𝔠 x) (mk x) (S x).words (PP.run x)

/-- **The start readers of the labels at the route** (`routeStart`, the labels without a start read at their letters
in the program). -/
abbrev routeWordLabelStarts (x : Ctx) : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (𝔘).letters :=
  routeStart 𝔗 𝔛 (𝔴 x) (𝔠 x) (mk x) (labelDefault 𝔛 (PP.run x))

/-- **The twists of the group words at the route** (`routeWordTw`). -/
abbrev routeWordTwists (x : Ctx) : ℕ → Equiv.Perm (ClassVariant D DL DR C) := routeWordTw 𝔗 𝔛 (𝔴 x) (𝔠 x) (S x).words

/-- **The twists of the values of the group words at the route are the twists of the words** (Lemma 14.37). -/
theorem routeWordPV_right (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Ctx) (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) (h : ℕ) :
    (routeWordPV X arity stP cutsP NTP KDP S x z h).right = routeWordTwists X S st x h := by
  have e : (fun j => ((routeWordLeavesProgram X stP cutsP NTP KDP).run (x, List.ofFn z)).getD j (1, 1)) =
      liftLeaf 𝔗 (textLabelCode (routeTDatum X)) (EvenProg.outPC 𝔗 𝔛 (𝔴 x)) (𝔠 x)
        ((routeWordCodesProgram X KDP).run (x, List.ofFn z)) :=
    funext (routeWordLeavesProgram_getD X stP cutsP NTP KDP st hst hcutsP hb x (List.ofFn z))
  show (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (S x).words
    (fun j => ((routeWordLeavesProgram X stP cutsP NTP KDP).run (x, List.ofFn z)).getD j (1, 1)) h).right = _
  rw [e]
  exact congrFun (pairValue_right_route 𝔗 𝔛 (𝔴 x) (routeSlotTwistR X).act (routeSlotTwistR X).mul
    (textLabelCode (routeTDatum X)) (𝔠 x) _ (S x).words) h

variable (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)

include hMK in
/-- **The start numbers computed are those of the reading of the starts** (`guardStarts_start_fitStartNumP`). -/
theorem routeWordSNP_run (x : Ctx) (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) (lab : ℕ × ℕ)
    (a : Fin (𝔘).letters) :
    ((routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀ x z).start lab a : ℕ) =
      (routeWordSNP X stP cutsP NTP KDP MKP).run (((x, lab), a), List.ofFn z) % (𝔘).readerCount a :=
  guardStarts_start_fitStartNumP MKP (routeWordCodesProgram X KDP) 𝔛 (𝔴 x) letterCup (routeWordOffsProgram X stP cutsP NTP)
    hpos₀ (mk x) (𝔠 x) _ x (hMK x) (List.ofFn z) lab a

include hWP in
/-- **The values computed are the values of the group words at the tuple** (`pvTupleProgram_run_pairValue`). -/
theorem routeWordPVP_run (x : Ctx) (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) (g : ℕ) :
    (routeWordPVP X stP cutsP NTP KDP WP).run ((x, g), List.ofFn z) =
      (SemidirectProduct.equivProd.symm : (routeTDatum X).Perms × Equiv.Perm (ClassVariant D DL DR C) ≃ 𝔊).symm
        (routeWordPV X arity stP cutsP NTP KDP S x z g) := by
  rw [pvTupleProgram_run_pairValue 𝔞 (routeWordLeavesProgram X stP cutsP NTP KDP) WP (routeSlotTwistR X).act
    (routeSlotTwistR X).mul, hWP x]
  rfl

/-! ## The tables of the typed program of a context at the route as programs -/


/-- **The stored pairs of the occurrences at the route as a program** (Lemmas 14.24 and 14.35): the
permitted lists of the
key of every occurrence of the text of the state, each with the twist of the occurrence. -/
abbrev routeWordSP :=
  storedPairsProgram (occKeyBits 𝔗 M) (liftBits (Equiv.Perm (ClassVariant D DL DR C)))
      (EvenProg.permsBits (R := routeTDatum X))
    (routeOccDataP (routeDatumAt X (routeTyping X)) (routeRail X) (routeTableSide X).table
      (routeTableSide X).NT stP cutsP NTP 𝔗 M)
    (occPermTable 𝔗 M
      (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))

/-- The twists of the group words of a context at the route as a program (the leaves read with no tuple). -/
abbrev routeWordTwsProgram :=
  (mapFramedList (projectSecond _ _)).comp ((pairValsProgram 𝔞).comp
    (((leafListProgram 𝔗 (textLabelCode (routeTDatum X)) 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names)
      (routeWordLetter_run X)).comp
      ((routeWordTWP X stP cutsP NTP).fanout
        (constant _ (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))) []))).fanout WP))

/-- The labels of the start marks of a context at the route as a program. -/
abbrev routeWordSkProgram := (mapFramedList (projectFirst _ _)).comp MKP

/-- The start readers of the marks of a context at the route as a program. -/
abbrev routeWordSvProgram :=
  (startReadersProgram 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names)).comp
    (((liftOffsetsProgram 𝔗 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names)
    (routeWordLetter_run X)).comp
    (routeWordTWP X stP cutsP NTP)).fanout (MKP.fanout PP))

/-- **The program computes the offsets of the variables of the text of the state of a context.** -/
theorem routeWordOffsProgram_run (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx) :
    (routeWordOffsProgram X stP cutsP NTP).run x = CExpr.liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x) := by
  have h1 := routeTokensWordsProgram_run (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb x
  simp only [routeWordOffsProgram, Program.comp_run]
  erw [h1, liftOffsetsProgram_run]

/-- **The typing table of the typed program of a context at the route as a program** (`typesTabProgram` at the twists of the
group words and at the start readers of the marks). -/
abbrev routeWordTTP :=
  (typesTabProgram 𝔗 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeWordLetter_run X)).comp
    (PP.fanout ((routeWordTwsProgram X stP cutsP NTP WP).fanout
      ((routeWordSkProgram MKP).fanout (routeWordSvProgram X stP cutsP NTP PP MKP))))

/-- **The table of the permutations of the words of the program of a context at the route as a program.** -/
abbrev routeWordWPT :=
  (wordPermTableProgram 𝔗 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names) (routeWordLetter_run X)).comp
    (CompileProg.eraseProgram.comp PP)

include hMK hWP in
/-- **The program computes the typing table** at the start readers and the twists of the group words of the route. -/
theorem routeWordTTP_run (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Ctx) :
    (routeWordTTP X stP cutsP NTP PP MKP WP).run x =
      typesTab 𝔗 𝔛 (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) := by
  have h1 := routeTokensWordsProgram_run (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb x
  have e1 : (routeWordTwsProgram X stP cutsP NTP WP).run x =
      (tdPairs 𝔞 𝔗 𝔛 (textLabelCode (routeTDatum X)) (𝔴 x) (𝔠 x) [] (S x).words).map Prod.snd := by
    simp only [routeWordTwsProgram, Program.comp_run, Program.fanout_run, constant_run, mapFramedList_run]
    erw [h1, leafListProgram_run, hWP x, pairValsProgram_run]
    rfl
  have e2 : (routeWordSkProgram MKP).run x = (mk x).1.map Prod.fst := by
    simp only [routeWordSkProgram, Program.comp_run, mapFramedList_run, hMK x]
    rfl
  have e3 : (routeWordSvProgram X stP cutsP NTP PP MKP).run x =
      startReaders (labelDefault 𝔛 (PP.run x)) (CExpr.liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x)) (mk x).1 := by
    simp only [routeWordSvProgram, Program.comp_run, Program.fanout_run]
    erw [h1, liftOffsetsProgram_run, hMK x, startReadersProgram_run _ _ (routeWordLetter_run X)]
  have e : (routeWordTTP X stP cutsP NTP PP MKP WP).run x =
      typesTab 𝔗 𝔛 (envStart 𝔛 (tdTEnv 𝔞 𝔗 𝔛 (textLabelCode (routeTDatum X)) (𝔴 x) (𝔠 x) [] (S x).words (PP.run x)
          (mk x).1))
        (envTw (tdTEnv 𝔞 𝔗 𝔛 (textLabelCode (routeTDatum X)) (𝔴 x) (𝔠 x) [] (S x).words (PP.run x) (mk x).1))
        (PP.run x) := by
    simp only [routeWordTTP, Program.comp_run, Program.fanout_run]
    erw [e1, e2, e3, typesTabProgram_run]
    rfl
  rw [e]
  exact congrArg₂ (fun a b => typesTab 𝔗 𝔛 a b (PP.run x))
    (envStart_tdTEnv 𝔞 𝔗 𝔛 (𝔴 x) (textLabelCode (routeTDatum X)) (𝔠 x) [] (S x).words (PP.run x) (mk x))
    (envTw_tdTEnv 𝔞 𝔗 𝔛 (𝔴 x) (textLabelCode (routeTDatum X)) (𝔠 x) [] (S x).words (PP.run x) (mk x).1)

/-- **The program computes the table of the permutations of the words of the nodes.** -/
theorem routeWordWPT_getD (x : Ctx) (i : ℕ) :
    (((routeWordWPT X PP).run x).getD i (1, 1)).1 = wordPerm (𝔗).σ (tabNodeLetters (𝔛).letterOf (PP.run x) i) := by
  simp only [routeWordWPT, Program.comp_run, CompileProg.eraseProgram_run]
  erw [wordPermTableProgram_run, wordPermTable_getD, ← word_eraseDecorated]
  rfl

variable {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)

/-- **The segment of the labels of the word tables at the route** (Lemma 14.36): the readings of the word tables of
the typed program of every context, their labels at the typed reading of the tuple. -/
abbrev routeWordTabSegment : LabelSegment bits (routeTDatum X).slotWidth r arity :=
  wordTabSegment (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
    (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
    (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP)
    (routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀) (routeWordPV X arity stP cutsP NTP KDP S)
    (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
    (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
    (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP)

set_option hygiene false in
/-- The segment of the word tables at the route. -/
local notation "𝔚" => routeWordTabSegment X arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
  hrG dflt

set_option hygiene false in
/-- The values of the group words at a tuple at the route. -/
local notation "𝔭" => routeWordPV X arity stP cutsP NTP KDP S

set_option hygiene false in
/-- The reading of the starts at a tuple at the route. -/
local notation "𝔡" => routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀

set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝔰" => routeWordLabelStarts X st mk PP

/-- **The labels of the segment of the word tables at the route are label congruences on the
domain** (Section 12): when the domain is preserved, the lists of the values of the group words
commute with the operation,
the start slots combine under it, and the letters of the letter nodes fit the starts of their labels or have constant
starts. -/
theorem routeWordTabSegment_congruent (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop) (hDp : ∀ x, PreservesRelation op (Dom x))
    (hword : ∀ x h (z₁ z₂ z₃ : Fin (arity x) → Fin (routeTDatum X).slotWidth), Dom x z₁ → Dom x z₂ → Dom x z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₂ h), pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : ∀ x, StartsCombine (le_refl _) op (Dom x) (𝔡 x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (𝔰 x lab).1 (𝔰 x lab).2))
    (hsl : ∀ x {i : ℕ} {p : Letter × (ℕ × ℕ)}, (typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).node i = .letter p →
      ∀ b : Bool, (𝔘).readerCount (routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo (letterAt p b).1)) =
          (routeTDatum X).slots
            ((routeTDatum X).letterSort ((𝔗).lo (𝔰 x (letterAt p b).2.1).1 (𝔰 x (letterAt p b).2.1).2)) ∨
        ∀ z z', Dom x z → Dom x z' →
          (𝔡 x z).start (letterAt p b).2.1 (routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo
            (letterAt p b).1)) =
          (𝔡 x z').start (letterAt p b).2.1 (routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo
            (letterAt p b).1))) :
    (𝔚).Congruent op Dom :=
  wordTabSegment_congruent (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
    (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
    (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
    (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (le_refl _) hop Dom
    (routeTD X (routeTyping X)).loProgram_run (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
    (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) (routeWordPTP_run X PP)
    ((routeTDatum X).sortFrame_label_injective (le_refl _) Finset.univ) hDp (slotCodeOf_injective hrS)
    (pairCodeOf_injective hrG) (routeWordTwists X S st)
    (routeWordPV_right X arity stP cutsP NTP KDP S st hst hcutsP hb) hword 𝔰 (by exact hstart) (by exact hsl)

/-! ## The relations of the fold at the word tables of the route -/

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))

/-- **The subgroup of the text of a context at the route** (Lemma 14.35): generated by the stored lists of the
occurrences of its text. -/
abbrev routeWordGroup (x : Ctx) : Subgroup 𝔊 :=
  textListGroup 𝔗 𝔛 (𝔴 x) (EvenProg.outPC 𝔗 𝔛 (𝔴 x)) (hE x) M
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (routeSlotTwistR X).act (routeSlotTwistR X).mul

variable (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)

/-- **The definitions of the word tables at the route at a context** (Lemma 14.36), after the fibres of the readings of
the three segments. -/
abbrev routeWordTabsDefs (x : Ctx) : FoldDefs r :=
  wordTabsDefs (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
    (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
    (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
    (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
    (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
    (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) K F (routeWordLabelStarts X st mk PP) (routeWordTwists X S st)
    (routeWordGroup X M st e₀ ps hE) (routeWordClasses X M hML hcol hrow) ((𝔗).Reached M)
    (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) x

set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local notation "𝔇" => routeWordTabsDefs X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dflt e₀ ps hE K F

/-- **The definitions of the word tables at the route denote the relations of the fold** at their place (Section 12),
whatever definitions follow. -/
theorem routeWordTabs_denotesAt_pre (x : Ctx) (rest : FoldDefs r) :
    DenotesAt (Dom x) (labelsLab 𝔚 K F x) ((labelsFibreLenProgram 𝔚 K F).run x) (𝔇 x)
      (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)) :=
  wordTabs_denotesAt_pre (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
    (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
    (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
    (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
    (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
    (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) K F (routeWordLabelStarts X st mk PP) (routeWordTwists X S st)
    (routeWordGroup X M st e₀ ps hE) (routeWordClasses X M hML hcol hrow) ((𝔗).Reached M)
    (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) Dom x (routeWordPTP_run X PP x) rest

/-- **The relation of the fold at the index of a key at the route is the table of the key** (Section 12):
the members of the values of the group words lie in the subgroup of the text on the domain. -/
theorem routeWordTabs_rel_tab (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r) {i : ℕ}
    (hi : i < (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
      (PP.run x)).length) (o : Bool) (l : Equiv.Perm (ClassVariant D DL DR C)) (m : 𝔊) (c : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)
        (tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x) i o l m c K') = fun z =>
      typedTabOk 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x)
          (routeWordGroup X M st e₀ ps hE x) ((𝔗).Reached M) i o l m c = true ∧
        wordTab (routeWordClasses X M hML hcol hrow)
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x)) (Dom x)
          (tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
            (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)))
          i o l m.left c K' z :=
  by
  have h := wordTabs_rel_tab (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
      (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
      (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
      (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
      (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
      (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
      (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) K F (routeWordLabelStarts X st mk PP)
        (routeWordTwists X S st)
      (routeWordGroup X M st e₀ ps hE) (routeWordClasses X M hML hcol hrow) ((𝔗).Reached M)
      (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) Dom x (routeWordPTP_run X PP x)
        (slotCodeOf_injective hrS) (pairCodeOf_injective hrG)
      (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) (by intro y l; exact routeWord_hun X y l)
        (by intro y; exact routeWord_hsd X y)
      (by intro a; exact routeReaders_pos X M a)
        (by intro z h; exact routeWordPV_right X arity stP cutsP NTP KDP S st hst hcutsP hb x z h)
      (by intro i u h; exact routeKappaL_types 𝔗 𝔛 (𝔴 x) (𝔠 x) (mk x) (S x).words (PP.run x) i u h) (by exact hpvΓ)
      (by intro K''; exact routeWordClasses_rep X M hML hcol hrow K'')
      (by intro _ _ h; exact routeWordClasses_isSome X M hML hcol hrow h)
        rest hi o l m c K'
  exact h

set_option maxHeartbeats 3000000 in
/-- **The relations of the fold at the definitions of the word tables at the route are preserved** (Lemma 14.36 of
(a)): when the domain is preserved, the lists of the members of the subgroup of the text and of the values of the group
words commute with the operation, the start slots combine, and the operation preserves the supports of the members of
the family of the labelled frame. -/
theorem routeWordTabs_rel_preserved (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x)
    (H : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hDp : PreservesRelation op (Dom x))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀ ps hE x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (arity x) → Fin (routeTDatum X).slotWidth), Dom x z₁ → Dom x z₂ → Dom x z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₂ h), pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (Dom x) (𝔡 x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (𝔰 x lab).1 (𝔰 x lab).2))
    (rest : FoldDefs r) :
    ∀ j < (𝔇 x).length, PreservesRelation op (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
      (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) ((labelsFibreLenProgram 𝔚 K F).run x + j)) := by
  have h := wordTabs_rel_preserved (op := op) (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names
      (routePerm X))
      (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
      (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
      (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
      (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
      (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
      (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) K F (routeWordLabelStarts X st mk PP)
        (routeWordTwists X S st)
      (routeWordGroup X M st e₀ ps hE) (routeWordClasses X M hML hcol hrow) ((𝔗).Reached M)
      (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) Dom x (routeWordPTP_run X PP x)
        (slotCodeOf_injective hrS) (pairCodeOf_injective hrG)
      (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) (by intro y l; exact routeWord_hun X y l)
        (by intro y; exact routeWord_hsd X y)
      (by intro a; exact routeReaders_pos X M a)
        (by intro z h; exact routeWordPV_right X arity stP cutsP NTP KDP S st hst hcutsP hb x z h)
      (by intro i u h; exact routeKappaL_types 𝔗 𝔛 (𝔴 x) (𝔠 x) (mk x) (S x).words (PP.run x) i u h) (by exact hpvΓ)
      (by intro K''; exact routeWordClasses_rep X M hML hcol hrow K'')
      (by intro _ _ h; exact routeWordClasses_isSome X M hML hcol hrow h)
        (le_refl _) (by exact hop)
      (by exact (routeTDatum X).sortFrame_label_injective (le_refl _) Finset.univ) (by exact hDp) (by exact hΓc)
        (by exact hword) (by exact hstart)
      (by exact routeWordClassTestR X M hML hcol hrow H hmal hop') rest
  exact h

/-! ## The definitions of the word tables at the route as a program -/

/-- **The definitions of the word tables at the route as a program** (Lemma 14.36;
`tabDefsProgram`): the stored pairs of the
occurrences, the typing table, the table of the permutations of the words and the tables of the lines and of the sorts
of the letters of the nodes, read at the state of the context. -/
abbrev routeWordTabDefsP :=
  tabDefsProgram (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) (routeWordPTP X PP)
    (typedLiftProgram (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (routeWordWPT X PP))
    (typedTabOkP (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) SemidirectProduct.equivProd.symm
      (prodBitEncoding (EvenProg.permsBits (R := routeTDatum X)) (liftBits (Equiv.Perm (ClassVariant D DL DR C))))
      (routeWordSP X M stP cutsP NTP) (routeWordTTP X stP cutsP NTP PP MKP WP) (routeWordWPT X PP) LNP SFP)
    (fun m => m.left)
    (Finset.univ : Finset (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))).toList
    (Finset.univ : Finset 𝔊).toList (slotCodeOf hrS) (pairCodeOf hrG) (labelsFibreLenProgram 𝔚 K F)

set_option hygiene false in
/-- The definitions of the word tables at the route as a program. -/
local notation "𝔓" => routeWordTabDefsP X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
  hpos₀ hMK hWP hrS hrG dflt K F

/-- **The program computes the definitions of the word tables at the route** (Lemmas 14.35 and 14.36): the stored
pairs generate the subgroup of the text (`routeOccData_closure`). -/
theorem routeWordTabDefsP_run (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    (𝔓).run x = 𝔇 x := by
  have h := wordTabDefsP_run (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (routeUntyped X (routeTyping X))
    (routeUntyped_readerCount X (routeTyping X) _ _) arity PP (routeWordPTP X PP) (routeTD X (routeTyping X)).loProgram
    (routeWordSNP X stP cutsP NTP KDP MKP) (routeWordPVP X stP cutsP NTP KDP WP) (routeWordKappa X S st mk PP) 𝔡 𝔭
    (slotCodeOf hrS) SemidirectProduct.equivProd.symm (pairCodeOf hrG) dflt (routeTD X (routeTyping X)).loProgram_run
    (routeWordSNP_run X arity stP cutsP NTP KDP S st mk letterCup MKP hpos₀ hMK)
    (routeWordPVP_run X arity stP cutsP NTP KDP S WP hWP) K F (routeWordLabelStarts X st mk PP) (routeWordTwists X S st)
    (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
    _ (routeWordSP X M stP cutsP NTP) (routeWordTTP X stP cutsP NTP PP MKP WP) (routeWordWPT X PP) LNP SFP x
    (routeWordPTP_run X PP x)
    (by
      intro i hi u
      rw [routeWordTTP_run X stP cutsP NTP S st mk PP MKP WP hMK hWP hst hcutsP hb x]
      exact typesTab_spec 𝔗 𝔛 _ _ (PP.run x) i hi u)
    (by intro i _; exact routeWordWPT_getD X PP x i) hLN hSF (by exact routeWord_hmate X) (by exact routeWord_hdual X)
    (by intro y l; exact routeWord_hun X y l)
  have hΓ := routeOccData_closure (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb 𝔗 M
    (EvenProg.outPC 𝔗 𝔛 (𝔴 x))
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (routeSlotTwistR X).act (routeSlotTwistR X).mul x (hE x)
  erw [h, hΓ]
  rfl

end Route

end SymPlGH.Record.Direct
