module

public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Even.Direct.Route.RouteTextDomainPres
public import SymPlGH.Even.Direct.Route.RouteTextDomainFrame
public import SymPlGH.Even.Direct.Route.RouteSortsRead
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Paper.Section14MovingNames
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Even.Direct.TwistZstarWords
public import SymPlGH.Even.Direct.Route.RouteFrameAll
/-!
# Moving a name commutes with the operation, at the expansion `D⁺` (Section 14.10, Lemma 14.54)

The lifted record of the expansion `D⁺` (`plusRecord`) is the table `F` of Section 14.10. Its labels are taken in the
typed datum `plusTD` through the lifts of the letters of the untyped datum `plusCore`, with the twists `plusTwist`, the
Morita lines `plusML` and the copy permutations `plusTau` of the global slots. "Preserved" refers to an operation `φ`
that preserves the supports of all members of the family of the labelled frame (`PlusFamilyOp`).

At this datum, for every Mal'tsev operation `φ` of this kind:

* `plusPermitted_preserved`: the slot blocks of the permitted lists of every coupon at every class are preserved
  (Lemma 14.53(a));
* `plusActionGraph_preserved`: the graph of the permitted lists on the slots of every sort, read through the twist of
  any lift, is preserved (Lemma 14.53(b));
* `plusSortSlots_preserved`: the slots of every sort are preserved (every sort is read by an old letter at some lift,
  `plusTD_sorts_read`, and the old letters are total lines, `plusLifted_total_old`);
* `plusTextDomain_preserved`: **(ML1), the set `Inv`** of a closed text of the expansion (the occurrence blocks the
  slot blocks of permitted lists of their coupons at the classes of their nodes, the readers the slots of their sorts)
  is preserved;
* `plusTextFrame_for`: **(ML1), a witness set of `Inv`** is printed by a polynomial-time program from the tokens of the
  text and its word program;
* `plusRecord_support_subset`: the table `F` vanishes outside `Inv`.
* `plusInv_ML3`: **(ML3) on `Inv`**: for a word of the free group on the occurrences (a product of the lists of the
  leaves and their inverses in a fixed order) and a start or a fixed number, the label of its image commutes with `φ`
  on `Inv` (the layout `plusLayout` of the text is closed under the slot operation, `plusLayout_closed`);
* `plusInv_ML4`: **(ML4) on `Inv`**: the bijection that such a product takes at a point of `Inv` commutes with `φ` on
  the slots of one code;
* `plus_ML2_permitted`, `plus_ML2`, `plus_ML2_inv`, `plus_ML3`, `plus_ML4`, `plus_ML5`: **(ML2)–(ML5)** at the permitted
  lists of every coupon at every class, read on the slots of the sorts.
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
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the typed datum of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

/-! ## The graph of a set of lists, read at the action graph -/

/-- **A preserved action graph is a preserved graph** of the lists on the slots of a sort. -/
theorem graphRel_preserved_of_actionGraph {L' : PlanarCounting.Statement.ExactFieldPresentation}
    {R' : RecordDatum L'} {q' : ℕ} {hq : R'.slotWidth ≤ q'} {H : Type}
    {τ : H → Equiv.Perm (Σ s, Fin (R'.slots s))} {G : Set R'.Perms} {t : H} {s : R'.sorts}
    {op : Fin q' → Fin q' → Fin q' → Fin q'} (h : PreservesRelation op (ActionGraphRel R' hq τ G t s)) :
    PreservesRelation op (graphRel (R'.slotBlock hq) (slotLabel R' hq) (fun g => twSlotList τ g t) G
      (sortSlots R' s)) := by
  rw [actionGraphRel_eq_graphRel] at h
  exact h

/-! ## The letters of the typed datum of the expansion -/

/-- **The forward letter of a key at a lift is read by the code of the key relabelled by the inverse lift**, in the
typed datum of the expansion. -/
theorem plusTD_keySort (k : EntranceTableKey D period phasePeriod DL DR) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTDatum X R ex).letterSort ((𝐓𝐋).lo l (routeKeyLetter X R k)) = LocalCode.relabel l⁻¹ (routeKeySort C k) := by
  have key := routeLifted_letterSort (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐟 𝐜 (routePerm X) l (routeKeyLetter X R k)
  refine key.trans ?_
  have hn : (routeKeyData X R).names[nameOf (routeKeyLetter X R k)] = tableLetterIndex D DL DR k :=
    congrArg Prod.fst (untypedLetter_routeKeyLetter X R k)
  have hold : tableLetterIndex D DL DR k ∈ (routeLetters X).oldLetters :=
    ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩
  rw [hn, routeNameSort_old X hold, show routeKeyLetter X R k = nameLetter _ false from rfl, orientOf_nameLetter]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 2
  exact keyAt_index _ _ (tableLetterIndex_injective D DL DR) k

/-- **Every sort of the typed datum of the expansion is read by an old letter at some lift.** -/
theorem plusTD_sorts_read (x : (plusTDatum X R ex).sorts) :
    ∃ (l : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin (2 * (routeKeyData X R).names.length)),
      (untypedLetter j).1 ∈ (routeTable X R).oldLetters ∧ (plusTDatum X R ex).letterSort ((𝐓𝐋).lo l j) = x := by
  rcases x with v | b
  · let one : NativeSourceUnit period phasePeriod := nativeSourceOne C.large
    let tag : RightCarryLabel period phasePeriod :=
      ⟨(⟨0, by have := C.large; omega⟩, (one, one)), by simp [Nat.ModEq]⟩
    refine ⟨Equiv.swap v (sourceVariant D DL DR C one), routeKeyLetter X R (.inl (.inl tag)),
      routeKeyLetter_old X R _, ?_⟩
    rw [plusTD_keySort]
    simp [routeKeySort, LocalCode.relabel, tag]
    rfl
  · cases b
    · refine ⟨1, routeKeyLetter X R (.inl (.inr (.inl DL.identityBankLabel))), routeKeyLetter_old X R _, ?_⟩
      rw [plusTD_keySort]
      rfl
    · refine ⟨1, routeKeyLetter X R (.inl (.inr (.inr DR.identityBankLabel))), routeKeyLetter_old X R _, ?_⟩
      rw [plusTD_keySort]
      rfl

/-- **The letters of the expansion have positive dimension.** -/
theorem plusLifted_dim_pos (a : Fin (2 * (routeKeyData X R).names.length)) : 0 < (𝐓𝐋).dim a := by
  show 0 < (routeTable X R).alphabet.dim (routeKeyData X R).names[nameOf a]
  have hn : (routeKeyData X R).names[nameOf a] ∈ (routeKeyData X R).names := List.getElem_mem _
  by_cases h : (routeKeyData X R).names[nameOf a] ∈ (routeTable X R).oldLetters
  · rw [← routeName_dim_key X R h]
    exact (routeLetters X).dim_pos _ (((routeLetters X).mem_oldLetters _).mpr ⟨_, rfl⟩)
  · rw [routeName_dim_of_not_old X R hn h]
    exact Fin.pos (Classical.arbitrary (Fin q))

/-- **The typed letters of the old letters are lines of the expansion at every lift.** -/
theorem plusLifted_isLine_old (l : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin (2 * (routeKeyData X R).names.length))
    (hj : (untypedLetter j).1 ∈ (routeTable X R).oldLetters) : (plusML X R ex).isLine ((𝐓𝐋).lo l j) := by
  rw [plusML_isLine]
  refine (routeTD_isLine_iff X R ((𝐓𝐋).lo l j)).mpr ?_
  rw [name_plusLifted_lo]
  exact hj

/-- **The typed letters of the old letters are total lines at every lift**: every reader slot meets every block on the
right. -/
theorem plusLifted_total_old (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length))
    (ha : (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (i : Fin ((plusRD X R ex).readerCount a))
    (c : Fin (plusML X R ex).blocks) :
    ∃ b, 0 < (plusML X R ex).mult ((𝐓𝐋).lo l a) (Fin.cast ((𝐡𝐫) l a).symm i) b c :=
  plusML_col X R ex _ (plusLifted_isLine_old X R ex l a ha) _ c

/-! ## The operation of the family -/

/-- **An operation preserving the supports of all members of the family of the labelled frame** of the expansion, on
the slot legs of width `q'`: the operation `φ` of finite type of Section 14.10, to which "preserved" refers. -/
def PlusFamilyOp {q' : ℕ} (hq : (plusTDatum X R ex).slotWidth ≤ q') (op : Fin q' → Fin q' → Fin q' → Fin q') : Prop :=
  ∀ m (F : (Fin m → Fin q') → (routeLetters X).K.K),
    F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)) (plusTwist X R ex)
      (plusAct X R ex)).functions m → PreservesRelation op (fun a => F a ≠ 0)

/-- The sort map of the copy permutation of a lift. -/
def plusPi (t : Equiv.Perm (ClassVariant D DL DR C)) : Equiv.Perm (plusTDatum X R ex).sorts :=
  Classical.choose ((plusSlotTwist X R ex).sort t)

theorem plusPi_spec (t : Equiv.Perm (ClassVariant D DL DR C)) (x : Σ s, Fin ((plusTDatum X R ex).slots s)) :
    (plusTau X R ex t x).1 = plusPi X R ex t x.1 :=
  Classical.choose_spec ((plusSlotTwist X R ex).sort t) x

variable {X R ex}
variable {q' : ℕ} (hq : (plusTDatum X R ex).slotWidth ≤ q') {op : Fin q' → Fin q' → Fin q' → Fin q'}

/-! ## Lemma 14.53 at the expansion -/

/-- **The permitted lists of the expansion are preserved** (Lemma 14.53(a)): the slot blocks of the permitted lists of
every coupon at every class. -/
theorem plusPermitted_preserved (hop : PlusFamilyOp X R ex hq op) (k : Fin (plusRD X R ex).signature.coupons)
    (β : (𝐓𝐋).ExtClass (plusML X R ex)) :
    PreservesRelation op (SlotBlockRel (plusTDatum X R ex) hq
      ((𝐓𝐋).permitted (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β)) :=
  routePermitted_preserved (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusRD_laws X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex) (textLabelCode (plusTDatum X R ex))
    (readerCount_le_textLabelCount (plusTDatum X R ex)) hop k β

/-- **The graphs of the permitted lists of the expansion are preserved** (Lemma 14.53(b)): at every sort, the triples
of the slot block of a permitted list of a coupon at a class, a slot of the sort and its image under the stored list
with the twist of the coupon there. -/
theorem plusActionGraph_preserved (hop : PlusFamilyOp X R ex hq op) (k : Fin (plusRD X R ex).signature.coupons)
    (β : (𝐓𝐋).ExtClass (plusML X R ex)) (x : (plusTDatum X R ex).sorts) :
    PreservesRelation op (ActionGraphRel (plusTDatum X R ex) hq (plusTau X R ex)
      ((𝐓𝐋).permitted (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝)
        ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β)
      (nodeTwist (𝐓𝐋).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) β.lift) x) :=
  routeActionGraph_preserved_all (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusRD_laws X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusLifted_dim_pos X R ex) (plusSlotTwist X R ex) hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (plusLifted_total_old X R ex)
    (plusTD_sorts_read X R ex) k β x

/-- **The slots of every sort of the expansion are preserved.** -/
theorem plusSortSlots_preserved (hop : PlusFamilyOp X R ex hq op) (x : (plusTDatum X R ex).sorts) :
    PreservesRelation op (SortSlotsRel (plusTDatum X R ex) hq x) :=
  routeReadSorts_preserved_all (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusLifted_dim_pos X R ex) hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (plusLifted_total_old X R ex)
    (plusTD_sorts_read X R ex) x

/-! ## (ML1): the set `Inv` of a closed text of the expansion -/

section Inv

attribute [local instance] Classical.propDecidable

variable (Xe : CompressedExpansion (plusRD X R ex).signature) (ws : WordProgram)
  {c : CExpr (plusRD X R ex).signature} {e₀ : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars Xe ws c = some (⟨[], [], e₀⟩, ps))

/-- The twist of an occurrence of the text. -/
abbrev plusOccTwist : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar e₀ (CExpr.selectOf Xe ws hE))) →
    Equiv.Perm (ClassVariant D DL DR C) :=
  occTwist (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (plusML X R ex)

/-- **The set `Inv` of a closed text of the expansion** (Section 14.10, 'Permitted lists'): the tuples whose block at
every occurrence is the slot block of a permitted list of its coupon at the class of its node, moved by the twist of
the occurrence, and whose leg at every reader (a start) is a slot of the sort of its letter. -/
def plusInv (words : List GroupWordNode) :
    (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q') → Prop :=
  (𝐓𝐋𝐔).TextDomain (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ (plusTau X R ex)
    (plusOccTwist Xe ws hE) (fun g => plusPi X R ex (plusOccTwist Xe ws hE g))
    (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (occPermitted (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫))
    (fun _ => Finset.mem_univ _) words

/-- **(ML1), preservation: the set `Inv` is preserved** by every Mal'tsev operation preserving the supports of the
family of the labelled frame of the expansion. -/
theorem plusInv_preserved (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (words : List GroupWordNode) :
    PreservesRelation op (plusInv hq Xe ws hE words) := by
  unfold plusInv
  exact routeTextDomain_preserved (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusRD_laws X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusLifted_dim_pos X R ex) (plusSlotTwist X R ex) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (plusLifted_total_old X R ex)
    (plusTD_sorts_read X R ex) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE _ _ _ words

instance plusPrincipal : (plusTDatum X R ex).PrincipalReaders :=
  EvenDatumCore.principalReaders (plusTD X R ex) _ _

/-- **(ML1), the witness set: a polynomial-time program prints a witness set of `Inv`** from the tokens of the text and
its word program (the grouped frame printer of the domain of the text), for every Mal'tsev operation preserving the
supports of the family of the labelled frame of the expansion. -/
theorem plusInv_frameFor (letterP : SymPlGH.Complexity.Structured.Program (ℕ × Bool) ℕ CompileProg.PB CompileProg.NB)
    (letter_run : ∀ x, letterP.run x = (Xe.letterOf x).val) (default : Fin q') (hmal : IsMalTsev op)
    (hop : PlusFamilyOp X R ex hq op) (words : List GroupWordNode) :
    SymPlGH.Record.RecordFrameFor (plusInv hq Xe ws hE words)
      ((textFrameP (plusTD_laws X R ex) (𝐓𝐋𝐔) (plusML X R ex) Xe letterP letter_run hq
        (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) default op).run (c.tokens, ws)) := by
  unfold plusInv
  exact textFrameP_for (plusTD_laws X R ex) (𝐓𝐋𝐔) (plusML X R ex) Xe letterP letter_run hq
    (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) default op (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE
    (plusTau X R ex) _ _ _ _ words (plusTD_slotWidth_pos X R ex) hmal
    (fun κ => plusPermitted_preserved hq hop κ.1 κ.2) (plusSortSlots_preserved hq hop)

/-- **The table `F` vanishes outside `Inv`** (Section 14.10, 'Permitted lists'): a tuple of blocks at which the record
of the expansion on the variables of the text does not vanish lies in `Inv`. -/
theorem plusRecord_support_subset (words : List GroupWordNode)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q')
    (hz : blockRecord ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE))
      (fun j => (RecordCodeLegs.ofSlots (plusTDatum X R ex) hq (plusTD_laws X R ex)).kindBlocks
        (textLabelCode (plusTDatum X R ex)) ((𝐓𝐋𝐔).liftKindAt 1 e₀ (CExpr.selectOf Xe ws hE j)).kindIndex)
      (marginal (CExpr.selectOf Xe ws hE)
        (Expr.tupleRecord (textLabelCode (plusTDatum X R ex)) (plusRecord X R ex e₀))) z ≠ 0) :
    plusInv hq Xe ws hE words z := by
  unfold plusInv
  exact (𝐓𝐋𝐔).support_subset_textDomain (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ
    (plusTau X R ex) _ _ _ _ _ (fun _ => Finset.mem_univ _) words (textLabelCode (plusTDatum X R ex))
    (plusReaders_le X R ex) _
    (fun ℓ hℓ f => permitted_occIdx_of_twRecord (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws)
      (fun c' _ _ hc => outPC_expandVars (𝐓𝐋𝐔) Xe ws c' hc) hE (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusTwist_lawsAct X R ex)
      (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
      (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) ℓ hℓ f) z hz

/-- The layout of a closed text of the expansion, whose domain is `Inv`. -/
abbrev plusLayout (words : List GroupWordNode) :
    TwistLayout ((plusTDatum X R ex).sortFrame hq Finset.univ)
      (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) :=
  (𝐓𝐋𝐔).textLayout (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) Finset.univ (plusTau X R ex)
    (plusOccTwist Xe ws hE) (fun g => plusPi X R ex (plusOccTwist Xe ws hE g))
    (fun g y => plusPi_spec X R ex _ y) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (occPermitted (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫))
    (fun _ => Finset.mem_univ _) words

/-- The slot operation of the frame of all sorts of the expansion. -/
theorem plusTwistOperation (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) :
    TwistOperation ((plusTDatum X R ex).sortFrame hq Finset.univ) op :=
  routeSortFrame_twistOperation_all (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusLifted_dim_pos X R ex) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (plusLifted_total_old X R ex)
    (plusTD_sorts_read X R ex)

set_option maxHeartbeats 1600000 in
/-- **The layout of the text is closed under the slot operation**: its allowed lists at an occurrence are the stored
lists of the permitted lists of its coupon at the class of its node, with the twist of the coupon there. -/
theorem plusLayout_closed (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (words : List GroupWordNode) :
    (plusTwistOperation hq hmal hop).Closed (plusLayout hq Xe ws hE words) :=
  routeSortFrame_closed_all (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusML X R ex) (plusRD_laws X R ex) hq (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusLifted_dim_pos X R ex) (plusSlotTwist X R ex) hmal hop
    (fun a => (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (plusLifted_total_old X R ex)
    (plusTD_sorts_read X R ex) _
    (fun o => (occCoupon (𝐓𝐋𝐔) Xe ws (EvenProg.outPC (𝐓𝐋𝐔) Xe ws) hE o,
      (𝐓𝐋𝐔).nodeClassAt (plusML X R ex) e₀ (CExpr.selectOf Xe ws hE ((𝐓𝐋𝐔).occIdx e₀ (CExpr.selectOf Xe ws hE) o) : ℕ)))
    (fun _ => rfl)

/-- **(ML3) on `Inv`**: for a product `W` of the lists of the leaves and their inverses in a fixed order (a word of the
free group on the occurrences) and `s` the label at a start or a fixed number, the map `z ↦ W(z)(s(z))` on `Inv`
commutes with `φ`: its value at `φ(z₁, z₂, z₃)` is `φ` of its values at `z₁`, `z₂`, `z₃`. -/
theorem plusInv_ML3 (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (words : List GroupWordNode)
    (W : FreeGroup ℕ) (s : Fin (plusLayout hq Xe ws hE words).starts ⊕ ((plusTDatum X R ex).sortFrame hq Finset.univ).Slot)
    (dflt : (s : Fin (plusLayout hq Xe ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame hq Finset.univ).size ((plusLayout hq Xe ws hE words).code s)))
    {z₁ z₂ z₃ : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q'}
    (h₁ : plusInv hq Xe ws hE words z₁) (h₂ : plusInv hq Xe ws hE words z₂) (h₃ : plusInv hq Xe ws hE words z₃) :
    (plusLayout hq Xe ws hE words).freeLabel W s dflt (TwistLayout.combineAt op z₁ z₂ z₃) =
      op ((plusLayout hq Xe ws hE words).freeLabel W s dflt z₁) ((plusLayout hq Xe ws hE words).freeLabel W s dflt z₂)
        ((plusLayout hq Xe ws hE words).freeLabel W s dflt z₃) := by
  have hr : ∀ z, plusInv hq Xe ws hE words z → ∃ lists pos, (plusLayout hq Xe ws hE words).Reads z lists pos :=
    fun z hz => by
      obtain ⟨lists, pos, h, -⟩ := hz.1
      exact ⟨lists, pos, h⟩
  exact TwistLayout.freeLabel_combine (plusTwistOperation hq hmal hop) ((plusTDatum X R ex).sortFrame_label_injective hq
    Finset.univ) (plusLayout_closed hq Xe ws hE hmal hop words) W s dflt (hr _ h₁) (hr _ h₂) (hr _ h₃)

/-- **(ML4) on `Inv`**: the bijection `a` of the global slots that a product `W` of the lists of the leaves and their
inverses takes at a point `z` of `Inv` (at the lists that `z` reads) commutes with `φ` on the slots of one code:
`a(φ(x₁, x₂, x₃)) = φ(a(x₁), a(x₂), a(x₃))`. -/
theorem plusInv_ML4 (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (words : List GroupWordNode)
    (W : FreeGroup ℕ)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q'}
    (hz : plusInv hq Xe ws hE words z) :
    ∃ lists pos, (plusLayout hq Xe ws hE words).Reads z lists pos ∧
      ∀ x₁ x₂ x₃ x : ((plusTDatum X R ex).sortFrame hq Finset.univ).Slot, x₁.1 = x.1 → x₂.1 = x.1 → x₃.1 = x.1 →
        ((plusTDatum X R ex).sortFrame hq Finset.univ).label x =
          op (((plusTDatum X R ex).sortFrame hq Finset.univ).label x₁)
            (((plusTDatum X R ex).sortFrame hq Finset.univ).label x₂)
            (((plusTDatum X R ex).sortFrame hq Finset.univ).label x₃) →
        ((plusTDatum X R ex).sortFrame hq Finset.univ).label
            (FreeGroup.lift ((plusLayout hq Xe ws hE words).leafOf lists) W x) =
          op (((plusTDatum X R ex).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((plusLayout hq Xe ws hE words).leafOf lists) W x₁))
            (((plusTDatum X R ex).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((plusLayout hq Xe ws hE words).leafOf lists) W x₂))
            (((plusTDatum X R ex).sortFrame hq Finset.univ).label
              (FreeGroup.lift ((plusLayout hq Xe ws hE words).leafOf lists) W x₃)) := by
  obtain ⟨lists, pos, hR, -⟩ := hz.1
  have hinj := (plusTDatum X R ex).sortFrame_label_injective hq Finset.univ
  have hT := plusTwistOperation hq hmal hop
  obtain ⟨l, -, hq4⟩ := TwistLayout.reads_combine hT hinj (plusLayout_closed hq Xe ws hE hmal hop words) hR hR hR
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

variable (k : Fin (plusRD X R ex).signature.coupons) (β : (𝐓𝐋).ExtClass (plusML X R ex))

/-- The permitted lists of a coupon at a class (Section 14.10, 'Permitted lists'). -/
abbrev plusPermitted : Set (plusTDatum X R ex).Perms :=
  (𝐓𝐋).permitted (plusML X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝)
    ((𝐓𝐋).liftedReader (𝐫𝐝) (𝐡𝐫)) k β

/-- The twist of a coupon at a class. -/
abbrev plusCouponTwist : Equiv.Perm (ClassVariant D DL DR C) :=
  nodeTwist (𝐓𝐋).σ ((plusRD X R ex).signature.input k) ((plusRD X R ex).signature.output k) β.lift

/-- The action of a permitted list on the global slots: its stored list with the twist of the coupon. -/
abbrev plusMove (g : (plusTDatum X R ex).Perms) : Equiv.Perm (Σ s, Fin ((plusTDatum X R ex).slots s)) :=
  twSlotList (plusTau X R ex) g (plusCouponTwist k β)

/-- The numbers of a wire: the slots of the sort `s`, as labels. -/
theorem plus_WireRel_eq (s : (plusTDatum X R ex).sorts) :
    WireRel (slotLabel (plusTDatum X R ex) hq) (sortSlots (plusTDatum X R ex) s) =
      SortSlotsRel (plusTDatum X R ex) hq s := by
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
theorem plusMove_mem_iff (s : (plusTDatum X R ex).sorts) (g : (plusTDatum X R ex).Perms)
    (x : Σ s, Fin ((plusTDatum X R ex).slots s)) :
    plusMove k β g x ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s) ↔
      x ∈ sortSlots (plusTDatum X R ex) s := by
  change (plusTau X R ex (plusCouponTwist k β) x).1 = _ ↔ x.1 = s
  rw [plusPi_spec]
  exact (plusPi X R ex _).injective.eq_iff

variable {hq} (hop : PlusFamilyOp X R ex hq op)
include hop

/-- **(ML2), first assertion**: the place-by-place combination of three permitted lists of one leaf is a permitted
list. -/
theorem plus_ML2_permitted {g₁ g₂ g₃ : (plusTDatum X R ex).Perms} (h₁ : g₁ ∈ plusPermitted k β)
    (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β) :
    ∃ g ∈ plusPermitted k β, ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p) :=
  movingNames_M2_permitted (plusPermitted_preserved hq hop k β) h₁ h₂ h₃

/-- **(ML2), the identity**: for three numbers of one wire (slots of one sort), the combined permitted list carries
their combination to the combination of their images. -/
theorem plus_ML2 (s : (plusTDatum X R ex).sorts) {g₁ g₂ g₃ g : (plusTDatum X R ex).Perms}
    (h₁ : g₁ ∈ plusPermitted k β) (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β)
    (hcomb : ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p))
    (i₁ i₂ i₃ i : Fin ((plusTDatum X R ex).slots s))
    (hi : slotLabel (plusTDatum X R ex) hq ⟨s, i⟩ = op (slotLabel (plusTDatum X R ex) hq ⟨s, i₁⟩)
      (slotLabel (plusTDatum X R ex) hq ⟨s, i₂⟩) (slotLabel (plusTDatum X R ex) hq ⟨s, i₃⟩)) :
    slotLabel (plusTDatum X R ex) hq (plusMove k β g ⟨s, i⟩) =
      op (slotLabel (plusTDatum X R ex) hq (plusMove k β g₁ ⟨s, i₁⟩))
        (slotLabel (plusTDatum X R ex) hq (plusMove k β g₂ ⟨s, i₂⟩))
        (slotLabel (plusTDatum X R ex) hq (plusMove k β g₃ ⟨s, i₃⟩)) :=
  permitted_combine_slot (plusActionGraph_preserved hq hop k β s) h₁ h₂ h₃ hcomb i₁ i₂ i₃ i hi

/-- **(ML2), for the inverses**: the inverse of the combined list carries the combination of three slots of the image
sort to the combination of their preimages. -/
theorem plus_ML2_inv (s : (plusTDatum X R ex).sorts) {g₁ g₂ g₃ g : (plusTDatum X R ex).Perms}
    (h₁ : g₁ ∈ plusPermitted k β) (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β)
    (hcomb : ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p))
    {y₁ y₂ y₃ y : Σ s, Fin ((plusTDatum X R ex).slots s)}
    (hy₁ : y₁ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s))
    (hy₂ : y₂ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s))
    (hy₃ : y₃ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s))
    (hyc : slotLabel (plusTDatum X R ex) hq y = op (slotLabel (plusTDatum X R ex) hq y₁)
      (slotLabel (plusTDatum X R ex) hq y₂) (slotLabel (plusTDatum X R ex) hq y₃)) :
    slotLabel (plusTDatum X R ex) hq ((plusMove k β g).symm y) =
      op (slotLabel (plusTDatum X R ex) hq ((plusMove k β g₁).symm y₁))
        (slotLabel (plusTDatum X R ex) hq ((plusMove k β g₂).symm y₂))
        (slotLabel (plusTDatum X R ex) hq ((plusMove k β g₃).symm y₃)) := by
  have hΓ := plusActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := plusSortSlots_preserved hq hop s
  rw [← plus_WireRel_eq] at hW
  exact movingNames_M2_inv ((plusTDatum X R ex).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => plusMove_mem_iff k β s g' x) h₁ h₂ h₃ hcomb hy₁ hy₂ hy₃ hyc

/-- **(ML4), one list**: a permitted list commutes with `φ` on the slots of one sort, onto the slots of the image
sort. -/
theorem plus_ML4_list (hmal : IsMalTsev op) (s : (plusTDatum X R ex).sorts) {g : (plusTDatum X R ex).Perms}
    (hg : g ∈ plusPermitted k β) :
    MovesWire op (slotLabel (plusTDatum X R ex) hq) (sortSlots (plusTDatum X R ex) s)
      (sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s))
      (plusMove k β g) (plusMove k β g) (plusMove k β g) (plusMove k β g) := by
  have hΓ := plusActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  exact movingNames_M4_list hmal ((plusTDatum X R ex).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ
    (fun g' _ x => plusMove_mem_iff k β s g' x) hg

/-- **(ML4), the inverse of one list**: the inverse of a permitted list commutes with `φ` on the slots of the image
sort. -/
theorem plus_ML4_inv (hmal : IsMalTsev op) (s : (plusTDatum X R ex).sorts) {g : (plusTDatum X R ex).Perms}
    (hg : g ∈ plusPermitted k β) :
    MovesWire op (slotLabel (plusTDatum X R ex) hq)
      (sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s)) (sortSlots (plusTDatum X R ex) s)
      (plusMove k β g).symm (plusMove k β g).symm (plusMove k β g).symm (plusMove k β g).symm := by
  have hΓ := plusActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := plusSortSlots_preserved hq hop s
  rw [← plus_WireRel_eq] at hW
  exact movingNames_M4_inv hmal ((plusTDatum X R ex).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => plusMove_mem_iff k β s g' x) hg

/-- **(ML2) as a move**: three permitted lists of one leaf and their combination move the slots of a sort onto the
slots of the image sort compatibly with `φ`. -/
theorem plus_ML2_move (s : (plusTDatum X R ex).sorts) {g₁ g₂ g₃ g : (plusTDatum X R ex).Perms}
    (h₁ : g₁ ∈ plusPermitted k β) (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β)
    (hg : g ∈ plusPermitted k β)
    (hcomb : ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (plusTDatum X R ex) hq) (sortSlots (plusTDatum X R ex) s)
      (sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s))
      (plusMove k β g₁) (plusMove k β g₂) (plusMove k β g₃) (plusMove k β g) := by
  have hΓ := plusActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  exact movesWire_list ((plusTDatum X R ex).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ
    (fun g' _ x => plusMove_mem_iff k β s g' x) h₁ h₂ h₃ hg hcomb

/-- **(ML2) for the inverses, as a move.** -/
theorem plus_ML2_move_inv (s : (plusTDatum X R ex).sorts) {g₁ g₂ g₃ g : (plusTDatum X R ex).Perms}
    (h₁ : g₁ ∈ plusPermitted k β) (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β)
    (hg : g ∈ plusPermitted k β)
    (hcomb : ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (plusTDatum X R ex) hq)
      (sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s)) (sortSlots (plusTDatum X R ex) s)
      (plusMove k β g₁).symm (plusMove k β g₂).symm (plusMove k β g₃).symm (plusMove k β g).symm := by
  have hΓ := plusActionGraph_preserved hq hop k β s
  replace hΓ := graphRel_preserved_of_actionGraph hΓ
  have hW := plusSortSlots_preserved hq hop s
  rw [← plus_WireRel_eq] at hW
  exact movesWire_inv ((plusTDatum X R ex).slotBlock_injective hq) (slotLabel_injective _ hq) hΓ hW
    (fun g' _ x => plusMove_mem_iff k β s g' x) h₁ h₂ h₃ hg hcomb

/-- **(ML5)**: two permitted lists of one leaf that agree at one slot of a sort agree at every slot of that sort. -/
theorem plus_ML5 (hmal : IsMalTsev op) (s : (plusTDatum X R ex).sorts) {g h : (plusTDatum X R ex).Perms}
    (hg : g ∈ plusPermitted k β) (hh : h ∈ plusPermitted k β) (a : Fin ((plusTDatum X R ex).slots s))
    (hagree : plusMove k β g ⟨s, a⟩ = plusMove k β h ⟨s, a⟩) (b : Fin ((plusTDatum X R ex).slots s)) :
    plusMove k β g ⟨s, b⟩ = plusMove k β h ⟨s, b⟩ :=
  permitted_eq_on_sort hmal (plusActionGraph_preserved hq hop k β s) hg hh a hagree b

end Lists

/-! ## (ML3), (ML4): products of permitted lists and their inverses -/

section Products

/-- A factor of a product: a permitted list of a coupon at a class, or its inverse, acting on the global slots. -/
def plusFactor (k : Fin (plusRD X R ex).signature.coupons) (β : (𝐓𝐋).ExtClass (plusML X R ex)) (inv : Bool)
    (g : (plusTDatum X R ex).Perms) : (Σ s, Fin ((plusTDatum X R ex).slots s)) → Σ s, Fin ((plusTDatum X R ex).slots s) :=
  if inv then (plusMove k β g).symm else plusMove k β g

/-- The sort to which a factor carries the slots of `s`; it depends on the product alone, not on the lists. -/
def plusFactorSort (k : Fin (plusRD X R ex).signature.coupons) (β : (𝐓𝐋).ExtClass (plusML X R ex)) (inv : Bool)
    (s : (plusTDatum X R ex).sorts) : (plusTDatum X R ex).sorts :=
  if inv then (plusPi X R ex (plusCouponTwist k β)).symm s else plusPi X R ex (plusCouponTwist k β) s

variable {hq} (hop : PlusFamilyOp X R ex hq op)
include hop

/-- **One factor of a product moves its sort compatibly with `φ`**: the factor at three points and at their
combination, the lists at the combination being the combined lists (ML2). -/
theorem plusFactor_moves (k : Fin (plusRD X R ex).signature.coupons) (β : (𝐓𝐋).ExtClass (plusML X R ex))
    (inv : Bool) (s : (plusTDatum X R ex).sorts) {g₁ g₂ g₃ g : (plusTDatum X R ex).Perms}
    (h₁ : g₁ ∈ plusPermitted k β) (h₂ : g₂ ∈ plusPermitted k β) (h₃ : g₃ ∈ plusPermitted k β)
    (hg : g ∈ plusPermitted k β)
    (hcomb : ∀ p, (plusTDatum X R ex).slotBlock hq g p =
      op ((plusTDatum X R ex).slotBlock hq g₁ p) ((plusTDatum X R ex).slotBlock hq g₂ p)
        ((plusTDatum X R ex).slotBlock hq g₃ p)) :
    MovesWire op (slotLabel (plusTDatum X R ex) hq) (sortSlots (plusTDatum X R ex) s)
      (sortSlots (plusTDatum X R ex) (plusFactorSort k β inv s))
      (plusFactor k β inv g₁) (plusFactor k β inv g₂) (plusFactor k β inv g₃) (plusFactor k β inv g) := by
  cases inv
  · exact plus_ML2_move k β hop s h₁ h₂ h₃ hg hcomb
  · have key := plus_ML2_move_inv k β hop ((plusPi X R ex (plusCouponTwist k β)).symm s) h₁ h₂ h₃ hg hcomb
    rw [Equiv.apply_symm_apply] at key
    exact key

/-- **(ML3)**: a product of permitted lists of leaves and of their inverses, in a fixed order, read value by value,
commutes with `φ`. The factor `j` is a list of the coupon `k j` at the class `β j` (its inverse when `inv j`); the
sorts `w` through which the product passes are fixed by the product alone. At three points, whose lists at the
leaves are `g₁`, `g₂`, `g₃`, and at their combination, whose lists are the combined lists `g` (ML2), the four values of
the product move the slots of `w 0` onto the slots of the last sort, and the value at the combination of three slots is
the combination of the three values. A start is a slot of `w 0`; a fixed number is the case of three equal slots. -/
theorem plus_ML3 (r : ℕ) (k : Fin r → Fin (plusRD X R ex).signature.coupons)
    (β : ∀ j, (𝐓𝐋).ExtClass (plusML X R ex)) (inv : Fin r → Bool) (w : Fin (r + 1) → (plusTDatum X R ex).sorts)
    (hw : ∀ j, w j.succ = plusFactorSort (k j) (β j) (inv j) (w j.castSucc))
    (g₁ g₂ g₃ g : Fin r → (plusTDatum X R ex).Perms) (h₁ : ∀ j, g₁ j ∈ plusPermitted (k j) (β j))
    (h₂ : ∀ j, g₂ j ∈ plusPermitted (k j) (β j)) (h₃ : ∀ j, g₃ j ∈ plusPermitted (k j) (β j))
    (hg : ∀ j, g j ∈ plusPermitted (k j) (β j))
    (hcomb : ∀ j p, (plusTDatum X R ex).slotBlock hq (g j) p =
      op ((plusTDatum X R ex).slotBlock hq (g₁ j) p) ((plusTDatum X R ex).slotBlock hq (g₂ j) p)
        ((plusTDatum X R ex).slotBlock hq (g₃ j) p))
    {x₁ x₂ x₃ x : Σ s, Fin ((plusTDatum X R ex).slots s)} (hx₁ : x₁.1 = w 0) (hx₂ : x₂.1 = w 0) (hx₃ : x₃.1 = w 0)
    (hx : x.1 = w 0)
    (e : slotLabel (plusTDatum X R ex) hq x = op (slotLabel (plusTDatum X R ex) hq x₁)
      (slotLabel (plusTDatum X R ex) hq x₂) (slotLabel (plusTDatum X R ex) hq x₃)) :
    (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x).1 = w (Fin.last r) ∧
    slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x) =
      op (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₁ j)) x₁))
        (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₂ j)) x₂))
        (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₃ j)) x₃)) := by
  have hm := MovesWire.chain (op := op) (enc := slotLabel (plusTDatum X R ex) hq) r
    (fun j => sortSlots (plusTDatum X R ex) (w j)) _ _ _ _ (fun j => by
      have := plusFactor_moves hop (k j) (β j) (inv j) (w j.castSucc) (h₁ j) (h₂ j) (h₃ j) (hg j) (hcomb j)
      rw [← hw j] at this
      exact this)
  exact ⟨hm.maps x hx, movingNames_M3 hm hx₁ hx₂ hx₃ hx e⟩

/-- **(ML4)**: every product of permitted lists of leaves and of their inverses, in a fixed order, commutes with `φ`
on the slots of one sort: `a(φ(x₁, x₂, x₃)) = φ(a(x₁), a(x₂), a(x₃))`. -/
theorem plus_ML4 (hmal : IsMalTsev op) (r : ℕ) (k : Fin r → Fin (plusRD X R ex).signature.coupons)
    (β : ∀ j, (𝐓𝐋).ExtClass (plusML X R ex)) (inv : Fin r → Bool) (w : Fin (r + 1) → (plusTDatum X R ex).sorts)
    (hw : ∀ j, w j.succ = plusFactorSort (k j) (β j) (inv j) (w j.castSucc))
    (g : Fin r → (plusTDatum X R ex).Perms) (hg : ∀ j, g j ∈ plusPermitted (k j) (β j))
    {x₁ x₂ x₃ x : Σ s, Fin ((plusTDatum X R ex).slots s)} (hx₁ : x₁.1 = w 0) (hx₂ : x₂.1 = w 0) (hx₃ : x₃.1 = w 0)
    (hx : x.1 = w 0)
    (e : slotLabel (plusTDatum X R ex) hq x = op (slotLabel (plusTDatum X R ex) hq x₁)
      (slotLabel (plusTDatum X R ex) hq x₂) (slotLabel (plusTDatum X R ex) hq x₃)) :
    slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x) =
      op (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₁))
        (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₂))
        (slotLabel (plusTDatum X R ex) hq (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₃)) :=
  (plus_ML3 hop r k β inv w hw g g g g hg hg hg hg
    (fun j p => (malTsev_idem hmal ((plusTDatum X R ex).slotBlock hq (g j) p)).symm) hx₁ hx₂ hx₃ hx e).2

end Products

end SymPlGH.Paper.MovingNames
