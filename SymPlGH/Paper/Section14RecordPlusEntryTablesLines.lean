module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteFullRowBank

/-!
# The Morita lines of the typed datum of the expansion

The typed datum of the expansion `D⁺` (`plusTD`) has the frame, the typed names and the readers of the typed datum of
the route, with the typed coupons of the datum of the expansion (Section 14.10, 'Lifts and names', 'The number field').
Its letter lines are the reference lines moved by the changes of coordinates of the letters, so they lie in the field of
the letters (`plusTD_letterLines`); in that field the typed datum has Morita lines whose lines are the orientations of
the old letters, total at both ends (`plusTD_exists_moritaLines`). One such choice is fixed (`plusML`), with its line
letters (`plusML_isLine`), the line test of the old letters at every lift (`plusML_lineOld`), its lines with
multiplicities (`plusMLs`) and word lines (`plusWL`). The typed letters and their readers are twisted by the copy
reorders (`plusTD_twistsLetters`, `plusTD_twistsReaders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-! ## The letter lines -/

/-- **The letter lines of the typed datum of the expansion lie in the field of the letters**: the reference lines moved
by the changes of coordinates of the letters. -/
theorem plusTD_letterLines :
    ∃ (U : (plusTD X R ex).complexData.ReferenceUnits) (M : (plusTD X R ex).complexData.LetterLines U),
      ∀ z ∈ ComplexRecordData.moritaEntries U M, z ∈ routeRange X :=
  typedDatumAt_exists_movedLines X (routeLetters X) (routeRefLetters X)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic 0 Fin.elim0 Fin.elim0 (routeRefLetters X).K.isAlgebraic_complexEmbedding
    (routeRefUnits X) (routeRefLines X) (routeRange X).toSubring
    (fun _ hz => mem_routeRange_of_refValues X (Finset.mem_union_left _ hz)) (letterMoveAt_mem X)
    (fun j p q => ComplexRecordData.mem_algebraicImage_of_isAlgebraic
      (routeRange_isAlgebraic X (letterMoveAt_mem X j p q)))

/-- **The letters of the typed datum of the expansion read as lines are two-sided lines**: the readers of the typed
names have the letter facts. -/
theorem plusTD_twoSidedLine (U : (plusTD X R ex).complexData.ReferenceUnits)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a) :
    ComplexRecordData.TwoSidedLine U a := by
  have facts := (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (nameOf a)).facts (orientOf a) ha
  exact evenTwoSidedLine (plusTD X R ex).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (plusTD X R ex).dim
    (plusTD X R ex).letterCarrier dualAt (plusTD X R ex).full (routeTDPoint X R)
    (((plusTD X R ex).inputs.withReading _ (plusTD X R ex).sort (plusTD X R ex).resolution.ι
      (ComplexRecordData.minimalRow ((plusTD X R ex).family.compMulOf (plusTD X R ex).sort
        (plusTD X R ex).resolution.ι)
        ((plusTD X R ex).resolution.ιᴴ *ᵥ (plusTD X R ex).family.frameUnit (plusTD X R ex).sort)
        (plusTD X R ex).rootReading)).withRoot (plusTD X R ex).root)
    (plusTD X R ex).letterReader (plusTD X R ex).complexData_laws U a facts.1 facts.2.1 facts.2.2

/-- **The readers of the line letters of the typed datum of the expansion have projections of trace one.** -/
theorem plusTD_reader_trace (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf a]).1 ∈
      (routeTable X R).oldLetters) :
    ∀ x, (((plusTD X R ex).letterReader a).proj x).trace = 1 :=
  LabelledName.typed_reader_trace
    (routeLabelledName X R _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)))
    (routeLabelledName_traces X R _ _ ha).1 (routeLabelledName_traces X R _ _ ha).2
    (typedLift (ClassVariant D DL DR C)
      (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf a]).2) (orientOf a)

/-- **Every block on the left of the selected piece of a line letter is met.** -/
theorem plusTD_mult_row (U : (plusTD X R ex).complexData.ReferenceUnits)
    (M : (plusTD X R ex).complexData.LetterLines U)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a)
    (i : Fin ((plusTD X R ex).complexData.slots ((plusTD X R ex).complexData.letterSort a))) (b : Fin U.blocks) :
    ∃ c, 0 < M.mult a i b c := by
  set S := (plusTD X R ex).family.slotPointed (plusTD X R ex).resolution (plusTD X R ex).full (routeTDPoint X R)
    ((plusTD X R ex).inputs.letterSort a)
  have hsum : ∑ x, slotIdem (plusTD X R ex).resolution ((plusTD X R ex).inputs.letterSort a) i x =
      (plusTD X R ex).complexData.unit :=
    funext fun t => (Finset.sum_apply t _ _).trans (S.unit i t)
  exact M.mult_row_of_actionForms (plusTD X R ex).complexData_laws a i
    (slotIdem (plusTD X R ex).resolution ((plusTD X R ex).inputs.letterSort a) i)
    ((plusTD X R ex).letterReader a).proj hsum
    (plusTD_reader_trace X R ex a ((routeTD_isLine_iff X R a).mp ha)) rfl b

/-- **The line letters of the typed datum of the expansion are total lines.** -/
theorem plusTD_mult_total (U : (plusTD X R ex).complexData.ReferenceUnits)
    (M : (plusTD X R ex).complexData.LetterLines U)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a)
    (i : Fin ((plusTD X R ex).complexData.slots ((plusTD X R ex).complexData.letterSort a))) (c : Fin U.blocks) :
    ∃ b, 0 < M.mult a i b c :=
  M.mult_total_of_rows (plusTD_twoSidedLine X R ex U a ha) i (plusTD_mult_row X R ex U M a ha i) c

/-- **The Morita lines of the typed datum of the expansion in the field of the letters**: lines at the orientations of
the typed names read as lines, total at both ends. -/
theorem plusTD_exists_moritaLines :
    ∃ ML : MoritaLines (plusTDatum X R ex) (plusTD_laws X R ex),
      ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
        (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)) ∧
      (∀ a, ML.isLine a → ∀ i c, ∃ b, 0 < ML.mult a i b c) ∧ ∀ a, ML.isLine a → ∀ i b, ∃ c, 0 < ML.mult a i b c := by
  obtain ⟨U, M, hM⟩ := plusTD_letterLines X R ex
  exact ⟨M.toMoritaLinesOfTwoSided (routeLetters X).K (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb _
    (plusTD_twoSidedLine X R ex U) (fun z hz => rangeSection_spec _ (hM z hz)) (plusTD_laws X R ex), rfl,
    fun a ha i c => plusTD_mult_total X R ex U M a ha i c, fun a ha i b => plusTD_mult_row X R ex U M a ha i b⟩

/-! ## The chosen lines -/

/-- **The Morita lines of the typed datum of the expansion**, chosen once. -/
def plusML : MoritaLines (plusTDatum X R ex) (plusTD_laws X R ex) :=
  Classical.choose (plusTD_exists_moritaLines X R ex)

theorem plusML_size_pos : ∀ b, 0 < (plusML X R ex).size b :=
  (plusML X R ex).size_pos

/-- **The lines of the expansion are the orientations of the typed names read as lines.** -/
theorem plusML_isLine :
    (plusML X R ex).isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)) :=
  (Classical.choose_spec (plusTD_exists_moritaLines X R ex)).1

theorem plusML_col : ∀ x, (plusML X R ex).isLine x → ∀ i c, ∃ b, 0 < (plusML X R ex).mult x i b c :=
  (Classical.choose_spec (plusTD_exists_moritaLines X R ex)).2.1

theorem plusML_row : ∀ x, (plusML X R ex).isLine x → ∀ i b, ∃ c, 0 < (plusML X R ex).mult x i b c :=
  (Classical.choose_spec (plusTD_exists_moritaLines X R ex)).2.2

/-- **The lines of the expansion are closed under the dual.** -/
theorem plusML_isLine_dual (j : Fin (plusTDatum X R ex).letters) (hj : (plusML X R ex).isLine j) :
    (plusML X R ex).isLine ((plusTDatum X R ex).dual j) := by
  rw [plusML_isLine] at hj ⊢
  exact routeTD_isLine_dual X R j hj

/-- **The lines with multiplicities of the selected words of the expansion.** -/
abbrev plusMLs : MultLines (plusML X R ex) (plusML_size_pos X R ex) :=
  (plusML X R ex).multLines (plusML_size_pos X R ex)

/-- **The word lines of the selected words of the expansion.** -/
abbrev plusWL : WordLines (plusML X R ex) :=
  (plusMLs X R ex).toWordLines

/-! ## The twists of the typed letters -/

/-- **The typed letters of the expansion are twisted by the copy reorders.** -/
theorem plusTD_twistsLetters (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (hcons : ∀ n, s (n, false) = tablePerm D DL DR C X.fixed X.finite (n, false))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) :
    TwistsLetters (plusTwist X R ex)
      (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s)
      (plusTD_laws X R ex) :=
  typedTwist_twistsLetters (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s hcons mate (plusTD_rangeSection X R ex) (plusTD_laws X R ex)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

/-- **The readers of the typed letters of the expansion are twisted by the copy reorders**, at every count of the
readers of the untyped letters. -/
theorem plusTD_twistsReaders (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, (plusTDatum X R ex).readerCount
      ((routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s).lo l a) =
        readers a) :
    TwistsReaders (plusTwist X R ex)
      (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s)
      readers hreaders :=
  twistsReaders_congr (typedTwist_twistsReaders (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) s (plusTD_rangeSection X R ex)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))

end SymPlGH.Paper.Section14Record
