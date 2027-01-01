module

public import SymPlGH.Even.Direct.NamesMoved
public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Even.Direct.Even.EvenRouteNames
public import SymPlGH.Evaluation.Odd.Record.MultLinesWords
public import SymPlGH.Evaluation.Odd.Record.TypedAlphabet
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Evaluation.Odd.Record.LetterLinesTotal

/-!
# The lines of the typed datum of the route in the field of its letters

Lemma 13.23 (the reader ranges as sums of matrix bimodules over the reference), Lemma 14.37 (coordinates in one
fixed number field `FF`, closed under conjugation and containing every fixed constant), Section 13 and Lemma 14.37.

The letter lines of the typed datum of the route are the letter lines of the datum in the reference coordinates
(`routeRefLines`) moved by the changes `J_kᴴ J⁰_k` between the coordinates of the letters of the route and the
reference ones (`typedDatumAt_exists_movedLines`). Their numbers are those of the reference lines, fixed before the
letters, and the coordinates of the two choices of letters, so they lie in the field of the letters
(`routeTD_letterLines`). In that field the lifted typed datum has Morita lines whose lines are the orientations of the
old letters (`routeTD_exists_moritaLines`, `routeTD_isLine_iff`, `routeTD_lineTest_old`), the lines with
multiplicities of every selected word and the word lines of the partial bijections (`routeTD_exists_multLines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The changes of coordinates in the field of the letters -/

/-- The numbers of the field of the letters are algebraic. -/
theorem routeRange_isAlgebraic {z : ℂ} (hz : z ∈ routeRange X) : IsAlgebraic ℚ z := by
  obtain ⟨x, rfl⟩ := hz
  exact (routeLetters X).K.isAlgebraic_complexEmbedding x

omit [Nonempty (Fin q)] [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The identity coordinates of a physical letter have the entries `0` and `1`. -/
theorem physicalChange_mem (S : Subfield ℂ) {n : ℕ} (h : n = q) (a : Fin n) (b : Fin q) :
    physicalChange h a b ∈ S := by
  unfold physicalChange
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

/-- **The changes of coordinates of the letters of the route lie in the field of its letters** (for
Lemma 14.32): at a key
the change is `J_kᴴ J⁰_k`, with the coordinates `J` of the letters of the route and the reference coordinates `J⁰`
among the numbers fixed before the letters; at the strands and the host it is the identity. -/
theorem letterMoveAt_mem (j : Fin (2 * (typedNames (ClassVariant D DL DR C) (tableNames DL C)).length)) (p q) :
    letterMoveAt (routeLetters X) (routeRefLetters X) j p q ∈ routeRange X := by
  have hS := starClosed_routeRange X
  have star_mem : ∀ z ∈ routeRange X, star z ∈ routeRange X := fun z hz => by
    simpa only [starRingEnd_apply] using hS z hz
  have hJ₀ : ∀ k y i, letterJ (routeRefLetters X) k y i ∈ routeRange X := fun k y i =>
    mem_routeRange_of_refValues X (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨(y, i), Finset.mem_univ _, rfl⟩⟩))
  have hkey : ∀ k a b, (letterChange (routeLetters X) k * (letterChange (routeRefLetters X) k)ᴴ) a b ∈
      routeRange X := by
    intro k a b
    rw [letterChange_mul_conjTranspose, Matrix.mul_apply]
    refine Subfield.sum_mem _ fun y _ => Subfield.mul_mem _ ?_ (hJ₀ _ _ _)
    rw [Matrix.conjTranspose_apply]
    exact star_mem _ (letterJ_mem X _ _ _)
  have hmove : ∀ n hn p q, nameMoveAt (routeLetters X) (routeRefLetters X) n hn p q ∈ routeRange X := by
    intro n hn p q
    unfold nameMoveAt
    split_ifs with h
    · exact hkey _ _ _
    · rw [Matrix.mul_apply]
      refine Subfield.sum_mem _ fun y _ => Subfield.mul_mem _ (physicalChange_mem _ _ _ _) ?_
      rw [Matrix.conjTranspose_apply]
      exact star_mem _ (physicalChange_mem _ _ _ _)
  unfold letterMoveAt
  cases orientOf j
  · exact hmove _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)) p q
  · exact star_mem _ (hmove _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)) p q)

/-! ## The letter lines and the Morita lines -/

variable (R : RouteTyping)

/-- **The letter lines of the typed datum of the route lie in the field of its letters** (for Lemma 14.32): the
reference lines moved by the changes of coordinates of the letters. -/
theorem routeTD_letterLines :
    ∃ (U : (routeTD X R).complexData.ReferenceUnits) (M : (routeTD X R).complexData.LetterLines U),
      ∀ z ∈ ComplexRecordData.moritaEntries U M, z ∈ routeRange X :=
  typedDatumAt_exists_movedLines X (routeLetters X) (routeRefLetters X)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic 0 Fin.elim0 Fin.elim0 (routeRefLetters X).K.isAlgebraic_complexEmbedding
    (routeRefUnits X) (routeRefLines X) (routeRange X).toSubring
    (fun _ hz => mem_routeRange_of_refValues X (Finset.mem_union_left _ hz)) (letterMoveAt_mem X)
    (fun j p q => ComplexRecordData.mem_algebraicImage_of_isAlgebraic
      (routeRange_isAlgebraic X (letterMoveAt_mem X j p q)))

/-- **The letters of the typed datum read as lines are two-sided lines** (Lemma 13.23): the readers of
the typed names have the letter facts. -/
theorem routeTD_twoSidedLine (U : (routeTD X R).complexData.ReferenceUnits)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a) :
    ComplexRecordData.TwoSidedLine U a := by
  have facts := (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (nameOf a)).facts (orientOf a) ha
  exact evenTwoSidedLine (routeTD X R).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (routeTD X R).dim
    (routeTD X R).letterCarrier dualAt (routeTD X R).full (routeTDPoint X R)
    (((routeTD X R).inputs.withReading _ (routeTD X R).sort (routeTD X R).resolution.ι
      (ComplexRecordData.minimalRow ((routeTD X R).family.compMulOf (routeTD X R).sort (routeTD X R).resolution.ι)
        ((routeTD X R).resolution.ιᴴ *ᵥ (routeTD X R).family.frameUnit (routeTD X R).sort)
        (routeTD X R).rootReading)).withRoot (routeTD X R).root)
    (routeTD X R).letterReader (routeTD X R).complexData_laws U a facts.1 facts.2.1 facts.2.2

/-! ## The line letters -/

/-- **The labelled name of a key reads both orientations as lines** (Lemma 13.23). -/
theorem routeKeyLabelledName_isLine_true (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) :
    (routeKeyLabelledName X k).isLine o := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;> cases o <;> trivial

/-- **A name of the route reads its orientations as lines exactly when it is an old letter** (Lemma 13.23): the rails
and the host read neither as lines. -/
theorem routeLabelledName_isLine_iff (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (o : Bool) :
    (routeLabelledName X R n hn).isLine o ↔ n ∈ (routeTable X R).oldLetters := by
  unfold routeLabelledName
  split_ifs with h hR
  · exact iff_of_true (LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => N.isLine o)
      (routeKeyLabelledName_isLine_true X _ o)) h
  · exact iff_of_false (LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => ¬ N.isLine o) (by cases o <;> exact id)) h
  · exact iff_of_false (LabelledName.cast_prop _ _ _ _ (fun _ _ _ N => ¬ N.isLine o) (by cases o <;> exact id)) h

/-- **The line letters of the typed datum of the route are the typed letters of the old letters** (Lemma 13.23). -/
theorem routeTD_isLine_iff (j : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) :
    EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
        (routeNameSort X) (routeLabelledName X R)) j ↔
      (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf j]).1 ∈
        (routeTable X R).oldLetters := by
  unfold EvenDatumCore.nameIsLine typedNameCarriers
  rw [LabelledName.typed_isLine]
  exact routeLabelledName_isLine_iff X R _ _ _

/-- The untyped name of the typed letter of a letter of the names at any lift is the name of the letter. -/
theorem routeTD_name_lo (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (x : Letter)
    (hx : x.1 ∈ (routeKeyData X R).names) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf
      ((routeTD X R).lo (typedLetter s x l))]).1 = x.1 := by
  have hm : (typedLetter s x l).1 ∈ typedNames (ClassVariant D DL DR C) (routeKeyData X R).names :=
    typedName_mem (ClassVariant D DL DR C) hx _
  have h : (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).idxOf (typedLetter s x l).1 <
      (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length := List.idxOf_lt_length_iff.mpr hm
  have hi : (routeTD X R).nameIdx (typedLetter s x l).1 = ⟨_, h⟩ := by
    simp [EvenDatumCore.nameIdx, h]
  have e : (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf
      ((routeTD X R).lo (typedLetter s x l))] = (typedLetter s x l).1 := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, hi]
    exact List.getElem_idxOf h
  rw [e]
  exact typedName_name (ClassVariant D DL DR C) x.1 _

/-! ## The readers of the old letters and the totality of the lines -/

omit [Nonempty (Fin q)] [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- A diagonal reader moved by an isometry has projections of trace one. -/
theorem unitaryConj_diagonalReaderOf_trace {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Z] [DecidableEq Z] (V : Matrix Y' Y ℂ) (iso : Vᴴ * V = 1) (e : Z ≃ Y) (x : Z) :
    (unitaryConj V (embeddedOperator (diagonalReaderOf e) x)).trace = 1 := by
  rw [unitaryConj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  simp [Matrix.trace, embeddedOperator_diagonalReaderOf]

/-- **The readers of the labelled name of a key have projections of trace one** (for Lemma 14.32):
the atom readers of a current and of its dual and the class readers of a carrier and of its mate are
diagonal readers on bijections, moved to the coordinates of the letter. -/
theorem routeKeyLabelledName_traces (k : EntranceTableKey D period phasePeriod DL DR) :
    (∀ x, ((routeKeyLabelledName X k).reader.proj x).trace = 1) ∧
      ∀ x, ((routeKeyLabelledName X k).readerDual.proj x).trace = 1 := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;>
  exact ⟨fun _ => unitaryConj_diagonalReaderOf_trace _ (letterChange_iso _ _) _ _,
    fun _ => unitaryConj_diagonalReaderOf_trace _ (map_star_iso' _ (letterChange_iso _ _)) _ _⟩

omit [Nonempty (Fin q)] [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The readers of the typed names of a labelled name have the projections of its readers. -/
theorem LabelledName.typed_reader_trace {V : Type} [Fintype V] [DecidableEq V] {F₀ : CodeFamily EntranceCode} {n : ℕ}
    {σ : Equiv.Perm V} {s₀ : LocalCode V} (N : LabelledName F₀ n σ s₀) (h₁ : ∀ x, (N.reader.proj x).trace = 1)
    (h₂ : ∀ x, (N.readerDual.proj x).trace = 1) (l : Equiv.Perm V) (o : Bool) :
    ∀ x, (((N.typed l).reader o).proj x).trace = 1 := by
  cases s₀ <;> cases o
  · exact h₁
  · exact h₂
  · exact h₁
  · exact h₂

/-- **The readers of the old letters of the route have projections of trace one** (Lemma 13.23). -/
theorem routeLabelledName_traces (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (h : n ∈ (routeTable X R).oldLetters) :
    (∀ x, ((routeLabelledName X R n hn).reader.proj x).trace = 1) ∧
      ∀ x, ((routeLabelledName X R n hn).readerDual.proj x).trace = 1 := by
  unfold routeLabelledName
  rw [dite_eq_left h]
  exact LabelledName.cast_prop _ _ _ _
    (fun _ _ _ N => (∀ x, (N.reader.proj x).trace = 1) ∧ ∀ x, (N.readerDual.proj x).trace = 1)
    (routeKeyLabelledName_traces X _)

/-- **The readers of the line letters of the typed datum have projections of trace one** (Section 13: the `E_j` are
the physical reader projections of rank one). -/
theorem routeTD_reader_trace (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf a]).1 ∈
      (routeTable X R).oldLetters) :
    ∀ x, (((routeTD X R).letterReader a).proj x).trace = 1 :=
  LabelledName.typed_reader_trace
    (routeLabelledName X R _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)))
    (routeLabelledName_traces X R _ _ ha).1 (routeLabelledName_traces X R _ _ ha).2
    (typedLift (ClassVariant D DL DR C)
      (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf a]).2) (orientOf a)

/-- **Every block on the left of the selected piece of a line letter is met** (Sections 13 and 14: the
multiplicity of a left block is `∑_j rank H_ij = d`, `m d = d`): the selected piece at every slot of the reader of a
line letter meets every simple block at its left end. -/
theorem routeTD_mult_row (U : (routeTD X R).complexData.ReferenceUnits) (M : (routeTD X R).complexData.LetterLines U)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a)
    (i : Fin ((routeTD X R).complexData.slots ((routeTD X R).complexData.letterSort a))) (b : Fin U.blocks) :
    ∃ c, 0 < M.mult a i b c := by
  set S := (routeTD X R).family.slotPointed (routeTD X R).resolution (routeTD X R).full (routeTDPoint X R)
    ((routeTD X R).inputs.letterSort a)
  have hsum : ∑ x, slotIdem (routeTD X R).resolution ((routeTD X R).inputs.letterSort a) i x =
      (routeTD X R).complexData.unit :=
    funext fun t => (Finset.sum_apply t _ _).trans (S.unit i t)
  exact M.mult_row_of_actionForms (routeTD X R).complexData_laws a i
    (slotIdem (routeTD X R).resolution ((routeTD X R).inputs.letterSort a) i)
    ((routeTD X R).letterReader a).proj hsum (routeTD_reader_trace X R a ((routeTD_isLine_iff X R a).mp ha)) rfl b

/-- **The line letters of the typed datum of the route are total lines** (for Lemma 14.32): the selected piece
at every slot of the reader of a line letter is a bijection between all the simple blocks at its two ends; every block
on the right is met. -/
theorem routeTD_mult_total (U : (routeTD X R).complexData.ReferenceUnits) (M : (routeTD X R).complexData.LetterLines U)
    (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (ha : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) a)
    (i : Fin ((routeTD X R).complexData.slots ((routeTD X R).complexData.letterSort a))) (c : Fin U.blocks) :
    ∃ b, 0 < M.mult a i b c :=
  M.mult_total_of_rows (routeTD_twoSidedLine X R U a ha) i (routeTD_mult_row X R U M a ha i) c

/-- **The Morita lines of the typed datum of the route in the field of its letters** (Lemmas 13.23 and 14.37): the
lifted typed datum has Morita lines whose lines are the orientations of the typed names read as lines, and these are
total lines: the selected piece at every slot meets every block at each of its two ends. -/
theorem routeTD_exists_moritaLines :
    ∃ ML : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (routeTD_laws X R),
      ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
        (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)) ∧
      (∀ a, ML.isLine a → ∀ i c, ∃ b, 0 < ML.mult a i b c) ∧ ∀ a, ML.isLine a → ∀ i b, ∃ c, 0 < ML.mult a i b c := by
  obtain ⟨U, M, hM⟩ := routeTD_letterLines X R
  exact ⟨M.toMoritaLinesOfTwoSided (routeLetters X).K (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeTD_rangeSection X R) (routeLetters X).conj_emb _
    (routeTD_twoSidedLine X R U) (fun z hz => rangeSection_spec _ (hM z hz)) (routeTD_laws X R), rfl,
    fun a ha i c => routeTD_mult_total X R U M a ha i c, fun a ha i b => routeTD_mult_row X R U M a ha i b⟩

/-- **The lines of the selected words of the typed datum of the route in the field of its letters**
(Lemmas 13.23 and 14.37): Morita lines whose lines are the orientations of the old letters, total
on these, the lines with multiplicities of every selected word, and the word lines of the partial bijections, which on
words of line letters are the lines with multiplicities at their only index, with the same norms. -/
theorem routeTD_exists_multLines :
    ∃ ML : MoritaLines ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (routeTD_laws X R),
      ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
        (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)) ∧
      (∀ a, ML.isLine a → ∀ i c, ∃ b, 0 < ML.mult a i b c) ∧
      (∀ a, ML.isLine a → ∀ i b, ∃ c, 0 < ML.mult a i b c) ∧
      ∃ MLs : MultLines ML ML.size_pos, ∃ W : WordLines ML,
        ∀ sw : SelWord ((routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)),
          (∀ x ∈ sw, ML.isLine x.1) → ∀ (b c : Fin ML.blocks) (ι : ML.MIdx sw b c),
            (∀ j k, W.line sw b c j k = ML.mline ML.size_pos sw b c ι j k) ∧ W.norm sw c = MLs.norm sw b c ι := by
  obtain ⟨ML, hML, htot, hrow⟩ := routeTD_exists_moritaLines X R
  exact ⟨ML, hML, htot, hrow, ML.multLines ML.size_pos, (ML.multLines ML.size_pos).toWordLines, fun sw hl b c ι =>
    ⟨fun j k => (ML.multLines ML.size_pos).toWordLines_line sw hl b c ι j k,
      (ML.multLines ML.size_pos).toWordLines_norm sw hl b c ι⟩⟩

variable {X R} {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
  {laws : ((routeTD X R).datum f conj).Laws} (ML : MoritaLines ((routeTD X R).datum f conj) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))

include hML in
/-- **The typed letters of the old letters pass the line test at every lift** (Lemma 13.23): the
letter and its dual are lines. -/
theorem routeTD_lineTest_old (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (l : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin (2 * (routeKeyData X R).names.length))
    (hj : (untypedLetter j).1 ∈ (routeTable X R).oldLetters) :
    lineTest ML ((routeLifted (routeTD X R) f conj s).lo l j) = true := by
  have hx : (untypedLetter j).1 ∈ (routeKeyData X R).names := List.getElem_mem _
  have key : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) ((routeTD X R).lo (typedLetter s (untypedLetter j) l)) := by
    rw [routeTD_isLine_iff, routeTD_name_lo X R s _ hx]
    exact hj
  rw [lineTest_eq_true, hML]
  exact ⟨key, routeTD_isLine_dual X R _ key⟩

include hML in
/-- **The typed letters of the old letters are total lines at every lift** (Sections 13 and 14): for lines total
on their line letters, the selected piece at every slot of the typed letter of an old letter meets every block on the
right. -/
theorem routeTD_total_old (htot : ∀ a, ML.isLine a → ∀ i c, ∃ b, 0 < ML.mult a i b c)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X R).names.length)) (hj : (untypedLetter j).1 ∈ (routeTable X R).oldLetters)
    (i : Fin (((routeTD X R).datum f conj).slots
      (((routeTD X R).datum f conj).letterSort ((routeLifted (routeTD X R) f conj s).lo l j))))
    (c : Fin ML.blocks) :
    ∃ b, 0 < ML.mult ((routeLifted (routeTD X R) f conj s).lo l j) i b c :=
  htot _ (lineTest_eq_true.mp (routeTD_lineTest_old ML hML s l j hj)).1 i c

end SymPlGH.Record.Direct
