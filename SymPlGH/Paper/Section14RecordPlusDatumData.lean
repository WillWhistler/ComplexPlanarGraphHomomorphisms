module

public import SymPlGH.Paper.Section14RecordPlusDatum
public import SymPlGH.Evaluation.Odd.Record.TransportRead
public import SymPlGH.Even.Direct.Route.RouteTransports

/-!
# The typed datum and the expansion of the letters of the datum of the expansion

The labels of the table are taken in names, through the lifts (Section 14.10, 'Lifts and names'): the record of the
expansion is the lifted record over the datum of the typed names of the route, built with the typed coupons of the
datum of the expansion (`plusTD`, with its twist `plusTwist`). The expansion of the letters reads every letter of the
table as its datum letter; a crossing of the colour wire of a side (or of its dual) with a string is the composite of
its crossings with the letters of the string (`plusTableX`), and a bend of a string is the genuine cup or cap of its
word (`plusX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-! ## The datum of the typed names -/

/-- **The datum of the typed names of the expansion** (Section 14.10, 'Lifts and names'): the typed datum of the
labelled names of the
route on the frame of the route, with the typed coupons of the datum of the expansion. -/
def plusTD : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding
    (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names) (typedDimOf (routeTable X R).alphabet.dim) :=
  typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X)

/-- **The coupons of the typed datum are the typed coupons of the datum of the expansion** (Section 14.10, 'Lifts and
names'). -/
theorem plusTypedCouponsOf : TypedCouponsOf (plusTD X R ex) (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex) :=
  typedCouponsOf_typedDatum (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) (routeActualsAt X)
    (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex)

/-- **Every entry of the typed datum of the expansion lies in the field of the letters** (Section 14.10, 'The number
field'). -/
theorem plusTD_entries_range : ∀ z ∈ (plusTD X R ex).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN : ∀ i, NameCarriers.EntriesIn (routeRange X) (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R) i) :=
    fun _ => LabelledName.typed_entriesIn _ _ (routeLabelledName_range X R _ _) _
  intro z hz
  exact oldFrameDatumAt_entries_mem (plusTD X R ex).resolution
    (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) (plusTD X R ex).dim
    (plusTD X R ex).letterCarrier dualAt (plusTD X R ex).inputs (plusTD X R ex).letterReader (routeRange X)
    (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

theorem plusTD_rangeSection : ∀ z ∈ (plusTD X R ex).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (plusTD_entries_range X R ex z hz)

/-- **The record datum of the typed names of the expansion.** -/
abbrev plusTDatum : RecordDatum (routeLetters X).K :=
  (plusTD X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-- **The laws of the typed datum of the expansion.** -/
theorem plusTD_laws : (plusTDatum X R ex).Laws :=
  (plusTD X R ex).datum_laws (plusTD_rangeSection X R ex) (routeLetters X).conj_emb

/-- **The twist of the typed datum of the expansion** (Section 14.10, 'Lifts and names'): the copy reorders of the
regular range. -/
def plusTwist (t : Equiv.Perm (ClassVariant D DL DR C)) :
    Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K :=
  typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) t

/-- **The twist laws of the typed datum of the expansion** (Section 14.10, 'Lifts and names'). -/
theorem plusTwist_laws :
    TwistLaws (plusTDatum X R ex) (plusTwist X R ex) (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort
        X)
      (routeCodes X) (routeSort_full X))) :=
  typedTwist_laws (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)
    (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X)
    (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (plusTD_rangeSection X R ex) (plusTD_laws X R ex)
    (fun t i j => rangeSection_spec _ (routeTwistMem X t i j))

theorem plusTD_forget_letterSort (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)
    (o : Bool) :
    LocalCode.forget ((plusTD X R ex).letterSort i o) = LocalCode.forget
      (routeNameSort X (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1) := by
  show LocalCode.forget (((routeLabelledName X R _
    (name_mem_of_mem_typedNames _ (List.getElem_mem _))).typed _).sort o) = _
  exact forget_typed_sort _ _ o

/-- **The name of a typed letter of a letter is the name of the letter.** -/
theorem name_plusLifted_lo (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X R).names.length)) :
    (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[
      nameOf ((routeLifted (plusTD X R ex) f conj s).lo l a)]).1 = (routeKeyData X R).names[nameOf a] := by
  change (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[
    nameOf ((plusTD X R ex).lo (typedLetter s (untypedLetter a) l))]).1 = _
  have hu := untypedLetter_lo (plusTD X R ex) (x := typedLetter s (untypedLetter a) l)
    (typedName_mem _ (List.getElem_mem _) _)
  have h1 := congrArg (fun x : Letter => (Nat.unpair x.1).1) hu
  simpa [untypedLetter, typedLetter] using h1

/-- **The typed copies of a letter have the readers of the letter at every lift** (Section 14.10, 'Lifts and names'). -/
theorem plusTD_readerCount_lifted (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length)) :
    ((plusTD X R ex).datum f conj).readerCount ((routeLifted (plusTD X R ex) f conj s).lo l a) =
      ((plusCore X R ex).datum f conj).readerCount a := by
  show (plusTD X R ex).family.slotCount (plusTD X R ex).sort ((plusTD X R ex).letterSort _ _) =
    (plusCore X R ex).family.slotCount (plusCore X R ex).sort ((plusCore X R ex).letterSort _ _)
  rw [(plusTD X R ex).full, (plusCore X R ex).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((plusTD X R ex).letterSort _ _)) =
    (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf a)).sort (orientOf a)))
  rw [plusTD_forget_letterSort, name_plusLifted_lo, routeNameCarriers_sort]

/-! ## The crossings with the letters -/

/-- The datum letters of the expansion. -/
abbrev plusLo : Letter → Fin (plusRD X R ex).letters := (plusCore X R ex).lo

/-- **The datum coupon of an added key.** -/
def plusKeyIdx (key : PlusKey) (h : key ∈ plusKeysAt X R ex) : Fin (plusCore X R ex).coupons :=
  EvenDatumCore'.keyIdx (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
      (plusTable
      (routeTable X R) (routeKeyData X R))
    key h

theorem plusKeyIdx_words (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    (plusCore X R ex).couponWords (plusKeyIdx X R ex key h) = plusWords (routeTable X R) (routeKeyData X R) key :=
  EvenDatumCore'.keyIdx_words _ _ _ _ key h

theorem plusKeyIdx_table (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    (plusCore X R ex).couponTable (plusKeyIdx X R ex key h) = plusTable (routeTable X R) (routeKeyData X R) key :=
  EvenDatumCore'.keyIdx_table _ _ _ _ key h

/-- **The coupon of an added key** in the signature of the datum of the expansion. -/
def keyCoupon (key : PlusKey) (h : key ∈ plusKeysAt X R ex) : Fin (plusRD X R ex).signature.coupons :=
  (plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (plusKeyIdx X R ex key h)

theorem keyCoupon_input (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    (plusRD X R ex).signature.input (keyCoupon X R ex key h) = (plusWords (routeTable X R) (routeKeyData X R) key).1.map
        (plusLo X R ex) := by
  unfold keyCoupon
  rw [EvenDatumCore.tableCoupon_input, plusKeyIdx_words]
  rfl

theorem keyCoupon_output (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    (plusRD X R ex).signature.output (keyCoupon X R ex key h) = (plusWords (routeTable X R) (routeKeyData X R)
        key).2.map
        (plusLo X R ex) := by
  unfold keyCoupon
  rw [EvenDatumCore.tableCoupon_output, plusKeyIdx_words]
  rfl

/-- **The expression of an added key**: its coupon between its words. -/
def keyExpr (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    OExpr (plusRD X R ex).signature ((plusWords (routeTable X R) (routeKeyData X R) key).1.map (plusLo X R ex))
      ((plusWords (routeTable X R) (routeKeyData X R) key).2.map (plusLo X R ex)) :=
  castTarget (keyCoupon_output X R ex key h) (castSource (keyCoupon_input X R ex key h)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (keyCoupon X R ex key h)))

/-- The colour letter of a side, or its dual, at the route. -/
abbrev colourAt (s c : Bool) : Letter := colourLetter (routeTable X R) s c

/-- **The crossing of a colour entering from the left with one letter.** -/
def crossOneL (s c inv : Bool) (y : Letter) :
    Option (OExpr (plusRD X R ex).signature [plusLo X R ex (colourAt X R s c), plusLo X R ex y]
      [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]) :=
  if h : PlusKey.cross s c false inv y ∈ plusKeysAt X R ex then
    some (castSource (by simp [plusWords]) (castTarget (by simp [plusWords]) (keyExpr X R ex _ h)))
  else none

/-- **The crossing of a colour entering from the right with one letter.** -/
def crossOneR (s c inv : Bool) (y : Letter) :
    Option (OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y]) :=
  if h : PlusKey.cross s c true inv y ∈ plusKeysAt X R ex then
    some (castSource (by simp [plusWords]) (castTarget (by simp [plusWords]) (keyExpr X R ex _ h)))
  else none

/-- **The crossing of a colour entering from the left with a word**: the crossings with its letters, from the first. -/
def crossWordL (s c inv : Bool) : (Y : Word) →
    Option (OExpr (plusRD X R ex).signature ((colourAt X R s c :: Y).map (plusLo X R ex))
      ((Y ++ [colourAt X R s c]).map (plusLo X R ex)))
  | [] => some (castTarget (by simp) (SymPlGH.Evaluation.Odd.Record.Expr.id [plusLo X R ex (colourAt X R s c)]))
  | y :: Y =>
      (crossOneL X R ex s c inv y).bind fun e₁ => (crossWordL s c inv Y).map fun e₂ =>
        castSource (by simp) (castTarget (by simp)
          (SymPlGH.Evaluation.Odd.Record.Expr.comp
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor e₁ (SymPlGH.Evaluation.Odd.Record.Expr.id (Y.map (plusLo X R
                ex))))
            (castSource (by simp)
              (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [plusLo X R ex y])
                e₂))))

/-- **The crossing of a colour entering from the right with a word**: the crossings with its letters, from the
last. -/
def crossWordR (s c inv : Bool) : (Y : Word) →
    Option (OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s c]).map (plusLo X R ex))
      ((colourAt X R s c :: Y).map (plusLo X R ex)))
  | [] => some (castSource (by simp) (SymPlGH.Evaluation.Odd.Record.Expr.id [plusLo X R ex (colourAt X R s c)]))
  | y :: Y =>
      (crossOneR X R ex s c inv y).bind fun e₁ => (crossWordR s c inv Y).map fun e₂ =>
        castSource (by simp) (castTarget (by simp)
          (SymPlGH.Evaluation.Odd.Record.Expr.comp
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [plusLo X R ex y]) e₂)
            (castSource (by simp)
              (SymPlGH.Evaluation.Odd.Record.Expr.tensor e₁
                (SymPlGH.Evaluation.Odd.Record.Expr.id (Y.map (plusLo X R ex)))))))

theorem crossOneL_isSome (s c inv : Bool) {y : Letter} (hy : y.1 ∈ (routeKeyData X R).names) :
    (crossOneL X R ex s c inv y).isSome := by
  unfold crossOneL
  rw [dite_eq_left_of_eq_true (eq_true (cross_mem_plusKeys _ _ _ s c false inv hy))]
  rfl

theorem crossOneR_isSome (s c inv : Bool) {y : Letter} (hy : y.1 ∈ (routeKeyData X R).names) :
    (crossOneR X R ex s c inv y).isSome := by
  unfold crossOneR
  rw [dite_eq_left_of_eq_true (eq_true (cross_mem_plusKeys _ _ _ s c true inv hy))]
  rfl

theorem crossWordL_isSome (s c inv : Bool) : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) →
    (crossWordL X R ex s c inv Y).isSome
  | [], _ => rfl
  | y :: Y, h => by
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.mp (crossOneL_isSome X R ex s c inv (h y (List.mem_cons_self ..)))
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.mp
        (crossWordL_isSome s c inv Y fun a ha => h a (List.mem_cons_of_mem _ ha))
      show ((crossOneL X R ex s c inv y).bind _).isSome
      rw [he₁, Option.bind_some, Option.isSome_map, he₂]
      rfl

theorem crossWordR_isSome (s c inv : Bool) : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) →
    (crossWordR X R ex s c inv Y).isSome
  | [], _ => rfl
  | y :: Y, h => by
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.mp (crossOneR_isSome X R ex s c inv (h y (List.mem_cons_self ..)))
      obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.mp
        (crossWordR_isSome s c inv Y fun a ha => h a (List.mem_cons_of_mem _ ha))
      show ((crossOneR X R ex s c inv y).bind _).isSome
      rw [he₁, Option.bind_some, Option.isSome_map, he₂]
      rfl

/-! ## The expansion of the letters -/

/-- **The label of a crossing**: the side, the dual colour, the direction and the inverse passage, as a number below
`16`. -/
def crossLabel (s c dir inv : Bool) : ℕ := s.toNat + 2 * c.toNat + 4 * dir.toNat + 8 * inv.toNat

/-- The crossing named by a label. -/
def crossDecode (l : ℕ) : Option (Bool × Bool × Bool × Bool) :=
  if l < 16 then some (l.testBit 0, l.testBit 1, l.testBit 2, l.testBit 3) else none

theorem crossDecode_label (s c dir inv : Bool) : crossDecode (crossLabel s c dir inv) = some (s, c, dir, inv) := by
  cases s <;> cases c <;> cases dir <;> cases inv <;> rfl

/-- **The table of the expansion**: at the label of a crossing, the crossing of the colour with a word, entering from
the left (`A Y → Y A`) or from the right (`Y A → A Y`). -/
def plusTableX (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  match crossDecode l with
  | some (s, c, dir, inv) =>
      if dir then
        if h : u = u.dropLast ++ [colourAt X R s c] ∧ v = colourAt X R s c :: u.dropLast then
          (crossWordR X R ex s c inv u.dropLast).map fun e =>
            castSource (congrArg (List.map (plusLo X R ex)) h.1.symm)
              (castTarget (congrArg (List.map (plusLo X R ex)) h.2.symm) e)
        else none
      else
        if h : u = colourAt X R s c :: u.tail ∧ v = u.tail ++ [colourAt X R s c] then
          (crossWordL X R ex s c inv u.tail).map fun e =>
            castSource (congrArg (List.map (plusLo X R ex)) h.1.symm)
              (castTarget (congrArg (List.map (plusLo X R ex)) h.2.symm) e)
        else none
  | none => none

/-- **The label of the crossings of the expansion**: the transport label of the table; the colour wire of a side
passes a string from its right, `Y A → A Y`, by the passage of its colour, the side read off the last letter of the
source. -/
abbrev plusTrLabel : ℕ := (routeTable X R).transportLabel

/-- **The read crossing of the colour of a side from the right with a word**: the crossings with its letters, then
the bounded read of the colour beside the identity of the word (the shape of the transports of the route; the read
carries no variable of the expansion). -/
def crossReadR (s : Bool) (Y : Word) :
    Option (OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))) :=
  (crossWordR X R ex s false false Y).map fun e =>
    SymPlGH.Evaluation.Odd.Record.Expr.comp e
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (Y.map (plusLo X R ex))))

/-- **The bounded read beside an identity has the value of the identity**: the readers of the colour sum to the
identity on the colour wire. -/
theorem value_boundedRead_tensor {n : ℕ} {S : CouponSignature n} {K₀ : Type} [CommRing K₀] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K₀) (a : Fin n) (w : List (Fin n)) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (boundedRead (S := S) a) (SymPlGH.Evaluation.Odd.Record.Expr.id w)) =
      1 := by
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.value, boundedRead, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- **The read crossing has the value of the crossing.** -/
theorem crossReadR_value (s : Bool) (Y : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))} (he : crossWordR X R ex s false false Y = some e) :
    ∃ e', crossReadR X R ex s Y = some e' ∧
      SymPlGH.Evaluation.Odd.Record.Expr.value (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e' =
        SymPlGH.Evaluation.Odd.Record.Expr.value (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e := by
  refine ⟨_, by rw [crossReadR, he]; rfl, ?_⟩
  show _ * _ = _
  rw [value_boundedRead_tensor, Matrix.one_mul]

/-! ## The transports of the currents -/

/-- The datum coupon of a coupon of the route. -/
def plusOldIdxD (k : Fin (routeDatumAt X R).coupons) : Fin (plusCore X R ex).coupons :=
  EvenDatumCore'.oldIdx (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
    (plusTable (routeTable X R) (routeKeyData X R)) k

/-- **The letter transport of a current** through a letter: the transport coupon of the route at the canonical pair. -/
def plusTrCoupon (x : Letter) (M : ℕ) : Fin (plusRD X R ex).signature.coupons :=
  (plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x M))

theorem plusTrCoupon_words (x : Letter) (M : ℕ) :
    (plusCore X R ex).couponWords (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x M)) =
    (routeKeyData X R).words (T := routeTable X R)
      (.trans (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M)) :=
  (EvenDatumCore'.oldIdx_words _ _ _ _ _).trans ((routeCouponsAt X R).idx_words _ _)

theorem plusTrCoupon_input (x : Letter) (M : ℕ) :
    (plusRD X R ex).signature.input (plusTrCoupon X R ex x M) = [plusLo X R ex x, plusLo X R ex (M, false)] := by
  unfold plusTrCoupon
  rw [EvenDatumCore.tableCoupon_input, plusTrCoupon_words]
  have hM : (plusCore X R ex).lo (canonName (routeKeyData X R).names M, false) = (plusCore X R ex).lo (M, false) :=
    (plusCore X R ex).lo_canonLetter (M, false)
  simp [RouteKeyData.words, (plusCore X R ex).lo_canonLetter, hM]
  rfl

theorem plusTrCoupon_output (x : Letter) (M : ℕ) :
    (plusRD X R ex).signature.output (plusTrCoupon X R ex x M) =
      [plusLo X R ex (routeTr (routeKeyData X R) x M, false), plusLo X R ex x] := by
  unfold plusTrCoupon
  rw [EvenDatumCore.tableCoupon_output, plusTrCoupon_words]
  simp [RouteKeyData.words, (plusCore X R ex).lo_canonLetter, routeTr]
  rfl

/-- **The label of the transports of the expansion.** -/
abbrev plusTransLabel : ℕ := plusTrLabel X R

/-- **The label of the crossings of the expansion**: the label of the transports. A crossing of the forward colour of
a side from the right is the transport of the strand of the side through the crossed word (the letter transports fix
the strands), read at its new current. -/
abbrev plusCrossLabel : ℕ := plusTrLabel X R

/-- **The read crossing of the forward colour of a side at two words**: the source is a word of old letters followed
by the colour, the target the colour followed by that word. -/
def crossTableS (s : Bool) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  if h : (u = u.dropLast ++ [colourAt X R s false] ∧ v = colourAt X R s false :: u.dropLast) ∧
      ∀ a ∈ u.dropLast, a.1 ∈ (routeTable X R).oldLetters then
    (crossReadR X R ex s u.dropLast).map fun e =>
      castSource (congrArg (List.map (plusLo X R ex)) h.1.1.symm)
        (castTarget (congrArg (List.map (plusLo X R ex)) h.1.2.symm) e)
  else none

/-- **The table of the crossings**: the read crossing of the forward colour of either side from the right with a word
of old letters. -/
def crossTable (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  (crossTableS X R ex false u v).orElse fun _ => crossTableS X R ex true u v

/-- **The table of the transports**: the transport entry of the route, a current `M` passing a word of old letters
from its right, `Y M → M' Y`, by the letter transports of the route, read at its new current. -/
def transTable (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  transportTableAt (plusLo X R ex) (routeTr (routeKeyData X R)) (routeTable X R).oldLetters
    ((routeKeyData X R).transportRail (fun _ => false))
    (plusTrCoupon X R ex) (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex) u v

/-- **The table of the expansion**: one label, that of the transports; at it the read crossing of the forward colour
of a side from the right with a word of old letters, `Y A → A Y`, and otherwise the transport entry of the route,
`Y M → M' Y`. -/
def plusTableT (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  if l = plusTrLabel X R then (crossTable X R ex u v).orElse fun _ => transTable X R ex u v else none

/-- **A read crossing has the forward colour of a side at the end of its source**, after a word of old letters. -/
theorem crossTableS_shape {s : Bool} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTableS X R ex s u v = some e) :
    ∃ Y : Word, u = Y ++ [colourAt X R s false] ∧ v = colourAt X R s false :: Y ∧
      (∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) ∧
      ∃ e', crossReadR X R ex s Y = some e' ∧ HEq e e' := by
  unfold crossTableS at he
  split_ifs at he with h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨u.dropLast, h.1.1, h.1.2, h.2, e', he',
    (heq_castSource _ _).trans (heq_castTarget _ _)⟩

/-- **A crossing of the table is a read crossing of the forward colour of a side.** -/
theorem crossTable_shape {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTable X R ex u v = some e) :
    ∃ (s : Bool) (Y : Word), u = Y ++ [colourAt X R s false] ∧ v = colourAt X R s false :: Y ∧
      (∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) ∧
      ∃ e', crossReadR X R ex s Y = some e' ∧ HEq e e' := by
  unfold crossTable at he
  cases h0 : crossTableS X R ex false u v with
  | some e0 =>
      rw [h0] at he
      cases he
      exact ⟨false, crossTableS_shape X R ex h0⟩
  | none =>
      rw [h0] at he
      exact ⟨true, crossTableS_shape X R ex he⟩

/-- **There is no crossing at a source ending in a letter that is no colour.** -/
theorem crossTable_of_last (u v : Word) (hu : ∀ s, u.getLast? ≠ some (colourAt X R s false)) :
    crossTable X R ex u v = none := by
  cases h : crossTable X R ex u v with
  | none => rfl
  | some e =>
      exfalso
      obtain ⟨s, Y, rfl, -, -, -⟩ := crossTable_shape X R ex h
      exact hu s (by simp)

/-- **There is no crossing at the words of a transport**: a source ending in a bank current. -/
theorem crossTable_transport (Y : Word) (M : ℕ) (hM : M ∈ (routeLetters X).bankLetterList) (v : Word) :
    crossTable X R ex (Y ++ [(M, false)]) v = none := by
  refine crossTable_of_last X R ex _ v fun s h => ?_
  simp only [List.getLast?_concat, Option.some.injEq] at h
  have hs : M = (routeTable X R).L.strand s := congrArg Prod.fst h
  exact (routeStrand_names X R s).2 (hs ▸ routeBankLetter_old X R hM)

/-- **The entries of the table**: at the label of the transports, a read crossing of the forward colour of a side or
a transport entry of the route; no entry at any other label. -/
theorem plusTableT_cases {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) :
    l = plusTrLabel X R ∧ (crossTable X R ex u v = some e ∨
      (crossTable X R ex u v = none ∧ transTable X R ex u v = some e)) := by
  unfold plusTableT at he
  split_ifs at he with hl
  refine ⟨hl, ?_⟩
  cases h : crossTable X R ex u v with
  | some e0 =>
      rw [h] at he
      exact Or.inl he
  | none =>
      rw [h] at he
      exact Or.inr ⟨rfl, he⟩

/-- **The expansion of the letters of the expansion** (Section 14.10): every letter its datum letter, the crossings of
the colours with words, and the cups and caps of the words with their readers (no letter is a rail, so every cap is a
read cap; a read cap has the value of the genuine cap). -/
def plusX : CompressedExpansion (plusRD X R ex).signature :=
  datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (fun _ => false) (plusTableT X R ex)

/-! ## The dimensions of the letters -/

/-- **A letter of a name has the dimension of its name in the table.** -/
theorem plus_letterDim_lo {a : Letter} (ha : a.1 ∈ (routeKeyData X R).names) :
    (plusRD X R ex).letterDim (plusLo X R ex a) = (routeTable X R).alphabet.dim a.1 :=
  (plusCore X R ex).dim_lo ha

/-- **A letter and its dual have the same dimension.** -/
theorem plus_letterDim_flip (a : Letter) :
    (plusRD X R ex).letterDim (plusLo X R ex (a.1, !a.2)) = (plusRD X R ex).letterDim (plusLo X R ex a) := by
  show (plusCore X R ex).dim ((plusCore X R ex).lo (dualLetter a)) = (plusCore X R ex).dim ((plusCore X R ex).lo a)
  rw [(plusCore X R ex).lo_dual, (plusCore X R ex).dim_dual]

/-- **The colour letters have `q` coordinates**, the colours. -/
theorem plus_letterDim_colour (s c : Bool) :
    (plusRD X R ex).letterDim (plusLo X R ex (colourAt X R s c)) = (routeTable X R).q := by
  obtain ⟨hL, hR, -⟩ := routeNames_phys X R
  have h : (routeTable X R).L.strand s ∈ (routeKeyData X R).names := by cases s <;> assumption
  rw [plus_letterDim_lo X R ex h]
  exact (routeTable X R).dim_strand s

/-- **Every crossing of a colour entering from the left with a word of letters of the names is in the table.** -/
theorem plusX_crossingL_some (s c inv : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) :
    (plusTableX X R ex (crossLabel s c false inv) (colourAt X R s c :: Y) (Y ++ [colourAt X R s c])).isSome := by
  unfold plusTableX
  rw [crossDecode_label]
  simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons, and_self, ↓reduceDIte, Option.isSome_map]
  exact crossWordL_isSome X R ex s c inv Y hY

/-- **Every crossing of a colour entering from the right with a word of letters of the names has its expansion.** -/
theorem plusX_crossingR_some (s c inv : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) :
    (plusTableX X R ex (crossLabel s c true inv) (Y ++ [colourAt X R s c]) (colourAt X R s c :: Y)).isSome := by
  unfold plusTableX
  rw [crossDecode_label]
  simp only [↓reduceIte, List.dropLast_concat, and_self, ↓reduceDIte, Option.isSome_map]
  rw [List.dropLast_concat]
  exact crossWordR_isSome X R ex s c inv Y hY

/-- **Every crossing of a colour with a word of letters of the names has its expansion.** -/
theorem plusX_crossing_some (s c dir inv : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) :
    (plusTableX X R ex (crossLabel s c dir inv)
      (if dir then Y ++ [colourAt X R s c] else colourAt X R s c :: Y)
      (if dir then colourAt X R s c :: Y else Y ++ [colourAt X R s c])).isSome := by
  cases dir
  · exact plusX_crossingL_some X R ex s c inv Y hY
  · exact plusX_crossingR_some X R ex s c inv Y hY

theorem crossReadR_isSome (s : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) :
    (crossReadR X R ex s Y).isSome := by
  unfold crossReadR
  rw [Option.isSome_map]
  exact crossWordR_isSome X R ex s false false Y hY

/-- **The crossing of the forward colour of a side from the right with a word of old letters has its expansion** at
the label of the crossings: the read crossing. -/
theorem plusX_cross_some (s : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) :
    ((plusX X R ex).table (plusCrossLabel X R) (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome := by
  have hY' : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names := fun a ha => routeNames_old X R _ (hY a ha)
  have hS : (crossTableS X R ex s (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome := by
    unfold crossTableS
    rw [dif_pos (by simpa using hY), Option.isSome_map]
    rw [List.dropLast_concat]
    exact crossReadR_isSome X R ex s Y hY'
  show (plusTableT X R ex (plusTrLabel X R) (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome
  unfold plusTableT crossTable
  rw [if_pos rfl]
  cases s
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hS
    rw [he]
    rfl
  · cases h0 : crossTableS X R ex false (Y ++ [colourAt X R true false]) (colourAt X R true false :: Y) with
    | some e0 => rfl
    | none =>
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hS
        simp [he]

/-- **The transport of a current past a word of old letters has its expansion** at the label of the transports: the
transport read of the route. -/
theorem plusX_transLabel_some (Y : Word) (M : ℕ) (hY : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    ((plusX X R ex).table (plusTransLabel X R) (Y ++ [(M, false)])
      ((trW (routeTr (routeKeyData X R)) Y M, false) :: Y)).isSome := by
  show (plusTableT X R ex (plusTrLabel X R) (Y ++ [(M, false)])
    ((trW (routeTr (routeKeyData X R)) Y M, false) :: Y)).isSome
  have hg : TransportGuard (routeTr (routeKeyData X R)) (routeTable X R).oldLetters
      ((routeKeyData X R).transportRail (fun _ => false)) Y M :=
    transportGuard_of_closed (cur := fun N => N ∈ (routeLetters X).bankLetterList)
      (fun N hN x => routeCur_closed X R N hN x)
      (fun N hN => RouteKeyData.transportRail_eq_false rfl (by
        show decide (N ∈ (routeLetters X).bankLetterList) = true
        exact decide_eq_true hN)) hY hM
  unfold plusTableT
  rw [if_pos rfl, crossTable_transport X R ex Y M hM]
  show (transTable X R ex _ _).isSome
  unfold transTable
  rw [transportTableAt_word _ _ _ _ _ _ _ Y M hg]
  rfl

end SymPlGH.Paper.Section14Record
