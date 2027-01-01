module

public import SymPlGH.Paper.Section14FamilyExpansion
public import SymPlGH.Paper.Section14PositionLabels
public import SymPlGH.Paper.Section14Names
public import SymPlGH.Even.Direct.ZstarGate
public import SymPlGH.Even.Direct.Route.RouteDomainProgram

/-!
# The table of the expansion on the numbers at lift `1` and at the lifts (Lemmas 14.34, 14.35)

The data of the expansion (`plusDataAt`) read the number at the start of a run on the typed letter of its letter at the
lift `1` (`plusDecodeStart`), while the positions of the text at the lifts read it on the typed letter at the offset of
the variable (`liftKindAt`). By (NR4) at the exterior (`names_N4_exterior`) the two numbers differ by the copy
permutation `τ` of the inverse offset. Moving the number at every start by this permutation, and keeping the numbers at
the leaves, is a bijection `plusToLifts` of the tuples of numbers at the positions onto the tuples at the lifts, under
which the two tables agree:

* `plusDecode_lifts_iff`: a label is decoded at a variable of the data to a block exactly when it is decoded at the
  lifts to the moved block;
* `plusNames_iff`: a tuple names a family of labels exactly when its image at the lifts names it;
* `plusF_eq_liftedTable`: **`F(t) = ι(F_lifted(plusToLifts t))`**, the table of Lemma 14.34 at the data of the expansion
  is the table at the lifts at the moved tuple;
* `plusToLifts_bijective`, `sum_plusF`: the map is a bijection, so the two tables have one sum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

attribute [local instance] Classical.propDecidable

/-! ## The offsets of the variables -/

section Offsets

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))

variable (c) in
/-- **The offset of a variable of the text**: its letter (none at a leaf) and the lift `π` such that its typed letter is
read at `π`. -/
abbrev plusOffset (j : ℕ) : Option (Fin (plusRD X R ex).letters) × Equiv.Perm (ClassVariant D DL DR C) :=
  (CExpr.liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c).getD j (none, 1)

include hE in
theorem plusOffsets_length : (CExpr.liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c).length = ps.length := by
  rw [length_liftOffsets, CExpr.length_varKinds (plusX X R ex) ws c hE]

/-- The kind of a variable at the lifts is the kind of its offset. -/
theorem plusLiftKindAt_offset (j : Fin ps.length) :
    (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j) = offsetKind (𝐓𝐋𝐔) 1 (plusOffset ws c j) := by
  have hlen : (j : ℕ) < (CExpr.liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c).length := by
    rw [plusOffsets_length ws hE]; exact j.isLt
  have hk := kind_eq_offsetKind (𝐓𝐋𝐔) (plusX X R ex) ws hE j hlen
  rw [← hk]
  unfold LiftedLetters.liftKindAt
  have hsel : ((CExpr.selectOf (plusX X R ex) ws hE j : Fin _) : ℕ) = ps.getD j 0 := by
    rw [CExpr.selectOf_apply, List.getD_eq_getElem _ _ j.isLt]
    rfl
  have hlt : ps.getD j 0 < ((𝐓𝐋𝐔).liftKinds 1 E).length := by
    rw [← hsel, (𝐓𝐋𝐔).length_liftKinds]; exact (CExpr.selectOf (plusX X R ex) ws hE j).isLt
  simp only [List.getD_eq_getElem _ _ hlt, List.get_eq_getElem, Fin.val_cast, hsel]

include hE in
/-- The kind of a variable of the data is the letter of its offset. -/
theorem plusKindAt_offset (j : Fin ps.length) : (plusDataAt X R ex).kindAt c j = (plusOffset ws c j).1 := by
  have hlen : (j : ℕ) < (CExpr.liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c).length := by
    rw [plusOffsets_length ws hE]; exact j.isLt
  change (CExpr.varKinds c).getD (j : ℕ) none = ((CExpr.liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c).getD j (none, 1)).1
  rw [← map_fst_liftOffsets (𝐓𝐋𝐔) (plusX X R ex) ws c]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
    Option.getD_some]

/-- **The widths of a variable of the data and at the lifts agree.** -/
theorem plusWidth_eq (j : Fin ps.length) :
    (plusDataAt X R ex).width c j =
      (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j := by
  rw [LiftedLetters.textWidth_eq, plusLiftKindAt_offset ws hE j]
  unfold PlusData.width
  rw [plusKindAt_offset ws hE j]
  rcases plusOffset ws c j with ⟨_ | a, π⟩
  · exact (plusTDatum X R ex).length_slotWord.symm
  · exact (RecordDatum.PrincipalReaders.onPrincipal ((𝐓𝐋𝐔).lo (π * 1) a)).length_w.symm

end Offsets

/-! ## The moved numbers -/

variable (X R ex) in
/-- The global numbering of the slots of the typed datum of the expansion. -/
def plusSlotEquiv : (Σ s, Fin ((plusTDatum X R ex).slots s)) ≃ Fin (plusTDatum X R ex).slotWidth :=
  Fintype.equivFin _

variable (ex) in
/-- **The move of the number at a start with the offset `o`**: the copy permutation of the inverse offset on the
global slots; the identity at a leaf. -/
def plusSlotMove : Option (Fin (plusRD X R ex).letters) × Equiv.Perm (ClassVariant D DL DR C) →
    Equiv.Perm (Fin (plusTDatum X R ex).slotWidth)
  | (none, _) => 1
  | (some _, π) => ((plusSlotEquiv X R ex).symm.trans (plusTau X R ex (π * 1)⁻¹)).trans (plusSlotEquiv X R ex)

/-- The move of a global slot of a reader at the lift `1` is the global slot read at the offset (NR4). -/
theorem plusSlotMove_reader (a : Fin (plusRD X R ex).letters) (π : Equiv.Perm (ClassVariant D DL DR C))
    (i : Fin ((plusTDatum X R ex).readerCount (plusLift X R ex a))) :
    plusSlotMove ex (some a, π) ((plusTDatum X R ex).globalSlot
        ⟨(plusTDatum X R ex).letterSort (plusLift X R ex a), (plusTDatum X R ex).readerSlot (plusLift X R ex a) i⟩) =
      (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo (π * 1) a),
        (plusTDatum X R ex).readerSlot ((𝐓𝐋𝐔).lo (π * 1) a)
          (Fin.cast (((𝐡𝐫) 1 a).trans ((𝐡𝐫) (π * 1) a).symm) i)⟩ := by
  change plusSlotEquiv X R ex (plusTau X R ex (π * 1)⁻¹ ((plusSlotEquiv X R ex).symm (plusSlotEquiv X R ex _))) =
    plusSlotEquiv X R ex _
  rw [Equiv.symm_apply_apply]
  congr 1
  exact SymPlGH.Paper.Names.names_N4_exterior (plusSlotTwist X R ex) (π * 1) a i

section Positions

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))

/-- The blocks of the code legs of the kind of a list are the slot blocks of the lists. -/
theorem plusAtom_perm {σ : LabShape (plusTDatum X R ex).letters} (hσ : σ = .perm)
    (a : Fin (textLabelCount (plusTDatum X R ex))) (b : Fin ((𝐂𝐋).legWidth σ) → Fin (plusTDatum X R ex).slotWidth) :
    (𝐂𝐋).atomBlock (textLabelCode (plusTDatum X R ex)) σ a = some b ↔
      ∃ g, textLabelCode (plusTDatum X R ex) g = a ∧
        ∀ i, b i = (plusTDatum X R ex).slotBlock (le_refl _) g
          (Fin.cast (by subst hσ; exact (plusTDatum X R ex).length_slotWord) i) := by
  subst hσ
  change (Expr.decodePerm (textLabelCode (plusTDatum X R ex)) a).map (𝐂𝐋).resBlock = some b ↔ _
  constructor
  · intro h
    cases hg : Expr.decodePerm (textLabelCode (plusTDatum X R ex)) a with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some g =>
        rw [hg, Option.map_some] at h
        exact ⟨g, Expr.eq_of_decodePerm _ hg, fun i => by rw [← Option.some.inj h]; rfl⟩
  · rintro ⟨g, hg, hb⟩
    subst hg
    rw [Expr.decodePerm_code, Option.map_some]
    exact congrArg some (funext fun i => (hb i).symm)

/-- The blocks of the code legs of the kind of a reader are the global slots of its readers. -/
theorem plusAtom_reader {σ : LabShape (plusTDatum X R ex).letters} {x : Fin (plusTDatum X R ex).letters}
    (hσ : σ = .reader x) (a : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin ((𝐂𝐋).legWidth σ) → Fin (plusTDatum X R ex).slotWidth) :
    (𝐂𝐋).atomBlock (textLabelCode (plusTDatum X R ex)) σ a = some b ↔
      ∃ h : a.val < (plusTDatum X R ex).readerCount x,
        ∀ i, b i = (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x,
          (plusTDatum X R ex).readerSlot x ⟨a.val, h⟩⟩ := by
  subst hσ
  by_cases hlt : a.val < (plusTDatum X R ex).readerCount x
  · rw [ofSlots_atomBlock_principal (le_refl _) (plusTD_laws X R ex) (textLabelCode (plusTDatum X R ex)) x a hlt]
    constructor
    · intro h
      exact ⟨hlt, fun i => by rw [← Option.some.inj h, Fin.castLE_refl]⟩
    · rintro ⟨_, hb⟩
      exact congrArg some (funext fun i => by rw [hb i, Fin.castLE_refl])
  · change (if hc : a.val < _ then some _ else none) = some b ↔ _
    rw [dif_neg hlt]
    simp [hlt]

/-- The decoder of a leaf at the code of a list is its slot block. -/
theorem plusDecodeLeaf_code (g : (plusTDatum X R ex).Perms) :
    plusDecodeLeaf X R ex (textLabelCode (plusTDatum X R ex) g) = some ((plusTDatum X R ex).slotBlock (le_refl _) g) := by
  have h : ∃ g', textLabelCode (plusTDatum X R ex) g' = textLabelCode (plusTDatum X R ex) g := ⟨g, rfl⟩
  unfold plusDecodeLeaf
  rw [dif_pos h, (textLabelCode (plusTDatum X R ex)).injective (Classical.choose_spec h)]

/-- The decoder of a start: the global slot of the reader of the label at the lift `1`. -/
theorem plusDecodeStart_iff (a₀ : Fin (plusRD X R ex).letters) (a : Fin (textLabelCount (plusTDatum X R ex)))
    (t : Fin (plusTDatum X R ex).slotWidth) :
    plusDecodeStart X R ex a₀ a = some t ↔
      ∃ h : a.val < (plusTDatum X R ex).readerCount (plusLift X R ex a₀),
        t = (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (plusLift X R ex a₀),
          (plusTDatum X R ex).readerSlot (plusLift X R ex a₀) ⟨a.val, h⟩⟩ := by
  unfold plusDecodeStart
  by_cases hlt : a.val < (plusTDatum X R ex).readerCount (plusLift X R ex a₀)
  · rw [dif_pos hlt]
    exact ⟨fun h => ⟨hlt, (Option.some.inj h).symm⟩, fun ⟨_, e⟩ => by rw [e]⟩
  · rw [dif_neg hlt]
    exact ⟨fun h => absurd h (by simp), fun ⟨h, _⟩ => absurd h hlt⟩

/-- **The decoders of a variable of the data and at the lifts agree up to the move** (Lemma 14.34, NR4): a label is
decoded at the lifts to a block exactly when it is decoded by the data to a block whose moved numbers are the block. -/
theorem plusDecode_lifts_iff (j : Fin ps.length) (a : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex a = some b ↔
      ∃ b₁, (plusDataAt X R ex).decode c j a = some b₁ ∧
        ∀ (i : Fin ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j))
          (k : Fin ((plusDataAt X R ex).width c j)), i.val = k.val →
            b i = plusSlotMove ex (plusOffset ws c j) (b₁ k) := by
  have hkind := plusKindAt_offset ws hE j
  have hshape : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex =
      offsetKind (𝐓𝐋𝐔) 1 (plusOffset ws c j) := by
    rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusLiftKindAt_offset ws hE j]
  have hw := plusWidth_eq ws hE j
  rcases ho : plusOffset ws c j with ⟨_ | a₀, π⟩
  · rw [ho] at hkind hshape
    have hmv : plusSlotMove (X := X) (R := R) ex (none, π) = 1 := rfl
    refine (plusAtom_perm hshape a b).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg, hb⟩
      subst hg
      refine ⟨fun k => (plusTDatum X R ex).slotBlock (le_refl _) g
        (Fin.cast ((plusDataAt X R ex).width_leaf c hkind) k),
        ((plusDataAt X R ex).decode_leaf_iff c hkind _ _).mpr ⟨_, plusDecodeLeaf_code g, fun k => rfl⟩,
        fun i k hik => ?_⟩
      rw [hmv, hb i]
      exact congrArg _ (Fin.ext hik)
    · rintro ⟨b₁, hb₁, hb⟩
      obtain ⟨t, ht, hb'⟩ := ((plusDataAt X R ex).decode_leaf_iff c hkind a b₁).mp hb₁
      obtain ⟨g, hg, hgt⟩ := plusDecodeLeaf_eq X R ex ht
      refine ⟨g, hg, fun i => ?_⟩
      rw [hb i (Fin.cast hw.symm i) rfl, hmv]
      change b₁ (Fin.cast hw.symm i) = _
      rw [hb' (Fin.cast hw.symm i), ← hgt]
      exact congrArg _ (Fin.ext rfl)
  · rw [ho] at hkind hshape
    have hrc : (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo (π * 1) a₀) =
        (plusTDatum X R ex).readerCount (plusLift X R ex a₀) := ((𝐡𝐫) (π * 1) a₀).trans ((𝐡𝐫) 1 a₀).symm
    refine (plusAtom_reader hshape a b).trans ⟨?_, ?_⟩
    · rintro ⟨hlt, hb⟩
      have hlt1 : a.val < (plusTDatum X R ex).readerCount (plusLift X R ex a₀) := hrc ▸ hlt
      refine ⟨fun _ => (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (plusLift X R ex a₀),
          (plusTDatum X R ex).readerSlot (plusLift X R ex a₀) ⟨a.val, hlt1⟩⟩,
        ((plusDataAt X R ex).decode_start_iff c hkind _ _).mpr ⟨_, (plusDecodeStart_iff a₀ a _).mpr ⟨hlt1, rfl⟩,
          fun k => rfl⟩, fun i k _ => ?_⟩
      rw [hb i]
      exact (plusSlotMove_reader a₀ π ⟨a.val, hlt1⟩).symm
    · rintro ⟨b₁, hb₁, hb⟩
      obtain ⟨t, ht, hb'⟩ := ((plusDataAt X R ex).decode_start_iff c hkind a b₁).mp hb₁
      obtain ⟨hlt1, rfl⟩ := (plusDecodeStart_iff a₀ a t).mp ht
      have hlt : a.val < (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo (π * 1) a₀) := hrc ▸ hlt1
      refine ⟨hlt, fun i => ?_⟩
      rw [hb i (Fin.cast hw.symm i) rfl, hb' (Fin.cast hw.symm i)]
      exact plusSlotMove_reader a₀ π ⟨a.val, hlt1⟩

/-- **The tuple at the lifts of a tuple of numbers at the positions**: the number at every start moved by the copy
permutation of its inverse offset, the numbers at the leaves kept. -/
def plusToLifts (t : Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth) :
    Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth :=
  fun n => (fun p : Σ j : Fin ps.length, Fin ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j) =>
    plusSlotMove ex (plusOffset ws c p.1) (t (finSigmaFinEquiv ⟨p.1, Fin.cast (plusWidth_eq ws hE p.1).symm p.2⟩)))
    (finSigmaFinEquiv.symm n)

/-- **The tuple of the data of a tuple at the lifts**, the inverse move. -/
def plusOfLifts
    (s : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) :
    Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth :=
  fun n => (fun p : Σ j : Fin ps.length, Fin ((plusDataAt X R ex).width c j) =>
    (plusSlotMove ex (plusOffset ws c p.1)).symm (s (finSigmaFinEquiv ⟨p.1, Fin.cast (plusWidth_eq ws hE p.1) p.2⟩)))
    (finSigmaFinEquiv.symm n)

theorem blocksOf_plusToLifts
    (t : Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth)
    (j : Fin ps.length) (i : Fin ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j)) :
    SymPlGH.Evaluation.Summation.blocksOf _ (plusToLifts ws hE t) j i =
      plusSlotMove ex (plusOffset ws c j) (SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => (plusDataAt X R ex).width c j) t j
        (Fin.cast (plusWidth_eq ws hE j).symm i)) := by
  unfold SymPlGH.Evaluation.Summation.blocksOf plusToLifts
  rw [Equiv.symm_apply_apply]

theorem blocksOf_plusOfLifts
    (s : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) (j : Fin ps.length) (i : Fin ((plusDataAt X R ex).width c j)) :
    SymPlGH.Evaluation.Summation.blocksOf (fun j : Fin ps.length => (plusDataAt X R ex).width c j) (plusOfLifts ws hE s) j i =
      (plusSlotMove ex (plusOffset ws c j)).symm (SymPlGH.Evaluation.Summation.blocksOf _ s j (Fin.cast (plusWidth_eq ws hE j) i)) := by
  unfold SymPlGH.Evaluation.Summation.blocksOf plusOfLifts
  rw [Equiv.symm_apply_apply]

/-- **The move of the tuples is a bijection.** -/
theorem plusToLifts_bijective : Function.Bijective (plusToLifts ws hE (c := c)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨plusOfLifts ws hE, fun t => ?_, fun s => ?_⟩
  · refine eq_of_blocksOf fun j => funext fun i => ?_
    rw [blocksOf_plusOfLifts, blocksOf_plusToLifts, Equiv.symm_apply_apply]
    simp
  · refine eq_of_blocksOf fun j => funext fun i => ?_
    rw [blocksOf_plusToLifts, blocksOf_plusOfLifts, Equiv.apply_symm_apply]
    simp

/-- **A tuple names a family of labels exactly when its tuple at the lifts names it.** -/
theorem plusNames_iff
    (t : Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth)
    (z : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) :
    (plusDataAt X R ex).Names c t z ↔ PlusNames ws hE (plusToLifts ws hE t) z := by
  constructor
  · intro h j
    refine (plusDecode_lifts_iff ws hE j (z j) _).mpr ⟨_, h j, fun i k hik => ?_⟩
    rw [blocksOf_plusToLifts]
    congr 2
    exact Fin.ext (by simp [hik])
  · intro h j
    obtain ⟨b₁, hb₁, hb⟩ := (plusDecode_lifts_iff ws hE j (z j) _).mp (h j)
    change (plusDataAt X R ex).decode c j (z j) = some _
    rw [hb₁]
    congr 1
    funext k
    have := hb (Fin.cast (plusWidth_eq ws hE j) k) k (by simp)
    rw [blocksOf_plusToLifts] at this
    have := (plusSlotMove ex (plusOffset ws c j)).injective this
    rw [← this]
    rfl

/-- **`lab` of a tuple is `lab` of its tuple at the lifts.** -/
theorem plusLab_toLifts
    (t : Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth) :
    (plusDataAt X R ex).lab c t = plusLab ws hE (plusToLifts ws hE t) := by
  cases h : (plusDataAt X R ex).lab c t with
  | some z =>
      exact ((plusLab_eq_some_iff ws hE _ z).mpr
        ((plusNames_iff ws hE t z).mp ((PlusData.lab_eq_some_iff t z).mp h))).symm
  | none =>
      cases h' : plusLab ws hE (plusToLifts ws hE t) with
      | none => rfl
      | some z =>
          have := (PlusData.lab_eq_some_iff t z).mpr
            ((plusNames_iff ws hE t z).mpr ((plusLab_eq_some_iff ws hE _ z).mp h'))
          rw [h] at this
          exact absurd this (by simp)

/-- **The table of Lemma 14.34 at the data of the expansion is the table at the lifts at the moved tuple**:
`F(t) = ι(F_lifted(plusToLifts t))`. -/
theorem plusF_eq_liftedTable
    (t : Fin (∑ j : Fin ps.length, (plusDataAt X R ex).width c j) → Fin (plusTDatum X R ex).slotWidth) :
    (plusDataAt X R ex).F ws c hE t = (plusDataAt X R ex).ι (plusLiftedTable ws hE (plusToLifts ws hE t)) := by
  rcases Option.eq_none_or_eq_some ((plusDataAt X R ex).lab c t) with h | ⟨z, h⟩
  · have h1 := PlusData.F_of_lab_none (P := plusDataAt X R ex) ws hE h
    have h2 := plusLiftedTable_of_lab_none ws hE ((plusLab_toLifts ws hE t).symm.trans h)
    exact h1.trans ((congrArg _ h2).trans ((plusDataAt X R ex).ι.map_zero)).symm
  · have h1 := PlusData.F_of_lab (P := plusDataAt X R ex) ws hE h
    have h2 := plusLiftedTable_of_lab ws hE ((plusLab_toLifts ws hE t).symm.trans h)
    exact h1.trans (congrArg _ h2.symm)

/-- **The two tables have one sum.** -/
theorem sum_plusF :
    ∑ t, (plusDataAt X R ex).F ws c hE t = (plusDataAt X R ex).ι (∑ s, plusLiftedTable ws hE s) := by
  calc ∑ t, (plusDataAt X R ex).F ws c hE t
      = ∑ t, (plusDataAt X R ex).ι (plusLiftedTable ws hE (plusToLifts ws hE t)) :=
        Finset.sum_congr rfl fun t _ => plusF_eq_liftedTable ws hE t
    _ = ∑ s, (plusDataAt X R ex).ι (plusLiftedTable ws hE s) :=
        Function.Bijective.sum_comp (plusToLifts_bijective ws hE)
          (fun s => (plusDataAt X R ex).ι (plusLiftedTable ws hE s))
    _ = (plusDataAt X R ex).ι (∑ s, plusLiftedTable ws hE s) := (map_sum _ _ _).symm

end Positions

end SymPlGH.Paper.Section14Record
