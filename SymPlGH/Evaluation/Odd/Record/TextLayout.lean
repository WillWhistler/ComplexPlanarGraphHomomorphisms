module

public import SymPlGH.Evaluation.Odd.Record.BlockLayout
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.LabelledRouteKinds
public import SymPlGH.Evaluation.Odd.Record.PermittedPath
public import SymPlGH.Even.Direct.RecordTextDomain

/-!
# The layout of the variables of a text at the lifts

Section 12 and Lemma 14.36, read in the labelled frame
of Section 14 and on the slot legs of Lemma 13.27.

The record of a closed expression on the variables of a text (a selection of its coordinates) is read on one block of
code legs per variable, of the kind of the variable at the lifts (`textWidth`): a block of slot legs for an occurrence,
one leg for a reader. The variables of the kind of a slot permutation are the occurrences (`OccVar`, `occIdx`), the
others the readers (`RdVar`, `rdIdx`, `rdLetter`). On the frame of a set `Φ` of sorts containing the sorts of the
readers:

* `textLayout`: **the layout of the text** (`blockLayout`), its occurrences twisted and permitted as given, its starts
  the readers, with a word program, the root off the program and no circle; `textLayout_zstar_iff`: its `Z_*` is the set
  of the points of `Z`;
* `TextDomain`, `textDomain_preserved`: the domain of the text and its preservation;
* `kindBlocks_perm`, `kindBlocks_reader`: a block of the kind of a slot permutation is the slot block of a list, a block
  of the kind of a reader is the global number of a slot of the sort of its letter;
* `support_subset_textDomain`: **a tuple of blocks at which the record on the variables does not vanish lies in the
  domain**, when at every labelling with a nonzero record the label of every occurrence is permitted.

`groupWordValue_length`: a group word program reads `1` off its nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record.Direct
open SymPlGH.Evaluation.Summation (blocksOf blockRecord marginal Decodes)

attribute [local instance] Classical.propDecidable

/-! ## Group words off the program -/

section Words

variable {G : Type} [Group G]

/-- **A group word program reads `1` off its nodes.** -/
theorem groupWordValue_length (words : List GroupWordNode) (leaf : ℕ → G) :
    groupWordValue words leaf words.length = 1 := by
  unfold groupWordValue
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
    rw [SymPlGH.Record.Direct.length_groupWordValuesFrom])]
  rfl

end Words

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (E : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity E))

/-- **The width of the block of a variable of the text**: the code legs of its kind at the lifts, on the slot legs. -/
def textWidth (j : Fin m) : ℕ :=
  (RecordCodeLegs.ofSlots R hq laws).kindWidth (T.liftKindAt 1 E (sel j)).kindIndex

/-- The text width at `j` is the leg width of its lift kind. -/
theorem textWidth_eq (j : Fin m) :
    T.textWidth laws hq E sel j = (RecordCodeLegs.ofSlots R hq laws).legWidth (T.liftKindAt 1 E (sel j)) := by
  unfold textWidth RecordCodeLegs.kindWidth
  rw [T.kindShape_kindIndex_liftKindAt]

/-- The variables of the text of the kind of a slot permutation: its occurrences. -/
abbrev OccVar := {j : Fin m // T.liftKindAt 1 E (sel j) = .perm}

/-- The variables of the text of the kind of a reader. -/
abbrev RdVar := {j : Fin m // ∃ x, T.liftKindAt 1 E (sel j) = .reader x}

/-- The variable of an occurrence. -/
def occIdx (f : Fin (Fintype.card (T.OccVar E sel))) : Fin m := ((Fintype.equivFin (T.OccVar E sel)).symm f).1

/-- The variable of a reader. -/
def rdIdx (r : Fin (Fintype.card (T.RdVar E sel))) : Fin m := ((Fintype.equivFin (T.RdVar E sel)).symm r).1

/-- The typed letter read by a reader variable. -/
def rdLetter (r : Fin (Fintype.card (T.RdVar E sel))) : Fin R.letters :=
  Classical.choose ((Fintype.equivFin (T.RdVar E sel)).symm r).2

/-- The lift kind at an occurrence index is a permutation. -/
theorem liftKindAt_occIdx (f : Fin (Fintype.card (T.OccVar E sel))) :
    T.liftKindAt 1 E (sel (T.occIdx E sel f)) = .perm :=
  ((Fintype.equivFin (T.OccVar E sel)).symm f).2

/-- The lift kind at a reader index is a reader of its letter. -/
theorem liftKindAt_rdIdx (r : Fin (Fintype.card (T.RdVar E sel))) :
    T.liftKindAt 1 E (sel (T.rdIdx E sel r)) = .reader (T.rdLetter E sel r) :=
  Classical.choose_spec ((Fintype.equivFin (T.RdVar E sel)).symm r).2

/-- The text width at an occurrence is the slot width. -/
theorem textWidth_occ (f : Fin (Fintype.card (T.OccVar E sel))) :
    T.textWidth laws hq E sel (T.occIdx E sel f) = R.slotWidth := by
  rw [textWidth_eq, liftKindAt_occIdx]
  exact R.length_slotWord

/-- With principal readers, the text width at a reader is one. -/
theorem textWidth_rd [R.PrincipalReaders] (r : Fin (Fintype.card (T.RdVar E sel))) :
    T.textWidth laws hq E sel (T.rdIdx E sel r) = 1 := by
  rw [textWidth_eq, liftKindAt_rdIdx]
  exact (RecordDatum.PrincipalReaders.onPrincipal (T.rdLetter E sel r)).length_w

variable (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

/-- **The layout of the text** (Lemmas 14.34 and 14.36): the occurrences twisted by `tw` with the permitted sets `G`,
the readers as starts at the codes of their sorts, the word program `words`, the root off the program, no circle. -/
def textLayout [R.PrincipalReaders] : TwistLayout (R.sortFrame hq Φ) (∑ j, T.textWidth laws hq E sel j) :=
  blockLayout R hq Φ (T.textWidth laws hq E sel) (T.occIdx E sel) (T.textWidth_occ laws hq E sel) τ tw π hτπ hπ G
    (T.rdIdx E sel) (T.textWidth_rd laws hq E sel) (fun r => R.sortFrameCode Φ _ (hΦ r)) words words.length []

/-- **The domain `Z_*` of the text is the set of the points of `Z`**: the root reads `1` and there is no circle. -/
theorem textLayout_zstar_iff [R.PrincipalReaders] (z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) :
    (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Zstar z ↔
      ∃ lists pos, (T.textLayout laws hq E sel Φ τ tw π hτπ hπ G hΦ words).Reads z lists pos := by
  constructor
  · rintro ⟨lists, pos, h, -, -⟩
    exact ⟨lists, pos, h⟩
  · rintro ⟨lists, pos, h⟩
    exact ⟨lists, pos, h, groupWordValue_length words _, fun c hc => absurd hc (List.not_mem_nil)⟩

/-- **The domain of the text**: the points of `Z` whose occurrence blocks are slot blocks of permitted lists and whose
reader legs are slots of their sorts. -/
def TextDomain [R.PrincipalReaders] : (Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) → Prop :=
  BlockDomain R hq Φ (T.textWidth laws hq E sel) (T.occIdx E sel) (T.textWidth_occ laws hq E sel) τ tw π hτπ hπ G
    (T.rdIdx E sel) (T.textWidth_rd laws hq E sel) (fun r => R.sortFrameCode Φ _ (hΦ r)) words words.length []

/-- **The domain of the text is preserved** (Lemma 14.36) by an operation keeping the slots of the sorts of
`Φ`, preserving the slot blocks of the permitted sets, their action graphs at the sorts of `Φ` and the slots of the
sorts of the readers. -/
theorem textDomain_preserved [R.PrincipalReaders] {op : Fin q → Fin q → Fin q → Fin q}
    (hop : TwistOperation (R.sortFrame hq Φ) op)
    (hG : ∀ f, PreservesRelation op (SlotBlockRel R hq (G f)))
    (hA : ∀ f, ∀ t ∈ Φ, PreservesRelation op (ActionGraphRel R hq τ (G f) (tw f) t))
    (hS : ∀ r, PreservesRelation op (SortSlotsRel R hq (R.letterSort (T.rdLetter E sel r)))) :
    PreservesRelation op (T.TextDomain laws hq E sel Φ τ tw π hτπ hπ G hΦ words) := by
  refine blockDomain_preserved R hq Φ _ _ _ τ tw π hτπ hπ G _ _ _ words words.length [] hop
    (blockLayout_closed R hq Φ _ _ _ τ tw π hτπ hπ G _ _ _ words words.length [] hop hG hA) hG fun r => ?_
  rw [RecordDatum.sortFrameSort_code]
  exact hS r

/-! ## The blocks of the slot legs -/

variable {d : ℕ} (code : R.Perms ↪ Fin d)

omit [Group H] in
/-- **A block of the kind of a slot permutation is the slot block of a list**, its code the code of the list. -/
theorem kindBlocks_perm {κ : Fin (R.letters + 1)} (hκ : Expr.kindShape κ = .perm) {c : Fin d}
    {b : Fin ((RecordCodeLegs.ofSlots R hq laws).kindWidth κ) → Fin q}
    (h : (RecordCodeLegs.ofSlots R hq laws).kindBlocks code κ c = some b) :
    ∃ (g : R.Perms) (hw : (RecordCodeLegs.ofSlots R hq laws).kindWidth κ = R.slotWidth), c = code g ∧
      ∀ i : Fin R.slotWidth, b (Fin.cast hw.symm i) = R.slotBlock hq g i := by
  have key : ∀ (σ : LabShape R.letters), σ = .perm → ∀ b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q,
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ c = some b →
      ∃ (g : R.Perms) (hw : (RecordCodeLegs.ofSlots R hq laws).legWidth σ = R.slotWidth), c = code g ∧
        ∀ i : Fin R.slotWidth, b (Fin.cast hw.symm i) = R.slotBlock hq g i := by
    intro σ hσ b hb
    subst hσ
    change (Expr.decodePerm code c).map (RecordCodeLegs.ofSlots R hq laws).resBlock = some b at hb
    cases hg : Expr.decodePerm code c with
    | none =>
        rw [hg] at hb
        exact absurd hb (by simp)
    | some g =>
        rw [hg] at hb
        have hb' : (RecordCodeLegs.ofSlots R hq laws).resBlock g = b := Option.some.inj hb
        refine ⟨g, R.length_slotWord, (Expr.eq_of_decodePerm code hg).symm, fun i => ?_⟩
        rw [← hb']
        change R.slotBlock hq g (Fin.cast R.length_slotWord (Fin.cast R.length_slotWord.symm i)) = _
        simp
  exact key _ hκ b h

omit [Group H] in
/-- **A block of the kind of a reader is one leg, the global number of the slot of the sort of the letter read by the
reader**, at a datum whose letters read their principal slots. -/
theorem kindBlocks_reader [R.PrincipalReaders] {κ : Fin (R.letters + 1)} {x : Fin R.letters}
    (hκ : Expr.kindShape κ = .reader x) {c : Fin d} {b : Fin ((RecordCodeLegs.ofSlots R hq laws).kindWidth κ) → Fin q}
    (h : (RecordCodeLegs.ofSlots R hq laws).kindBlocks code κ c = some b) :
    ∃ (i : Fin (R.readerCount x)) (hw : (RecordCodeLegs.ofSlots R hq laws).kindWidth κ = 1), c.val = i.val ∧
      ∀ k : Fin 1, b (Fin.cast hw.symm k) = Fin.castLE hq (R.globalSlot ⟨R.letterSort x, R.readerSlot x i⟩) := by
  have key : ∀ (σ : LabShape R.letters), σ = .reader x →
      ∀ b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q,
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ c = some b →
      ∃ (i : Fin (R.readerCount x)) (hw : (RecordCodeLegs.ofSlots R hq laws).legWidth σ = 1), c.val = i.val ∧
        ∀ k : Fin 1, b (Fin.cast hw.symm k) = Fin.castLE hq (R.globalSlot ⟨R.letterSort x, R.readerSlot x i⟩) := by
    intro σ hσ b hb
    subst hσ
    by_cases hc : c.val < R.readerCount x
    · rw [ofSlots_atomBlock_principal hq laws code x c hc] at hb
      have hb' := Option.some.inj hb
      refine ⟨⟨c.val, hc⟩, (RecordDatum.PrincipalReaders.onPrincipal x).length_w, rfl, fun k => ?_⟩
      rw [← hb']
    · change (if hc : c.val < R.readerCount x then some ((RecordCodeLegs.ofSlots R hq laws).rdBlock x ⟨c.val, hc⟩)
        else none) = some b at hb
      simp [hc] at hb
  exact key _ hκ b h

/-! ## The support of the record lies in the domain -/

variable {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d)

/-- **A tuple of blocks at which the record on the variables does not vanish lies in the domain of the text**
(Lemmas 14.34 and 14.36): it decodes into codes of the variables carried by a labelling with a nonzero
record; at an occurrence the code is that of a permitted list, whose slot block is the block of the occurrence, read
by the layout through the twisted slots; at a reader the code is a slot of its letter, whose leg is the global number of
the slot. -/
theorem support_subset_textDomain [R.PrincipalReaders] (Fr : Expr.Labels R.Perms readers E → L.K)
    (hG : ∀ ℓ, Fr ℓ ≠ 0 → ∀ f, ∃ g ∈ G f, (Expr.encode code hr E ℓ)[(sel (T.occIdx E sel f) : ℕ)]? = some (code g))
    (z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q)
    (hz : blockRecord (T.textWidth laws hq E sel)
      (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex)
      (marginal sel (Expr.tupleRecord code Fr)) z ≠ 0) :
    T.TextDomain laws hq E sel Φ τ tw π hτπ hπ G hΦ words z := by
  classical
  -- the codes of the variables and a labelling with a nonzero record carrying them
  have hdec : ∃ cz, Decodes (T.textWidth laws hq E sel)
      (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex) cz z := by
    by_contra hn
    apply hz
    unfold blockRecord
    rw [dite_eq_right hn]
  set cz := Classical.choose hdec with hcz
  have hD : Decodes (T.textWidth laws hq E sel)
      (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex) cz z :=
    Classical.choose_spec hdec
  have hz' : marginal sel (Expr.tupleRecord code Fr) cz ≠ 0 := by
    intro h0
    apply hz
    unfold blockRecord
    rw [dite_eq_left hdec]
    exact h0
  unfold marginal at hz'
  obtain ⟨w, hw, hFw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
  have hwsel : w ∘ sel = cz := (Finset.mem_filter.mp hw).2
  rw [Expr.tupleRecord_eq_sum code hr] at hFw
  obtain ⟨ℓ, hℓ, hFℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hFw
  have hℓw : Expr.codeTuple code hr E ℓ = w := (Finset.mem_filter.mp hℓ).2
  have hcode : ∀ j, (Expr.encode code hr E ℓ)[(sel j : ℕ)]? = some (cz j) := by
    intro j
    rw [List.getElem?_eq_getElem (by rw [Expr.length_encode]; exact (sel j).isLt), ← hwsel, ← hℓw]
    rfl
  -- the occurrences
  have hocc : ∀ f, ∃ g ∈ G f, ∀ i : Fin R.slotWidth,
      blocksOf (T.textWidth laws hq E sel) z (T.occIdx E sel f)
        (Fin.cast (T.textWidth_occ laws hq E sel f).symm i) = R.slotBlock hq g i := by
    intro f
    obtain ⟨g, hgG, hg⟩ := hG ℓ hFℓ f
    have hcz' : cz (T.occIdx E sel f) = code g := Option.some.inj ((hcode _).symm.trans hg)
    have hκ : Expr.kindShape (T.liftKindAt 1 E (sel (T.occIdx E sel f))).kindIndex = .perm := by
      rw [T.kindShape_kindIndex_liftKindAt, liftKindAt_occIdx]
    obtain ⟨g', hw', hc', hb⟩ := kindBlocks_perm laws hq code hκ (hD (T.occIdx E sel f))
    have hgg : g' = g := code.injective (hc'.symm.trans hcz')
    subst hgg
    exact ⟨g', hgG, fun i => hb i⟩
  -- the readers
  have hrd : ∀ r, ∃ i : Fin (R.readerCount (T.rdLetter E sel r)), ∀ k : Fin 1,
      blocksOf (T.textWidth laws hq E sel) z (T.rdIdx E sel r) (Fin.cast (T.textWidth_rd laws hq E sel r).symm k) =
        Fin.castLE hq (R.globalSlot ⟨R.letterSort (T.rdLetter E sel r), R.readerSlot _ i⟩) := by
    intro r
    have hκ : Expr.kindShape (T.liftKindAt 1 E (sel (T.rdIdx E sel r))).kindIndex = .reader (T.rdLetter E sel r) := by
      rw [T.kindShape_kindIndex_liftKindAt, liftKindAt_rdIdx]
    obtain ⟨i, hw', -, hb⟩ := kindBlocks_reader laws hq code hκ (hD (T.rdIdx E sel r))
    exact ⟨i, fun k => hb k⟩
  choose g hgG hgb using hocc
  choose ir hir using hrd
  have hsort : ∀ r, R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)) = R.letterSort (T.rdLetter E sel r) :=
    fun r => R.sortFrameSort_code Φ _ (hΦ r)
  refine ⟨(T.textLayout_zstar_iff laws hq E sel Φ τ tw π hτπ hπ G hΦ words z).mpr
    ⟨_, fun r => Fin.cast (congrArg R.slots (hsort r)).symm (R.readerSlot _ (ir r)),
      blockLayout_reads R hq Φ _ _ _ τ tw π hτπ hπ G _ _ _ words words.length [] z g hgG hgb _ fun r => ?_⟩,
    fun f => ⟨g f, hgG f, funext fun i => hgb f i⟩,
    fun r => ⟨Fin.cast (congrArg R.slots (hsort r)).symm (R.readerSlot _ (ir r)), ?_⟩⟩
  · rw [hir r]
    change _ = Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ (R.sortFrameCode Φ _ (hΦ r)),
      Fin.cast (congrArg R.slots (hsort r)).symm (R.readerSlot _ (ir r))⟩)
    congr 2
    exact Sigma.ext (hsort r).symm ((Fin.heq_ext_iff (congrArg R.slots (hsort r)).symm).mpr rfl)
  · funext k
    rw [Subsingleton.elim k 0, hir r 0]
    simp only [Matrix.cons_val_fin_one]
    congr 2
    exact Sigma.ext (hsort r).symm ((Fin.heq_ext_iff (congrArg R.slots (hsort r)).symm).mpr rfl)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
