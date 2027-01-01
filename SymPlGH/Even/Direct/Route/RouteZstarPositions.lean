module

public import SymPlGH.Even.Direct.Route.RouteZstarCombine
public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The labels of the gate of the carried positions at the positions of the text

Lemma 14.36 (each condition of `Z_*` is the pullback of the equality relation),
read in the labelled frame of Section 14.

The gate reads a carried variable at its offset, the lift at which the layout of the text reads it. On a domain read by
the layout of the text and decoding into codes, the data of the test at a carried position either fail the guards
everywhere, or compare everywhere the start of the reader variable of the position (`textStart`) with the image of
a fixed start, of a reader variable or a fixed slot, under the value of a fixed free word at the stored lists of the
leaves (`crDataAt_positions`): the offsets, the start readers and the member do not depend on the point, the start of
the label is read at the variable of its mark at its offset (`startReaders_lookup`), and the list of the member is the
value of its free word (`listHom_pairValue_lift`). Both codes are then slot codes at positions of the text, which
combine (`LiftedLetters.slotCode_combine`), so every label of the gate combines on the domain (`crLabel_combine_route`),
the premise `hcomb` of the equality-gate fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The guards of the test -/

section Guards

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}

/-- **No slots are compared at a variable without the offset of a reader.** -/
theorem crSlots_none_of_offset {z : CrData R₀ RT H d} (h : ∀ a₀ π, z.1 ≠ some (some a₀, π)) :
    crSlots T τ z = none := by
  obtain ⟨o1, rest⟩ := z
  rcases o1 with _ | ⟨_ | a₀, π⟩
  · rfl
  · rfl
  · exact absurd rfl (h a₀ π)

/-- **No slots are compared when the start reader is not typed.** -/
theorem crSlots_none_of_typing {z : CrData R₀ RT H d} {a₀ : Fin R₀.letters} {π : H} {st : H × Fin R₀.letters}
    (h1 : z.1 = some (some a₀, π)) (h5 : z.2.2.2.1 = st)
    (hty : ¬ ∃ u : H, RT.letterSort (T.lo (st.1 * u⁻¹) st.2) = RT.letterSort (T.lo 1 a₀)) :
    crSlots T τ z = none := by
  obtain ⟨o1, o2, y, st', sv, m⟩ := z
  change o1 = _ at h1
  change st' = _ at h5
  subst h1 h5
  simp only [crSlots, hty, ↓reduceIte, dite_eq_ite, ite_self]

/-- **The slots compared when the guards hold**: the slot `yv` of the typed letter of the variable at its offset, and
the image of the slot `sv` of the start reader under the list of the member. -/
theorem crSlots_eq_some {z : CrData R₀ RT H d} {a₀ : Fin R₀.letters} {π : H} {st : H × Fin R₀.letters}
    {yv sv : ℕ} (h1 : z.1 = some (some a₀, π)) (h5 : z.2.2.2.1 = st) (hy : (z.2.2.1.map Fin.val).getD 0 = yv)
    (hs : (z.2.2.2.2.1.map Fin.val).getD 0 = sv) (hd : yv < d) (hiv : yv < RT.readerCount (T.lo π a₀))
    (his : sv % R₀.readerCount a₀ < RT.readerCount (T.lo st.1 st.2))
    (hty : ∃ u : H, RT.letterSort (T.lo (st.1 * u⁻¹) st.2) = RT.letterSort (T.lo 1 a₀)) :
    crSlots T τ z = some (⟨RT.letterSort (T.lo π a₀), RT.readerSlot _ ⟨yv, hiv⟩⟩,
      (RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2) ⟨RT.letterSort (T.lo st.1 st.2), RT.readerSlot _ ⟨_, his⟩⟩) := by
  obtain ⟨o1, o2, y, st', sv', m⟩ := z
  change o1 = _ at h1
  change st' = _ at h5
  change (y.map Fin.val).getD 0 = _ at hy
  change (sv'.map Fin.val).getD 0 = _ at hs
  subst h1 h5 hy hs
  simp only [crSlots, hd, hiv, his, hty, ↓reduceIte, ↓reduceDIte]

variable {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q} {D : (Fin n → Fin q) → Prop} {hq : RT.slotWidth ≤ q}

/-- **The two codes compared by the test combine where the guards fail everywhere**: they are constant. -/
theorem crSlot_combine_none (h2 : 2 ≤ q) (hpres : PreservesRelation op D) (malTsev : IsMalTsev op)
    {Dz : (Fin n → Fin q) → CrData R₀ RT H d} (H : ∀ z, D z → crSlots T τ (Dz z) = none) :
    LabelCombines op D Dz (crSlotA T τ hq h2) ∧ LabelCombines op D Dz (crSlotB T τ hq h2) := by
  have idem : ∀ x, op x x x = x := fun x => malTsev.1 x x
  refine ⟨fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_, fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_⟩ <;>
    simp only [crSlotA, crSlotB, H _ (hpres _ _ _ d₁ d₂ d₃), H z₁ d₁, H z₂ d₂, H z₃ d₃, idem]

end Guards

/-! ## The positions of the text compared at a carried position -/

section Route

attribute [local instance] Classical.propDecidable

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (laws : RT.Laws) (M : MoritaLines RT laws) {q : ℕ} (hq : RT.slotWidth ≤ q) (h2 : 2 ≤ q) (Φ : Finset RT.sorts)
  (σΦ : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm RT.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws (EvenProg.outPC T X ws) hE M f) x).1 = σΦ f x.1)
  (hπ : ∀ f s, σΦ f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Set RT.Perms)
  (hΦ : ∀ r, RT.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)
  (dflt : (s : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE)))) →
    Fin (RT.slots (RT.sortFrameSort Φ (RT.sortFrameCode Φ _ (hΦ s)))))

omit [Fintype H] in
include hE in
/-- **The kind of a variable of the text with the offset of a reader** is the reader of its typed letter at the
offset. -/
theorem kindAt_of_offset {i : ℕ} {a₀ : Fin R₀.letters} {π : H}
    (h : (CExpr.liftOffsets T X ws c)[i]? = some (some a₀, π)) :
    i < ps.length ∧ T.kindAt 1 e (ps.getD i 0) = .reader (T.lo π a₀) := by
  have hlen : (CExpr.liftOffsets T X ws c).length = ps.length := by
    rw [length_liftOffsets, CExpr.length_varKinds X ws c hE]
  have hi : i < (CExpr.liftOffsets T X ws c).length := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨hlen ▸ hi, ?_⟩
  have hk := kind_eq_offsetKind T X ws hE i hi
  rw [show (CExpr.liftOffsets T X ws c).getD i (none, 1) = (some a₀, π) by
    rw [List.getD_eq_getElem?_getD, h]; rfl] at hk
  simpa [LiftedLetters.kindAt, offsetKind, mul_one] using hk

/-- **The data of the test at a carried position compare positions of the text** (Lemma 14.36): on a domain read by
the layout of the text and decoding into codes, when the marks are at reader variables, the data of the test at the
carried position `k` fail the guards everywhere, or compare everywhere the start of a reader variable `r` with the
image of a fixed start (of a reader variable, or a fixed slot) under the value of a fixed free word at the stored
lists of the leaves. -/
theorem crDataAt_positions [RT.PrincipalReaders]
    (D : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Prop)
    (cz : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Fin ps.length → Fin d)
    (hdec : ∀ z, D z → Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots RT hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)
    (hz : ∀ z, D z → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ
      (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words z)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hcount : ∀ x, 0 < RT.readerCount x)
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ)
    (hmk : ∀ s ∈ mk, ∃ a π, (CExpr.liftOffsets T X ws c)[s.2]? = some (some a, π)) (k : ℕ) :
    (∀ z, D z → crSlots T τ (crDataAt T τ X code act hact hmul c ws (List.ofFn (cz z)) S Pc mk tbl rl fr k) =
      none) ∨
    ∃ (r : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))))
      (p : FreeGroup ℕ × (Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))) ⊕ Σ s, Fin (RT.slots s))),
      ∀ z, D z → crSlots T τ (crDataAt T τ X code act hact hmul c ws (List.ofFn (cz z)) S Pc mk tbl rl fr k) =
        some (T.textStart laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ
            hτπ hπ G hΦ words dflt z r,
          listValue τ (fun z => liftLeaf T code (EvenProg.outPC T X ws) c (List.ofFn (cz z))) z p.1
            (p.2.elim (T.textStart laws hq e (CExpr.selectOf X ws hE) Φ τ
              (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words dflt z) id)) := by
  have hTS := textStarts_liftLeaf T X ws hE code hq Φ τ (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G
    hΦ words dflt D cz hdec hz
  unfold crDataAt
  generalize S.carried.getD k (0, (0, 0, false), 0) = ent
  obtain ⟨w, t, i⟩ := ent
  rcases hoi : (CExpr.liftOffsets T X ws c)[i]? with _ | ⟨_ | a₀, πi⟩
  · left
    intro z _
    refine crSlots_none_of_offset T τ fun a π h => ?_
    change (CExpr.liftOffsets T X ws c)[i]? = _ at h
    rw [hoi] at h
    cases h
  · left
    intro z _
    refine crSlots_none_of_offset T τ fun a π h => ?_
    change (CExpr.liftOffsets T X ws c)[i]? = _ at h
    rw [hoi] at h
    cases h
  obtain ⟨hi, hki⟩ := kindAt_of_offset T X ws hE hoi
  obtain ⟨r, hr⟩ := hTS i hi _ hki
  -- the start reader of the label of the letter
  rcases hf : mk.find? (fun s => s.1 == CutGraph.nodeLabelT tbl rl fr t.1) with _ | s
  · -- no mark: the start is a fixed slot
    have h5 : ∀ (y : List (Fin d)) val,
        (crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk (CutGraph.nodeLabelT tbl rl fr) val
          (labelDefault X Pc) (w, t, i) : CrData R₀ RT H d).2.2.2.1 =
          (1, labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1)) := by
      intro y val
      show ((startReaders (labelDefault X Pc) (CExpr.liftOffsets T X ws c) mk)[(mk.map Prod.fst).idxOf
        (CutGraph.nodeLabelT tbl rl fr t.1)]?).getD (1, labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1)) = _
      rw [startReaders_lookup, hf]
    by_cases hty : ∃ u : H, RT.letterSort (T.lo ((1 : H) * u⁻¹) (labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1)))
      = RT.letterSort (T.lo 1 a₀)
    · right
      refine ⟨r, (groupWordValue S.words FreeGroup.of w,
        .inr ⟨RT.letterSort (T.lo 1 (labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1))),
          RT.readerSlot _ ⟨0, hcount _⟩⟩),
        fun z hzD => ?_⟩
      obtain ⟨is, hisy, hts⟩ := hr z hzD
      obtain ⟨v, hv, hvi⟩ := Option.map_eq_some_iff.mp hisy
      have hyv : (((List.ofFn (cz z))[i]?).map Fin.val).getD 0 = is.val := by rw [hisy]; rfl
      have hsv : (((mk.find? fun s => s.1 == CutGraph.nodeLabelT tbl rl fr t.1).bind
          fun s => (List.ofFn (cz z))[s.2]?).map Fin.val).getD 0 = 0 := by rw [hf]; rfl
      have his : 0 % R₀.readerCount a₀ <
          RT.readerCount (T.lo (1 : H) (labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1))) := by
        rw [Nat.zero_mod]
        exact hcount _
      rw [crSlots_eq_some T τ hoi (h5 _ _) hyv hsv (by rw [← hvi]; exact v.isLt) is.isLt his hty, hts]
      refine congrArg some (Prod.ext rfl ?_)
      show (RT.slotSigma (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c
          (List.ofFn (cz z))) w).left * τ (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c
          (List.ofFn (cz z))) w).right) _ = _
      rw [listHom_pairValue_lift hact hmul]
      congr 1
    · left
      intro z _
      exact crSlots_none_of_typing T τ hoi (h5 _ _) hty
  · -- a mark at a reader variable: the start of that variable
    obtain ⟨a_s, π_s, hos⟩ := hmk s (List.mem_of_find?_eq_some hf)
    obtain ⟨hs2, hks⟩ := kindAt_of_offset T X ws hE hos
    obtain ⟨r_s, hrs⟩ := hTS s.2 hs2 _ hks
    have h5 : ∀ (y : List (Fin d)) val,
        (crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk (CutGraph.nodeLabelT tbl rl fr) val
          (labelDefault X Pc) (w, t, i) : CrData R₀ RT H d).2.2.2.1 = (π_s, a_s) := by
      intro y val
      show ((startReaders (labelDefault X Pc) (CExpr.liftOffsets T X ws c) mk)[(mk.map Prod.fst).idxOf
        (CutGraph.nodeLabelT tbl rl fr t.1)]?).getD (1, labelDefault X Pc (CutGraph.nodeLabelT tbl rl fr t.1)) = _
      rw [startReaders_lookup, hf]
      dsimp only
      rw [hos]
    by_cases hty : ∃ u : H, RT.letterSort (T.lo (π_s * u⁻¹) a_s) = RT.letterSort (T.lo 1 a₀)
    · right
      refine ⟨r, (groupWordValue S.words FreeGroup.of w, .inl r_s), fun z hzD => ?_⟩
      obtain ⟨is, hisy, hts⟩ := hr z hzD
      obtain ⟨iss, hissy, htss⟩ := hrs z hzD
      obtain ⟨v, hv, hvi⟩ := Option.map_eq_some_iff.mp hisy
      have hyv : (((List.ofFn (cz z))[i]?).map Fin.val).getD 0 = is.val := by rw [hisy]; rfl
      have hsv : (((mk.find? fun s => s.1 == CutGraph.nodeLabelT tbl rl fr t.1).bind
          fun s => (List.ofFn (cz z))[s.2]?).map Fin.val).getD 0 = iss.val := by
        rw [hf]
        simp only [Option.bind_some]
        rw [hissy]
        rfl
      have hrc : RT.readerCount (T.lo π_s a_s) = R₀.readerCount a₀ := by
        obtain ⟨u, hu⟩ := hty
        have e1 : RT.readerCount (T.lo (π_s * u⁻¹) a_s) = RT.readerCount (T.lo 1 a₀) := by
          rw [RT.readerCount_eq_slots, RT.readerCount_eq_slots, hu]
        rw [hreaders, ← hreaders (π_s * u⁻¹) a_s, e1, hreaders]
      have hmod : iss.val % R₀.readerCount a₀ = iss.val := Nat.mod_eq_of_lt (hrc ▸ iss.isLt)
      have his : iss.val % R₀.readerCount a₀ < RT.readerCount (T.lo (π_s, a_s).1 (π_s, a_s).2) := by
        rw [hmod]
        exact iss.isLt
      rw [crSlots_eq_some T τ hoi (h5 _ _) hyv hsv (by rw [← hvi]; exact v.isLt) is.isLt his hty, hts]
      refine congrArg some (Prod.ext rfl ?_)
      show (RT.slotSigma (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c
          (List.ofFn (cz z))) w).left * τ (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c
          (List.ofFn (cz z))) w).right) _ = _
      rw [listHom_pairValue_lift hact hmul]
      simp only [Sum.elim_inl]
      rw [htss]
      congr 1
      exact congrArg (fun j => (⟨_, RT.readerSlot _ j⟩ : Σ s, Fin (RT.slots s))) (Fin.ext hmod)
    · left
      intro z _
      exact crSlots_none_of_typing T τ hoi (h5 _ _) hty

include dflt in
/-- **The labels of the gate combine on the domain** (Lemma 14.36): on a preserved domain read by the layout of the
text and decoding into codes, closed for the operation, when the marks are at reader variables, every label of the
gate (`crLabel`) at the codes of a point carries the combination of three points to the combination of their labels
(the premise `hcomb` of the equality-gate fold): both codes of a carried position are constant or slot codes at
positions of the text (`crDataAt_positions`, `LiftedLetters.slotCode_combine`). -/
theorem crLabel_combine_route [RT.PrincipalReaders]
    (h1 : τ 1 = 1) (hΦall : ∀ s, s ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Φ) op)
    (closed : hop.Closed (T.textLayout laws hq e (CExpr.selectOf X ws hE) Φ τ
      (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words))
    (D : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Prop) (hD : PreservesRelation op D)
    (cz : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Fin ps.length → Fin d)
    (hdec : ∀ z, D z → Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots RT hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)
    (hz : ∀ z, D z → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ
      (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words z)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hcount : ∀ x, 0 < RT.readerCount x)
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ)
    (hmk : ∀ s ∈ mk, ∃ a π, (CExpr.liftOffsets T X ws c)[s.2]? = some (some a, π)) :
    ∀ l < 2 * S.carried.length, ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
      crLabel T τ X code act hact hmul hq h2 c ws (List.ofFn (cz fun x => op (z₁ x) (z₂ x) (z₃ x))) S Pc mk tbl rl
          fr l =
        op (crLabel T τ X code act hact hmul hq h2 c ws (List.ofFn (cz z₁)) S Pc mk tbl rl fr l)
          (crLabel T τ X code act hact hmul hq h2 c ws (List.ofFn (cz z₂)) S Pc mk tbl rl fr l)
          (crLabel T τ X code act hact hmul hq h2 c ws (List.ofFn (cz z₃)) S Pc mk tbl rl fr l) := by
  intro l _ z₁ z₂ z₃ d₁ d₂ d₃
  have hleaf := fun z hzD => textLeaves_liftLeaf T X ws (EvenProg.outPC T X ws)
    (fun g _ _ h => outPC_eq_wordPerm T X ws g h) hE code M hq Φ τ hτΦ σΦ hτπ hπ G hΦ words (cz := cz z)
    (hdec z hzD) (hz z hzD)
  have hcomb : LabelCombines op D
        (fun z => crDataAt T τ X code act hact hmul c ws (List.ofFn (cz z)) S Pc mk tbl rl fr (l / 2))
        (crSlotA T τ hq h2) ∧
      LabelCombines op D
        (fun z => crDataAt T τ X code act hact hmul c ws (List.ofFn (cz z)) S Pc mk tbl rl fr (l / 2))
        (crSlotB T τ hq h2) := by
    rcases crDataAt_positions T X ws hE code act hact hmul laws M hq Φ σΦ hτπ hπ G hΦ words dflt D cz hdec hz
      hreaders hcount S Pc mk tbl rl fr hmk (l / 2) with hn | ⟨r, p, hp⟩
    · exact crSlot_combine_none T τ h2 hD hop.malTsev hn
    · refine crSlot_combine (h2 := h2) hD hop.malTsev (Or.inr hp) (fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_)
        (fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_)
      · have cA := T.slotCode_combine laws hq e (CExpr.selectOf X ws hE) Φ τ
          (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words h1 hop closed dflt D hD
          (fun z => liftLeaf T code (EvenProg.outPC T X ws) c (List.ofFn (cz z))) hleaf ((1 : FreeGroup ℕ), .inl r)
          (fun z _ => hΦall _)
        simpa using cA z₁ z₂ z₃ d₁ d₂ d₃
      · exact T.slotCode_combine laws hq e (CExpr.selectOf X ws hE) Φ τ
          (occTwist T X ws (EvenProg.outPC T X ws) hE M) σΦ hτπ hπ G hΦ words h1 hop closed dflt D hD
          (fun z => liftLeaf T code (EvenProg.outPC T X ws) c (List.ofFn (cz z))) hleaf p (fun z _ => hΦall _)
          z₁ z₂ z₃ d₁ d₂ d₃
  unfold crLabel crDataAt
  split_ifs
  · exact hcomb.2 z₁ z₂ z₃ d₁ d₂ d₃
  · exact hcomb.1 z₁ z₂ z₃ d₁ d₂ d₃

end Route

end SymPlGH.Record.Direct
