module

public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RouteTextLayout
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Even.Direct.Replay.ReplayLiveKinds
public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The starts of the reference slots of the typed oracle

Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`, a position of the code of its reader), Lemmas 14.34 and 14.37
(the position of a letter is the slot image of its start variable under the product of the decorations on its path),
read at the typed datum (Lemma 14.37: the start reader of a label is the reader of its start at its lift).

Every reference datum of the turn slots of the typed oracle is the typed copy, at some lift, of a letter of a port of
the program, with its label (`exists_of_inl_mem_turnDataL`). So the start of every reference slot whose datum satisfies
a condition `good` is read at its start variable by the start reader of its label (`hstart_of_marks`, the hypothesis
`hstart` of `turnsAtValuesK_route`) as soon as the label of every such reference datum is the label of a start
(`TurnLabelsStarted`), every start is a reader variable reading a letter of the sort `κ` of its label (`MarksKinds`),
every letter of the program has the sort of its label, and the tuple lies in the domain of the entry (`RouteDom`): the
first start of the label reads, at its lift offset, the typed letter of the start reader of the label, and its label in
the tuple is a slot of the letter of the datum.

A label without a start variable is read at the slot `0` by the reading of the starts at the empty turn tuple
(`startsReading_start_unmarked`), and a reference slot whose start reads the slot `0` is at a fixed position: the image
of the slot `0` of the start reader of its label under the value of the product of its member and its decorations
(`turnSlot_of_start_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters of the reference data -/

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

/-- **Every letter of a typed decorated word is the typed copy of a letter of the word at some lift**, with its label.
-/
theorem exists_of_mem_typedDecoWord (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) : ∀ (i : ℕ) (l : H), ∀ t ∈ typedDecoWord T lo tl P i l,
      ∃ u ∈ P.word i, t.2.1 = u.2.1 ∧ ∃ m : H, t.1 = tl u.1 m := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l t ht
    rw [typedDecoWord] at ht
    rw [DecoProgram.word_eq_node P i]
    revert ht
    rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · intro ht
      simp at ht
    · intro ht
      rw [List.mem_singleton] at ht
      subst ht
      exact ⟨(p.1, p.2, []), by simp [DecoNode.read], rfl, l, rfl⟩
    · intro ht
      simp only [DecoNode.read]
      rcases List.mem_append.mp ht with ht | ht
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte] at ht
          obtain ⟨u, hu, h1, h2⟩ := ih j hj l t ht
          exact ⟨u, List.mem_append_left _ (by simpa [hj] using hu), h1, h2⟩
        · simp [hj] at ht
      · by_cases hk : k < i
        · simp only [hk, ↓reduceDIte] at ht
          obtain ⟨u, hu, h1, h2⟩ := ih k hk _ t ht
          exact ⟨u, List.mem_append_right _ (by simpa [hk] using hu), h1, h2⟩
        · simp [hk] at ht
    · intro ht
      simp only [DecoNode.read]
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        obtain ⟨u, hu, h1, m, h2⟩ := ih j hj _ t' (List.mem_reverse.mp ht')
        refine ⟨DecoLetter.dual u, ?_, h1, T.σ (lo u.1) * m, ?_⟩
        · simp only [hj, ↓reduceIte]
          exact List.mem_map_of_mem (List.mem_reverse.mpr hu)
        · change dualLetter t'.1 = tl (dualLetter u.1) (T.σ (lo u.1) * m)
          rw [hdual u.1 m, h2]
      · simp [hj] at ht
    · intro ht
      simp only [DecoNode.read]
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        obtain ⟨u, hu, h1, h2⟩ := ih j hj l t' ht'
        refine ⟨DecoLetter.decorate g u, ?_, h1, h2⟩
        simp only [hj, ↓reduceIte]
        exact List.mem_map_of_mem hu
      · simp [hj] at ht

/-- **Every letter of a typed port is the typed copy of a letter of the port at some lift**, with its label. -/
theorem exists_of_mem_typedDecoPortWord (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) : ∀ t ∈ typedDecoPortWord T lo tl P i b l,
      ∃ u ∈ decoWordAt P i b, t.2.1 = u.2.1 ∧ ∃ m : H, t.1 = tl u.1 m := by
  intro t ht
  cases b
  · simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    obtain ⟨u, hu, h1, m, h2⟩ := exists_of_mem_typedDecoWord T lo tl hdual P i _ t' (List.mem_reverse.mp ht')
    refine ⟨DecoLetter.dual u, ?_, h1, T.σ (lo u.1) * m, ?_⟩
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map_of_mem (List.mem_reverse.mpr hu)
    · change dualLetter t'.1 = tl (dualLetter u.1) (T.σ (lo u.1) * m)
      rw [hdual u.1 m, h2]
  · simp only [typedDecoPortWord, ↓reduceIte] at ht
    simpa [decoWordAt] using exists_of_mem_typedDecoWord T lo tl hdual P i l t ht

variable (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **Every reference datum of a typed term is the typed copy, at some lift, of a decorated letter read by the term**,
with its label. -/
theorem exists_expandM_of_inl_mem_selDataL (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) : ∀ (σ : DecoSel R₀ ℕ) (ls : List H) (dl : ℕ × DecoLetter),
      (Sum.inl dl : SlotDatum RT) ∈ selDataL T lo tl hreaders₀ P σ ls →
      ∃ x ∈ expandM P σ, x.1.2.1 = dl.2.2.1 ∧ ∃ l : H, dl.2.1 = tl x.1.1 l
  | .lit s, ls, dl, h => by
      simp only [selDataL, List.mem_map] at h
      obtain ⟨_, -, h⟩ := h
      cases h
  | .ref j g b, ls, dl, h => by
      simp only [selDataL, List.mem_map] at h
      obtain ⟨t, ht, h⟩ := h
      cases h
      obtain ⟨u, hu, hl, m, hm⟩ := exists_of_mem_typedDecoPortWord T lo tl hdual P j b _ t ht
      exact ⟨(u, g), List.mem_map.mpr ⟨u, hu, rfl⟩, hl.symm, m, hm⟩
  | .cat x y, ls, dl, h => by
      simp only [selDataL, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨z, hz, hzl⟩ := exists_expandM_of_inl_mem_selDataL hdual P x ls dl h
        exact ⟨z, List.mem_append_left _ hz, hzl⟩
      · obtain ⟨z, hz, hzl⟩ := exists_expandM_of_inl_mem_selDataL hdual P y _ dl h
        exact ⟨z, List.mem_append_right _ hz, hzl⟩
  | .dupRef _ _ _ _, _, _, h => by simp [selDataL] at h

/-- **Every reference datum of the turn slots of an expression is the typed copy, at some lift, of a decorated letter
read by the value of some key**, with its label. -/
theorem exists_key_expandM_of_inl_mem_turnDataL
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (P : DecoProgram) :
    ∀ (c : CExpr R₀.signature) (off : ℕ) (dl : ℕ × DecoLetter),
      (Sum.inl dl : SlotDatum RT) ∈ turnDataL T lo tl hreaders₀ turns lifts P c off →
      ∃ off', ∃ x ∈ expandM P ((turns.lookup off').getD (.lit [])), x.1.2.1 = dl.2.2.1 ∧
        ∃ l : H, dl.2.1 = tl x.1.1 l := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro off dl h
      simp only [turnDataL, List.mem_append] at h
      rcases h with h | h
      · exact ihf off dl h
      · exact ihg _ dl h
  | tensor f g ihf ihg =>
      intro off dl h
      simp only [turnDataL, List.mem_append] at h
      rcases h with h | h
      · exact ihf off dl h
      · exact ihg _ dl h
  | table _ _ _ =>
      intro off dl h
      exact ⟨off, exists_expandM_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h⟩
  | identity _ =>
      intro off dl h
      exact ⟨off, exists_expandM_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h⟩
  | cup _ =>
      intro off dl h
      exact ⟨off, exists_expandM_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h⟩
  | cap _ =>
      intro off dl h
      exact ⟨off, exists_expandM_of_inl_mem_selDataL T lo tl hreaders₀ hdual P _ _ dl h⟩
  | occ _ => intro _ _ h; simp [turnDataL] at h
  | read _ => intro _ _ h; simp [turnDataL] at h
  | select _ => intro _ _ h; simp [turnDataL] at h

end Letters

/-! ## The starts of the reference slots -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

/-- **The labels of the reference data are labels of starts** (Lemma 14.34: every strand has a chosen start with a
variable): the label of every reference datum of the turn slots satisfying `good` is the label of a start variable of
the marks. -/
def TurnLabelsStarted (data : List (SlotDatum RT)) (mk : StartMarks) (good : ℕ × DecoLetter → Prop) : Prop :=
  ∀ (m : ℕ) (dl : ℕ × DecoLetter), data[m]? = some (Sum.inl dl) → good dl → dl.2.2.1 ∈ mk.1.map Prod.fst

variable {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (tl : Letter → H → Letter)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The start of a reference slot is read at its start variable by the start reader of its label**
(Lemmas 14.34 and 14.37), for the turn data `data` of any oracle and the reference data satisfying a
condition `good`: when every reference datum is the typed copy, at some lift, of a decorated letter with its label
whose letter has the sort of its label, the label of every reference datum satisfying `good` is the label of a start,
every start is a reader variable of a letter of the sort of its label, and the tuple lies in the domain of the entry.
The first start of the label reads, at its lift offset, the typed letter of the start reader of the label
(`liftKind_var_of_offset`); its label in the tuple is a slot of the letter of its variable, whose sort is the sort of
the typed letter of the datum read through `untyped`, so the reading of the starts reads it there
(`startsReading_start`). -/
theorem hstart_of_marks [R₀.PrincipalReaders] {d : ℕ} {readers : Fin R₀.letters → ℕ}
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R₀.readerCount a) (c : CExpr R₀.signature) (mk : StartMarks)
    (a₀ : ℕ × ℕ → Fin R₀.letters) (κ : ℕ × ℕ → R₀.sorts) {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (data : List (SlotDatum RT))
    (good : ℕ × DecoLetter → Prop)
    (hdata : ∀ (m : ℕ) (dl : ℕ × DecoLetter), data[m]? = some (Sum.inl dl) →
      ∃ u : DecoLetter, dl.2.2.1 = u.2.1 ∧ (∃ l : H, dl.2.1 = tl u.1 l) ∧ R₀.letterSort (X.letterOf u.1) = κ u.2.1)
    (hcov : TurnLabelsStarted data mk good)
    (hread : ∀ s ∈ mk.1, ∃ a, (CExpr.varKinds c)[s.2]? = some (some a))
    (hkind : MarksKinds κ c mk)
    {G : Type} [One G] (code : G ↪ Fin d) (natural : Fin R₀.signature.coupons → H → Prop)
    (outP : CExpr R₀.signature → H) (y : List (Fin d)) (hy : RouteDom readers code natural outP c y)
    (decoVal : ℕ → R₀.Perms) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter), data[m]? = some (Sum.inl dl) → good dl →
      (T.liftKinds 1 e).getD (ps.getD (turnStartVar mk.1 data m) 0) .unit =
          .reader (T.lo (routeStart T X ws c mk a₀ dl.2.2.1).1 (routeStart T X ws c mk a₀ dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 data m]?).map Fin.val =
          some ((startsReading X ws letterCup hpos mk c y [] decoVal).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
  intro m dl hdm hgood
  -- the first start of the label
  obtain ⟨s₀, hs₀, hl₀⟩ := List.mem_map.mp (hcov m dl hdm hgood)
  obtain ⟨s, hfind⟩ := find?_isSome_of_mem hs₀
  rw [hl₀] at hfind
  obtain ⟨hs, hsl⟩ := find?_label hfind
  -- a reader variable, with its lift offset
  obtain ⟨a, ha⟩ := hread s hs
  have hoff' : ((CExpr.liftOffsets T X ws c)[s.2]?).map Prod.fst = some (some a) := by
    rw [← List.getElem?_map, map_fst_liftOffsets T X ws c, ha]
  obtain ⟨q, hq, hq1⟩ := Option.map_eq_some_iff.mp hoff'
  have hoff : (CExpr.liftOffsets T X ws c)[s.2]? = some (some a, q.2) := by rw [hq, ← hq1]
  -- its label in the tuple
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp ha
  have hly : s.2 < y.length := by rw [hy.1]; exact hlt
  have hdec := hy.2.1 s.2 (some a) y[s.2] ha (List.getElem?_eq_getElem hly)
  change (y[s.2] : Fin d).val < readers a at hdec
  -- the sort of the letter of the datum
  obtain ⟨u, hlab, ⟨m₀, hletter⟩, hsu⟩ := hdata m dl hdm
  have hsa : R₀.letterSort a = R₀.letterSort (X.letterOf u.1) := by
    rw [hkind s hs a ha, hsu, hsl, hlab]
  have hvlt : (y[s.2] : Fin d).val < R₀.readerCount (untyped (loT dl.2.1)) := by
    have hcnt : R₀.readerCount (untyped (loT dl.2.1)) = readers a := by
      rw [hcount, hletter, hlo, hreaders₀, ← hreaders 1 a, hreaders₀]
      simp only [R₀.readerCount_eq_slots, hsa]
    rw [hcnt]
    exact hdec
  -- the start variable and the start reader of the label
  have hsv : turnStartVar mk.1 data m = s.2 := by simp [turnStartVar, hdm, hfind]
  have hrs : routeStart T X ws c mk a₀ dl.2.2.1 = (q.2, a) := by simp [routeStart, hfind, hoff]
  rw [hsv, hrs]
  refine ⟨liftKind_var_of_offset T X ws hE hoff, ?_⟩
  rw [startsReading_start X ws letterCup hpos mk c y [] decoVal dl.2.2.1 s hfind]
  unfold slotVal
  rw [List.getElem?_eq_getElem hly]
  simp [Nat.mod_eq_of_lt hvlt]

/-- **A label without a start variable is read at the slot `0`** by the reading of the starts at the empty turn tuple:
its label is not found among the starts at a variable, and the empty turn tuple reads `0` at every turn slot. -/
theorem startsReading_start_unmarked {d : ℕ}
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R₀.readerCount a) (mk : StartMarks) (c : CExpr R₀.signature) (y : List (Fin d))
    (decoVal : ℕ → R₀.Perms) (lab : ℕ × ℕ) (hs : mk.1.find? (fun s => s.1 == lab) = none) (b : Fin R₀.letters) :
    ((startsReading X ws letterCup hpos mk c y [] decoVal).start lab b : ℕ) = 0 := by
  simp only [startsReading, startReading, marksSlot, hs]
  split <;> simp [slotVal]

end Starts

/-! ## The reference slots without a start variable -/

section Unstarted

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A reference slot whose start reads the slot `0` is at a fixed position** (Lemmas 13.27, 14.34 and 14.37): when
the oracle values are typed at the lifts `lifts` of their turn coordinates (`TypedRefsL`)
and the reading `D₀` reads the start of the label of a reference datum at the slot `0`, the turn `m` of the tuple read
from the typed oracle is a slot `i` of the typed letter of the datum whose global slot is the image of the slot `0` of
the start reader of the label under the value of the product of the member and the decorations of the slot
(`oracleTurnsL_typed`): the word and the slot do not depend on the tuple. -/
theorem turnSlot_of_start_zero [RT.PrincipalReaders]
    {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i u →
      TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P turns lifts c)
    (m : ℕ) (dl : ℕ × DecoLetter) (hdm : (turnDataL T lo tl hreaders₀ turns lifts P c 0)[m]? = some (.inl dl))
    (hzero : (D₀.start dl.2.2.1 (untyped (loT dl.2.1)) : ℕ) = 0) (s₀ : Σ s, Fin (RT.slots s))
    (hs₀ : s₀.1 = RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2)) (hs₀' : (s₀.2 : ℕ) = 0) :
    ∃ (u : Fin d) (i : Fin (RT.readerCount (loT dl.2.1))),
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
          (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) P act κ))
        (fun off => tdOracleL T lo hreaders₀ P
          (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts off) c 0)[m]? = some u ∧
      u.val = i.val ∧
      (⟨RT.letterSort (loT dl.2.1), RT.readerSlot (loT dl.2.1) i⟩ : Σ s, Fin (RT.slots s)) =
        turnValue H τ base P (turnDataL T lo tl hreaders₀ turns lifts P c 0) leaf m s₀ := by
  set data := turnDataL T lo tl hreaders₀ turns lifts P c 0 with hdata
  have key := oracleTurnsL_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P
    (pairValue hτ.act hτ.mul base leaf) κ hκ turns lifts c htyped c 0 (by omega)
  obtain ⟨t, ht, e, htv, hrel⟩ := forall₂_getElem? key hdm
  obtain ⟨x, i⟩ := e
  obtain ⟨he1, is, his, heq⟩ := hrel
  change x = loT dl.2.1 at he1
  subst he1
  -- the start of the label is the slot `s₀`
  have hs : (⟨RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2), is⟩ : Σ s, Fin (RT.slots s)) = s₀ := by
    obtain ⟨s, k⟩ := s₀
    simp only at hs₀ hs₀'
    subst hs₀
    rw [show is = k from Fin.ext (by rw [his, hzero, hs₀'])]
  refine ⟨t, i, ht, htv, ?_⟩
  -- the product node of the slot
  have hes : ∀ e ∈ turnEntries H base P data, e.1 < base.length ∧ ∀ h ∈ e.2, h < base.length := by
    intro e he
    obtain ⟨sd', -, rfl⟩ := List.mem_map.mp he
    cases sd' with
    | inl dl' =>
        refine ⟨guardAddr_lt hbase _, fun h hh => ?_⟩
        obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh
        exact guardAddr_lt hbase _
    | inr _ => exact ⟨(List.getElem?_eq_some_iff.mp hbase).1, fun h hh => absurd hh List.not_mem_nil⟩
  obtain ⟨-, -, hval⟩ := productWords_spec
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) _ base hes
  have hent : (turnEntries H base P data)[m]? =
      some (guardAddr base dl.1, (dl.2.2.2.map (decoOfAddr H P)).map (guardAddr base)) := by
    simp [turnEntries, hdm]
  obtain ⟨w, hw, hwv⟩ := hval m _ hent
  rw [← hs]
  unfold turnValue
  rw [heq, show (productWords base (turnEntries H base P data)).2.getD m 0 = w by
    rw [List.getD_eq_getElem?_getD, hw, Option.getD_some]]
  rw [pairValue_list hτ.act hτ.mul, ← listHom_apply hτ.act hτ.mul]
  congr 2
  change _ = groupWordValue (productWords base (turnEntries H base P data)).1
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) w
  rw [hwv, groupWordValue_guardAddr hbase, List.map_map]
  unfold decoPair
  congr 1
  rw [List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun k _ => ?_
  exact (groupWordValue_guardAddr hbase _ _).symm

end Unstarted

end SymPlGH.Record.Direct
