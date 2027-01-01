module

public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.Replay.ReplayLiveLift
public import SymPlGH.Even.Direct.LabelledTextLifts

/-!
# The typed state of the instrumented elimination

Lemma 14.37 (a key is kept only when its sort action sends the start sorts, after the stored decorations, to the
prescribed global reader sorts, and every key so generated is typed by the propagation rules), Lemma 13.25 (the
propagation of the lifts), on the instrumented elimination of Lemmas 14.23, 14.34 and 14.37.

A node state of the elimination read at the right lift `ρ` has its ports at the left lifts of the rest of its row
(`rowPortLift`), and every run of a port at the lift after the runs before it. A run is typed by its member, read in `H`
at the twists of the leaves and the values of the frames (`StRun`). A state is typed (`TypedSt`) when, at every right
lift, every reading of the leaves at the twists of their occurrences (`LeafAt`) and every value of the frames, with
the readers of its strand starts the start readers of their labels (`ReadsAt`):

* every read run (an entering run free of frames, its strand starting at its read) is typed;
* every leaving run of rank at most `r` is typed when every entering run with a frame of rank below `r` is;
* every oracle value is typed at the lifts of the turn coordinates of its word node when every entering run with a
  frame is.

The rotation of a node by its first port keeps a typed state typed (`typedSt_rotNodeW`): the moved runs keep the
product of their lift and their twist, since the top label of the state is its twist; the read cup reads the moved
port forward and its genuine dual, and the read cap the port before the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Runs of segments -/

section Segs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **The run `i` of a list of segments read from the lift `l` is typed by the twist `h`**: its segment types its port
at the lift after the segments before it, times `h`. -/
def SegTyped (ss : List (ℕ × Bool)) (l : H) (i : ℕ) (h : H) : Prop :=
  TypesPort T lo st tw P (ss.getD i (0, false)) (wordPerm T.σ (segsLetters lo P (ss.take i)) * l * h)

omit [Group H] in
/-- The letters of segments headed by `s` start with the letters of `s`. -/
theorem segsLetters_cons (s : ℕ × Bool) (ss : List (ℕ × Bool)) :
    segsLetters lo P (s :: ss) = segLetters lo P s ++ segsLetters lo P ss := rfl

omit [Group H] in
/-- The letters of concatenated segments are the concatenated letters. -/
theorem segsLetters_append (ss ss' : List (ℕ × Bool)) :
    segsLetters lo P (ss ++ ss') = segsLetters lo P ss ++ segsLetters lo P ss' := by
  simp [segsLetters]

/-- **A selection of runs is typed exactly when each run is**, each at the lift after the runs before it. -/
theorem typedSelH_segs : ∀ (ss : List (ℕ × Bool)) (hs : List H) (l : H), ss.length = hs.length →
    (TypedSelH T lo st tw P (catSels (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) ss hs)) l ↔
      ∀ i < ss.length, SegTyped T lo st tw P ss l i (hs.getD i 1))
  | [], [], l, _ => by simp [catSels, TypedSelH]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: ss, g :: hs, l, h => by
      have ih := typedSelH_segs ss hs (wordPerm T.σ (segLetters lo P s) * l) (by simpa using h)
      simp only [List.zipWith_cons_cons, catSels, TypedSelH, decoSelLetters]
      rw [ih]
      constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero =>
            simp only [SegTyped, List.getD_cons_zero, List.take_zero, segsLetters, List.flatMap_nil,
              wordPerm_nil, one_mul]
            exact h0
        | succ i =>
            have := hr i (by simpa using hi)
            simp only [SegTyped, List.getD_cons_succ, List.take_succ_cons, segsLetters_cons, wordPerm_append,
              mul_assoc] at this ⊢
            exact this
      · intro hall
        refine ⟨?_, fun i hi => ?_⟩
        · have := hall 0 (by simp)
          simpa [SegTyped, segsLetters] using this
        · have := hall (i + 1) (by simpa using hi)
          simp only [SegTyped, List.getD_cons_succ, List.take_succ_cons, segsLetters_cons, wordPerm_append,
            mul_assoc] at this ⊢
          exact this

omit [Group H] in
/-- The letters of a selection of runs are those of its segments. -/
theorem decoSelLetters_segs {G : Type} : ∀ (ss : List (ℕ × Bool)) (hs : List G), ss.length = hs.length →
    decoSelLetters lo P (catSels (R := R₀) (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) ss hs)) =
      segsLetters lo P ss
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, g :: hs, h => by
      simp only [List.zipWith_cons_cons, catSels, decoSelLetters, segsLetters_cons]
      rw [decoSelLetters_segs ss hs (by simpa using h)]

omit [Group H] in
/-- The letters of the turn of a read cup or read cap over a port are the letters of the segments of the dual port,
then those of the port. -/
theorem decoSelLetters_pairTurn {G : Type} (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (a b : List G)
    (ha : (portSegsW segs (q.1, !q.2)).length = a.length) (hb : (portSegsW segs q).length = b.length) :
    decoSelLetters lo P (DecoSel.cat (runSel (R := R₀) segs (q.1, !q.2) a) (runSel segs q b)) =
      segsLetters lo P (portSegsW segs (q.1, !q.2)) ++ segsLetters lo P (portSegsW segs q) := by
  simp only [decoSelLetters, runSel]
  rw [decoSelLetters_segs lo P _ _ ha, decoSelLetters_segs lo P _ _ hb]

/-- The selection of runs under members read in a group. -/
alias runSel_map' := SymPlGH.Record.Direct.runSel_map_any

omit [Group H] in
/-- Concatenated reference selections of zipped segments are the reference selection. -/
theorem zipWith_ref_eq_refsSel : ∀ (ss : List (ℕ × Bool)) (hs : List H),
    catSels (R := R₀) (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) ss hs) = refsSel (ss.zip hs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | s :: ss, g :: hs => by
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, refsSel, List.map_cons, catSels]
      rw [zipWith_ref_eq_refsSel ss hs]
      rfl

/-- The segments of a port read backwards. -/
def flipSeg (s : ℕ × Bool) : ℕ × Bool := (s.1, !s.2)

omit [Group H] in
/-- The port segments of a flipped port are the reversed flipped segments. -/
theorem portSegsW_dual (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) :
    portSegsW segs (q.1, !q.2) = ((portSegsW segs q).map flipSeg).reverse := by
  obtain ⟨e, b⟩ := q
  cases b
  · simp [portSegsW, flipSeg]
  · simp only [portSegsW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_reverse, List.map_map,
      List.reverse_reverse]
    conv_lhs => rw [← List.map_id (segs e)]
    refine List.map_congr_left fun s _ => ?_
    simp [flipSeg]

omit [Group H] in
/-- Flipping zipped segments zips the reversed flipped segments with the reversed lifts. -/
theorem flipSegs_zip : ∀ (ss : List (ℕ × Bool)) (hs : List H), ss.length = hs.length →
    flipSegs (ss.zip hs) = ((ss.map flipSeg).reverse).zip hs.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, g :: hs, h => by
      have ih := flipSegs_zip ss hs (by simpa using h)
      have hl : ((ss.map flipSeg).reverse).length = hs.reverse.length := by simpa using h
      simp only [flipSegs, List.zip_cons_cons, List.map_cons, List.reverse_cons] at ih ⊢
      rw [ih, List.zip_append hl]
      rfl

variable (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- **The genuine dual of the runs of a port, read at the lift after the port, is typed exactly when the runs are**
(Lemma 14.37: at a turn the order is reversed and the change of type inverted). -/
theorem typedSelH_runSel_dual (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) (hs : List H)
    (hl : (portSegsW segs q).length = hs.length) (l : H) :
    TypedSelH T lo st tw P (runSel segs (q.1, !q.2) hs.reverse)
        (wordPerm T.σ (segsLetters lo P (portSegsW segs q)) * l) ↔
      TypedSelH T lo st tw P (runSel segs q hs) l := by
  have e1 : runSel (R := R₀) segs q hs = refsSel ((portSegsW segs q).zip hs) :=
    zipWith_ref_eq_refsSel _ _
  have e2 : runSel (R := R₀) segs (q.1, !q.2) hs.reverse = refsSel (flipSegs ((portSegsW segs q).zip hs)) := by
    rw [flipSegs_zip _ _ hl, runSel, portSegsW_dual]
    exact zipWith_ref_eq_refsSel _ _
  have e3 : ((portSegsW segs q).zip hs).map Prod.fst = portSegsW segs q := by
    rw [List.map_fst_zip]
    omega
  rw [e1, e2]
  have := typedSelH_refsSel_dual T lo st tw P hmate ((portSegsW segs q).zip hs) l
  rw [e3] at this
  exact this

include hmate in
/-- The genuine dual of the segments of a port has the inverse permutation. -/
theorem wordPerm_segsLetters_dual (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) :
    wordPerm T.σ (segsLetters lo P (portSegsW segs (q.1, !q.2))) =
      (wordPerm T.σ (segsLetters lo P (portSegsW segs q)))⁻¹ := by
  have h := wordPerm_segsLetters_flip T lo P hmate (((portSegsW segs q).map fun s => (s, (1 : H))))
  have e1 : (flipSegs ((portSegsW segs q).map fun s => (s, (1 : H)))).map Prod.fst = portSegsW segs (q.1, !q.2) := by
    rw [portSegsW_dual]
    simp [flipSegs, flipSeg, List.map_reverse, List.map_map, Function.comp_def]
  have e2 : ((portSegsW segs q).map fun s => (s, (1 : H))).map Prod.fst = portSegsW segs q := by
    simp [List.map_map, Function.comp_def]
  rw [e1, e2] at h
  exact h

end Segs

/-! ## The shapes of the moves -/

section Shapes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- An identity row has no occurrence lifts. -/
theorem occLifts_idRow (outP : CExpr R₀.signature → H) :
    ∀ (row : List (ℕ × Bool)) (ρ : H), CExpr.occLifts outP ρ (idRow (S := R₀.signature) e0 addr row) = []
  | [], _ => rfl
  | _ :: row, ρ => by simp [idRow, CExpr.occLifts, occLifts_idRow outP row]

/-- **A rotation reads the occurrences of the inner state at the left lift of the word of the rotated port.** -/
theorem occLifts_rotNode (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    CExpr.occLifts (outPC T X ws) ρ (rotNode e0 addr p row c) =
      CExpr.occLifts (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) c := by
  simp [rotNode, rotateExpr, CExpr.occLifts, occLifts_idRow, outPC_identity, leftLift]

/-- A cap reads the occurrences of the inner state at the right lift. -/
theorem occLifts_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    CExpr.occLifts (outPC T X ws) ρ (capNode e0 addr p' row c) = CExpr.occLifts (outPC T X ws) ρ c := by
  simp [capNode, CExpr.occLifts, occLifts_idRow]

/-- **The letters and the lifts of the variables of an expression** read at the right lift `ρ` Lemma 13.25: every
variable with its letter (none at an occurrence) and the lift at which its typed letter is read. -/
def varLifts (c : CExpr R₀.signature) (ρ : H) : List (Option (Fin R₀.letters) × H) :=
  (CExpr.liftOffsets T X ws c).map fun x => (x.1, x.2 * ρ)

/-- An identity row has no lift offsets. -/
theorem liftOffsets_idRow : ∀ row : List (ℕ × Bool),
    CExpr.liftOffsets T X ws (idRow (S := R₀.signature) e0 addr row) = []
  | [] => rfl
  | _ :: row => by simp [idRow, CExpr.liftOffsets, liftOffsets_idRow row]

/-- **A rotation reads the variables of the inner state at the left lift of the word of the rotated port.** -/
theorem varLifts_rotNode (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    varLifts T X ws (rotNode e0 addr p row c) ρ =
      varLifts T X ws c (leftLift T.σ (portWordLetters X ws addr p) ρ) := by
  simp [varLifts, rotNode, rotateExpr, CExpr.liftOffsets, liftOffsets_idRow, outLettersC, leftLift, mul_assoc,
    portWordLetters, Function.comp_def]

/-- A cap reads the variables of the inner state at the right lift. -/
theorem varLifts_capNode (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) :
    varLifts T X ws (capNode e0 addr p' row c) ρ = varLifts T X ws c ρ := by
  simp [varLifts, capNode, CExpr.liftOffsets, liftOffsets_idRow]

/-- **The variables of a tensor product** are those of the first factor at the left lift of the output of the second,
then those of the second. -/
theorem varLifts_tensor (f g : CExpr R₀.signature) (ρ : H) :
    varLifts T X ws (.tensor f g) ρ =
      varLifts T X ws f (leftLift T.σ (outLettersC X ws g) ρ) ++ varLifts T X ws g ρ := by
  simp [varLifts, CExpr.liftOffsets, leftLift, mul_assoc, Function.comp_def]

/-- The variables of a composite are those of its two arms at the right lift. -/
theorem varLifts_comp (f g : CExpr R₀.signature) (ρ : H) :
    varLifts T X ws (.comp f g) ρ = varLifts T X ws f ρ ++ varLifts T X ws g ρ := by
  simp [varLifts, CExpr.liftOffsets]

/-- There is one variable lift per lifted variable kind. -/
theorem length_varLifts (c : CExpr R₀.signature) (ρ : H) :
    (varLifts T X ws c ρ).length = (CExpr.liftVarKinds T X ws c ρ).length := by
  simp [varLifts, liftVarKinds_eq_offsets]

omit [Group H] in
/-- The letters of a concatenated row word are the concatenated letters. -/
theorem rowWordLetters_append (r r' : List (ℕ × Bool)) :
    rowWordLetters X ws addr (r ++ r') = rowWordLetters X ws addr r ++ rowWordLetters X ws addr r' := by
  simp [rowWordLetters]

omit [Group H] in
/-- The letters of a row headed by a port start with the letters of the port. -/
theorem rowWordLetters_cons (p : ℕ × Bool) (r : List (ℕ × Bool)) :
    rowWordLetters X ws addr (p :: r) = portWordLetters X ws addr p ++ rowWordLetters X ws addr r := by
  simp [rowWordLetters, portWordLetters]

end Shapes

/-! ## Typed states -/

section State

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **The left lift of the port `k` of a row** read at the right lift `ρ`: the left lift of the rest of the row. -/
def rowPortLift (row : List (ℕ × Bool)) (ρ : H) (k : ℕ) : H := leftLift T.σ (rowWordLetters X ws addr (row.drop k)) ρ

/-- **The run `i` of the port `k` of a state read at `ρ` is typed**, its member read at the twists `leaf` of the
variables and the values `fr` of the frames. -/
def StRun (row : List (ℕ × Bool)) (x : NodeW R₀) (ρ : H) (leaf fr : ℕ → H) (k i : ℕ) : Prop :=
  SegTyped T X.letterOf st tw P (portSegsW segs (row.getD k (0, false))) (rowPortLift T X ws addr row ρ k) i
    (((x.2.1.getD k []).getD i .one).eval leaf fr)

/-- The run `i` of the port `k` of a state exists. -/
def RunIdx (row : List (ℕ × Bool)) (x : NodeW R₀) (k i : ℕ) : Prop := k < row.length ∧ i < (x.2.1.getD k []).length

/-- The run `i` of the port `k` enters its node. -/
def RunEnt (row : List (ℕ × Bool)) (k i : ℕ) : Prop := (ent (row.getD k (0, false))).getD i false = true

/-- The member of the run `i` of the port `k` ends in a frame. -/
def RunFrame (x : NodeW R₀) (k i : ℕ) : Prop := (frameOf ((x.2.1.getD k []).getD i .one)).isSome = true

/-- The rank of the run `i` of the port `k`. -/
def runRank (row : List (ℕ × Bool)) (k i : ℕ) : ℕ := rr (row.getD k (0, false)) i

/-- **The leaves are read at the twists of their occurrences** at the right lift `ρ` Lemma 13.25. -/
def LeafAt (c : CExpr R₀.signature) (ρ : H) (leaf : ℕ → H) : Prop :=
  ∀ j < (CExpr.varKinds c).length, leaf j = varTwist T ((CExpr.occLifts (outPC T X ws) ρ c).getD j none)

/-- **The readers of the strand starts are the start readers of their labels** at the right lift `ρ` (Lemma 14.37):
every start variable of the marks, reading the letter `a` at the lift `l`, is the start reader `(l, a)` of its label. -/
def ReadsAt (mk : StartMarks) (c : CExpr R₀.signature) (ρ : H) : Prop :=
  ∀ m ∈ mk.1, ∀ (a : Fin R₀.letters) (l : H), (varLifts T X ws c ρ)[m.2]? = some (some a, l) → st m.1 = (l, a)

/-- **A typed state of the elimination** Lemma 14.37: at every right lift, every reading of the leaves at
the twists of their occurrences and every value of the frames at which the start variables are the start readers of
their labels, the read runs are typed, the leaving runs of rank at most `r` are typed when the entering runs with a
frame of rank below `r` are, and the oracle values are typed at the lifts of the turn coordinates of their word nodes
when the entering runs with a frame are. -/
def TypedSt (row : List (ℕ × Bool)) (x : NodeW R₀) (mk : StartMarks) : Prop :=
  ∀ (ρ : H) (leaf fr : ℕ → H), LeafAt T X ws x.1 ρ leaf → ReadsAt T X ws st mk x.1 ρ →
    (∀ k i, RunIdx row x k i → RunEnt ent row k i → ¬ RunFrame x k i →
      StRun T X ws st tw P segs addr row x ρ leaf fr k i) ∧
    (∀ r, (∀ k i, RunIdx row x k i → RunEnt ent row k i → RunFrame x k i → runRank rr row k i < r →
        StRun T X ws st tw P segs addr row x ρ leaf fr k i) →
      ∀ k i, RunIdx row x k i → ¬ RunEnt ent row k i → runRank rr row k i ≤ r →
        StRun T X ws st tw P segs addr row x ρ leaf fr k i) ∧
    ((∀ k i, RunIdx row x k i → RunEnt ent row k i → RunFrame x k i →
        StRun T X ws st tw P segs addr row x ρ leaf fr k i) →
      ∀ t ∈ x.2.2.1,
        TypedSelLH T X.letterOf st tw P (t.2.map fun a => a.eval leaf fr) (slotLift T X ws wp x ρ t.1))

/-- **The top label of a state is its twist** (Lemma 13.25 with an empty input): at every right lift `ρ` and every
reading of the leaves at the twists of their occurrences, the top label is `(σ(V)⁻¹ ρ)⁻¹ ρ`, `V` the word of the row. -/
def TwistOK (row : List (ℕ × Bool)) (x : NodeW R₀) : Prop :=
  ∀ (ρ : H) (leaf fr : ℕ → H), LeafAt T X ws x.1 ρ leaf →
    (rootTerm x.1 0).eval leaf fr = (leftLift T.σ (rowWordLetters X ws addr row) ρ)⁻¹ * ρ

/-- **A state with untwisted leaves and composing letters is its twist** (`eval_rootTerm_state`). -/
theorem twistOK_of_letters {row : List (ℕ × Bool)} {x : NodeW R₀}
    (hout : outLettersC X ws x.1 = rowWordLetters X ws addr row) (hin : inLettersC X ws x.1 = [])
    (hlet : LetTyped X ws x.1) (hu : LeavesUntwisted T X ws x.1) : TwistOK T X ws addr row x := by
  intro ρ leaf fr hleaf
  rw [← hout]
  exact eval_rootTerm_state T X ws x.1 ρ 0 leaf fr (fun j hj => by rw [Nat.zero_add]; exact hleaf j hj) hlet hu hin

/-- Typing of segments is invariant under changing the lift and the base together. -/
theorem segTyped_lift (ss : List (ℕ × Bool)) (l l' : H) (i : ℕ) (h : H) :
    SegTyped T X.letterOf st tw P ss l i (l⁻¹ * l' * h) ↔ SegTyped T X.letterOf st tw P ss l' i h := by
  unfold SegTyped
  rw [show wordPerm T.σ (segsLetters X.letterOf P (ss.take i)) * l * (l⁻¹ * l' * h) =
    wordPerm T.σ (segsLetters X.letterOf P (ss.take i)) * l' * h by group]

end State

end SymPlGH.Record.Direct
