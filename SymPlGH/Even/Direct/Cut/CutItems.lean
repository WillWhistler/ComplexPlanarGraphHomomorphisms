module

public import SymPlGH.Even.Direct.Cut.CutShared
public import SymPlGH.Even.Direct.Cut.CutRealize

/-!
# The letters read at a word of an owner as one run of the values

See Section 14. Prefix counts and selection by retained index descend one path, and the same operations
read the values on a whole ribbon or interval. The letters of one word of an owner recipe off the rails have consecutive
coordinates (`Expr.retBefore`), so the letters of the word read at their ends `b`, dualized when flagged, are one run of
the values off the rails, slot by slot in any group (`filter_wordSlots`), and so once the summed letters are erased: the
rails are summed letters (`eraseSummed_of_slotsOff`). A run splits at any length (`segLetters_run_append`), is read
reversed as its reverse (`segLetters_run_rev`), and a run of one value reads that value (`segLetters_run_one`), as a
read item at an end with that value does (`readItem_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A run splits at any length.** -/
theorem segLetters_run_append (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R)) (st a b : ℕ)
    (d : Bool) (g : AccTerm) :
    segLetters D leaf vals (.run st (a + b) false d g) =
      segLetters D leaf vals (.run st a false d g) ++ segLetters D leaf vals (.run (st + a) b false d g) := by
  simp only [segLetters, Bool.false_eq_true, ↓reduceIte]
  rw [List.take_add, List.map_append, List.drop_drop]

/-- **A run read reversed is the reverse of the run.** -/
theorem segLetters_run_rev (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R)) (st n : ℕ) (d : Bool)
    (g : AccTerm) :
    segLetters D leaf vals (.run st n true d g) = (segLetters D leaf vals (.run st n false d g)).reverse := by
  simp only [segLetters, Bool.false_eq_true, ↓reduceIte]

/-- **A run of one value reads that value.** -/
theorem segLetters_run_one (D : DecoReading R) (leaf : ℕ → R.Perms) {vals : List (CutVal R)} {x : ℕ}
    {w : CutVal R} (h : vals[x]? = some w) (d : Bool) (g : AccTerm) :
    segLetters D leaf vals (.run x 1 false d g) =
      [valSel D (g.eval leaf (fun _ => 1)) (if d then dualV w else w)] := by
  have hx : x < vals.length := (List.getElem?_eq_some_iff.mp h).1
  have hw : vals[x] = w := (List.getElem?_eq_some_iff.mp h).2
  simp only [segLetters, Bool.false_eq_true, ↓reduceIte]
  rw [List.drop_eq_getElem_cons hx, List.take_succ_cons, List.take_zero, hw]
  rfl

/-- The letter of the selected letter of a value is the letter of the value. -/
theorem valSel_fst (D : DecoReading R) (g : R.Perms) (w : CutVal R) : (valSel D g w).1 = D.lo w.1 := rfl

section RunSlots

variable {G : Type} [Group G]

/-- **The slots of a run split at any length.** -/
theorem segSlots_run_append (leaf : ℕ → G) (vals : List (CutValG G)) (st a b : ℕ) (d : Bool) (g : AccTerm) :
    segSlots (R := R) leaf vals (.run st (a + b) false d g) =
      segSlots leaf vals (.run st a false d g) ++ segSlots leaf vals (.run (st + a) b false d g) := by
  simp only [segSlots, Bool.false_eq_true, ↓reduceIte]
  rw [List.take_add, List.map_append, List.drop_drop]

/-- **The slots of a run read reversed are the reverse of its slots.** -/
theorem segSlots_run_rev (leaf : ℕ → G) (vals : List (CutValG G)) (st n : ℕ) (d : Bool) (g : AccTerm) :
    segSlots (R := R) leaf vals (.run st n true d g) = (segSlots leaf vals (.run st n false d g)).reverse := by
  simp only [segSlots, Bool.false_eq_true, ↓reduceIte]

/-- **A run of one value has the slot of that value.** -/
theorem segSlots_run_one (leaf : ℕ → G) {vals : List (CutValG G)} {x : ℕ} {w : CutValG G} (h : vals[x]? = some w)
    (d : Bool) (g : AccTerm) :
    segSlots (R := R) leaf vals (.run x 1 false d g) =
      [valSlot (g.eval leaf (fun _ => 1)) (if d then dualV w else w)] := by
  have hx : x < vals.length := (List.getElem?_eq_some_iff.mp h).1
  have hw : vals[x] = w := (List.getElem?_eq_some_iff.mp h).2
  simp only [segSlots, Bool.false_eq_true, ↓reduceIte]
  rw [List.drop_eq_getElem_cons hx, List.take_succ_cons, List.take_zero, hw]
  rfl

/-- **A read item at an end has the slot of the value at the end.** -/
theorem readSlot_letter (leaf : ℕ → G) (v : CEnd → CutValG G) (e : CEnd) (d : Bool) (g : AccTerm) :
    readSlot (R := R) leaf v (.letter e d g) =
      [valSlot (g.eval leaf (fun _ => 1)) (if d then dualV (v e) else v e)] := by
  cases d <;> rfl

/-- A read item has one slot. -/
theorem readSlot_reverse (leaf : ℕ → G) (v : CEnd → CutValG G) (it : ReadItem R) :
    (readSlot leaf v it).reverse = readSlot leaf v it := by
  cases it <;> rfl

/-- Reading the slots of a reversed list reverses the result. -/
theorem flatMap_reverse_readSlot (leaf : ℕ → G) (v : CEnd → CutValG G) :
    ∀ l : List (ReadItem R), l.reverse.flatMap (readSlot leaf v) = (l.flatMap (readSlot leaf v)).reverse
  | [] => rfl
  | it :: l => by
      simp only [List.reverse_cons, List.flatMap_append, flatMap_reverse_readSlot leaf v l, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.reverse_append, readSlot_reverse]

end RunSlots

end Runs

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)

/-- **The first coordinate of the values at the letters off the rails of a word** of an owner, at their ends `b`. -/
def wordStart (vi : ℕ) (r : SymPlGH.Record.Direct.Expr) (w : ℕ) (b : Bool) : ℕ :=
  endTotal rail p + vertexOff rail p vi + (if b then (Expr.retained p.1.1 rail r).length else 0) +
    Expr.retBefore p.1.1 rail r w 0

/-- **A letter of a word of an owner read as a run of one value**, or nothing on the rails. -/
def letterSegs (x : ℕ × ℕ) (b d : Bool) : List (ReadSeg R) :=
  if rail (Expr.letterOf p.1.1 x) then [] else [.run (cutCoord rail p (.own x b) false) 1 false d .one]

/-- **The run of the first `n` letters of a word of an owner** at their ends `b`, read reversed and dualized when
flagged. -/
def wordRun (vi : ℕ) (r : SymPlGH.Record.Direct.Expr) (w n : ℕ) (b rev d : Bool) : ReadSeg R :=
  .run (wordStart rail p vi r w b) (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) rev d .one

/-- **A slot off the rails**: a literal selected letter, or a letter not on the rails. -/
def offRail {G : Type} : SlotItem R G → Bool
  | .inl _ => true
  | .inr x => !rail x.1

variable {rail p}

/-- **The coordinate of the value at a letter off the rails of a word** of an owner. -/
theorem cutCoord_own_word (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length)
    {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) {j : ℕ}
    (hj : j < (p.1.1.word w).length) (hrl : rail (Expr.letterOf p.1.1 (w, j)) = false) (b : Bool) :
    cutCoord rail p (.own (w, j) b) false =
      wordStart rail p vi r w b + (Expr.retBefore p.1.1 rail r w j - Expr.retBefore p.1.1 rail r w 0) := by
  have hown := ownerOf_vertex hnd hvi hr hw
  have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le j)
  have h1 : cutCoord rail p (.own (w, j) b) false = endTotal rail p + endPos rail p (.own (w, j) b) := by
    simp only [cutCoord, Bool.false_eq_true, ↓reduceIte]
  have h2 : Expr.endCoord p.1.1 rail r ((w, j), b) =
      (if b then (Expr.retained p.1.1 rail r).length else 0) + Expr.retBefore p.1.1 rail r w j := by
    unfold Expr.endCoord
    rw [Expr.idxOf_retained hw hj hrl]
  rw [h1, endPos_own hown, h2]
  unfold wordStart
  omega

/-- Every letter of a word of a recipe vertex gives an owned end of the state. -/
theorem own_mem_endsOf_all {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) {j : ℕ} (hj : j < (p.1.1.word w).length)
    (b : Bool) : CEnd.own (w, j) b ∈ endsOf (fun _ => false) p := by
  refine (mem_endsOf (rail := fun _ => false)).mpr ⟨vi, hvi, Or.inl ⟨r, hr, (w, j), b, rfl, ?_⟩⟩
  refine Expr.mem_retained.mpr ⟨?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨w, hw, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hj⟩⟩

/-- An owned end of a word of a recipe vertex is an end of the state exactly when its letter is off
the rails. -/
theorem own_mem_endsOf_iff {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) {j : ℕ}
    (hj : j < (p.1.1.word w).length) (b : Bool) :
    CEnd.own (w, j) b ∈ endsOf rail p ↔ rail (Expr.letterOf p.1.1 (w, j)) = false := by
  constructor
  · intro h
    obtain ⟨v', -, h'⟩ := mem_endsOf.mp h
    rcases h' with ⟨r', -, x, b', he, hx⟩ | ⟨c, -, k, -, i, -, he⟩
    · cases he
      exact (Expr.mem_retained.mp hx).2
    · cases he
  · intro hrl
    refine mem_endsOf.mpr ⟨vi, hvi, Or.inl ⟨r, hr, (w, j), b, rfl, Expr.mem_retained.mpr ⟨?_, hrl⟩⟩⟩
    exact List.mem_flatMap.mpr ⟨w, hw, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hj⟩⟩

/-! ### The slots of the words of an owner, off the rails -/

/-- A slot read through a dual keeps its place on or off the rails. -/
theorem offRail_valSlot (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] (g : G) (w : CutValG G)
    (d : Bool) : offRail rail (valSlot (R := R) g (if d then dualV w else w)) = !rail w.1 := by
  cases d
  · rfl
  · show (!rail (dualLetter w.1)) = !rail w.1
    rw [hdual]

/-- **A read item at an end on the rails has no slot off the rails**: every solution of the cut graph carries a rail
letter there. -/
theorem filter_readSlot_rail (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    {e : CEnd} (he : e ∈ endsOf (fun _ => false) p) (hne : e ∉ endsOf rail p) (d : Bool) (g : AccTerm) :
    (readSlot (R := R) leaf v (.letter e d g)).filter (offRail rail) = [] := by
  have hoff : offRail rail (valSlot (R := R) (g.eval leaf (fun _ => 1)) (if d then dualV (v e) else v e)) =
      false := by
    rw [offRail_valSlot hdual, hrailv e he hne]
    rfl
  rw [readSlot_letter]
  simp [hoff]

/-- **The letters of a word of an owner read as one run of the values**, off the rails, in any group: the slots of
the letters of the word at their ends `b`, dualized when flagged, are those of the run of the values from the first
coordinate of the word. -/
theorem filter_wordSlots (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) (b d : Bool) :
    ∀ n ≤ (p.1.1.word w).length,
      ((wordItems w n b d).flatMap (readSlot (R := R) leaf v)).filter (offRail rail) =
        (segSlots leaf vals (.run (wordStart rail p vi r w b)
          (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) false d .one)).filter (offRail rail) := by
  intro n
  induction n with
  | zero => intro _; simp [wordItems, segSlots]
  | succ n ih =>
      intro hn
      have hj : n < (p.1.1.word w).length := by omega
      have hsplit : wordItems (R := R) w (n + 1) b d = wordItems w n b d ++ [.letter (.own (w, n) b) d .one] := by
        simp [wordItems, List.range_succ]
      rw [hsplit, List.flatMap_append, List.filter_append, ih (by omega), List.flatMap_singleton]
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le n)
      cases hrl : rail (Expr.letterOf p.1.1 (w, n)) with
      | false =>
          have hsucc := Expr.retBefore_succ (ws := p.1.1) (rail := rail) r hj hrl
          rw [hsucc, show Expr.retBefore p.1.1 rail r w n + 1 - Expr.retBefore p.1.1 rail r w 0 =
            (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) + 1 by omega,
            segSlots_run_append, List.filter_append, ← cutCoord_own_word hnd hvi hr hw hj hrl b]
          have he : CEnd.own (w, n) b ∈ endsOf rail p := (own_mem_endsOf_iff hvi hr hw hj b).mpr hrl
          rw [segSlots_run_one leaf (hvals _ he), readSlot_letter]
      | true =>
          have hsame : Expr.retBefore p.1.1 rail r w (n + 1) = Expr.retBefore p.1.1 rail r w n := by
            unfold Expr.retBefore
            rw [countProgram_take_succ_of_lt _ _ hj, ← Expr.letterOf_eq hj, hrl]
            simp
          have hnot : CEnd.own (w, n) b ∉ endsOf rail p := fun h => by
            have h' := (own_mem_endsOf_iff hvi hr hw hj b).mp h
            rw [hrl] at h'
            cases h'
          rw [hsame, filter_readSlot_rail hdual hrailv (own_mem_endsOf_all hvi hr hw hj b) hnot, List.append_nil]

/-- **A letter of a word of an owner has the slot of its run**, off the rails, in any group. -/
theorem filter_letterSegs (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) {vi : ℕ}
    (hvi : vi < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p vi).1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {j : ℕ} (hj : j < (p.1.1.word w).length) (b d : Bool) :
    (readSlot (R := R) leaf v (.letter (.own (w, j) b) d .one)).filter (offRail rail) =
      ((letterSegs rail p (w, j) b d).flatMap (segSlots leaf vals)).filter (offRail rail) := by
  unfold letterSegs
  cases hrl : rail (Expr.letterOf p.1.1 (w, j)) with
  | false =>
      have he : CEnd.own (w, j) b ∈ endsOf rail p := (own_mem_endsOf_iff hvi hr hw hj b).mpr hrl
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton]
      rw [segSlots_run_one leaf (hvals _ he), readSlot_letter]
  | true =>
      have hnot : CEnd.own (w, j) b ∉ endsOf rail p := fun h => by
        have h' := (own_mem_endsOf_iff hvi hr hw hj b).mp h
        rw [hrl] at h'
        cases h'
      simp only [↓reduceIte, List.flatMap_nil, List.filter_nil]
      exact filter_readSlot_rail hdual hrailv (own_mem_endsOf_all hvi hr hw hj b) hnot d .one

/-- **The letters of a word of an owner read backwards as one run of the values**, off the rails, in any group. -/
theorem filter_wordSlots_rev (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) (b d : Bool) {n : ℕ}
    (hn : n ≤ (p.1.1.word w).length) :
    ((wordItems w n b d).reverse.flatMap (readSlot (R := R) leaf v)).filter (offRail rail) =
      (segSlots leaf vals (wordRun rail p vi r w n b true d)).filter (offRail rail) := by
  rw [flatMap_reverse_readSlot, List.filter_reverse,
    filter_wordSlots hdual hrailv hvals hnd hvi hr hw b d n hn, wordRun, segSlots_run_rev, List.filter_reverse]

/-- **Off the summed letters the rails play no part**: at a reading that sends the rails to summed letters, the
selected letters of the slots off the rails, the summed letters erased, are those of all the slots. -/
theorem eraseSummed_map_sel_offRail {sm : Fin R.letters → Bool} {D : DecoReading R}
    (hR : ∀ a, rail a = true → sm (D.lo a) = true) (xs : List (SlotItem R R.Perms)) :
    eraseSummed sm ((xs.filter (offRail rail)).map (SlotItem.sel D)) = eraseSummed sm (xs.map (SlotItem.sel D)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | inl s =>
          rw [List.filter_cons_of_pos (show offRail rail (Sum.inl s : SlotItem R R.Perms) = true from rfl),
            List.map_cons, List.map_cons]
          simp only [eraseSummed, List.filter_cons] at ih ⊢
          rw [ih]
      | inr y =>
          cases hy : rail y.1 with
          | false =>
              have hk : offRail rail (Sum.inr y : SlotItem R R.Perms) = true := by
                show (!rail y.1) = true
                rw [hy]; rfl
              rw [List.filter_cons_of_pos hk, List.map_cons, List.map_cons]
              simp only [eraseSummed, List.filter_cons] at ih ⊢
              rw [ih]
          | true =>
              have hk : ¬ offRail rail (Sum.inr y : SlotItem R R.Perms) = true := by
                show ¬ (!rail y.1) = true
                rw [hy]; decide
              have hs : sm (SlotItem.sel D (Sum.inr y)).1 = true := by
                rw [SlotItem.sel_fst]
                exact hR y.1 hy
              rw [List.filter_cons_of_neg hk, ih, List.map_cons]
              simp only [eraseSummed, List.filter_cons, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **Read items and segments with the same slots off the rails read the same letters off the summed letters**, at a
reading sending the rails to summed letters. -/
theorem eraseSummed_of_slotsOff {sm : Fin R.letters → Bool} {D : DecoReading R}
    (hR : ∀ a, rail a = true → sm (D.lo a) = true) {leaf : ℕ → R.Perms} {v : CEnd → CutVal R}
    {vals : List (CutVal R)} {items : List (ReadItem R)} {segs : List (ReadSeg R)}
    (h : (items.flatMap (readSlot leaf v)).filter (offRail rail) =
      (segs.flatMap (segSlots leaf vals)).filter (offRail rail)) :
    eraseSummed sm (items.flatMap (readItem D leaf v)) = eraseSummed sm (segs.flatMap (segLetters D leaf vals)) := by
  have e : segs.flatMap (segLetters D leaf vals) = (segs.flatMap (segSlots leaf vals)).map (SlotItem.sel D) := by
    rw [List.map_flatMap]
    congr 1
    funext s
    exact segLetters_eq_map_segSlots D leaf vals s
  rw [flatMap_readItem_eq_map, e, ← eraseSummed_map_sel_offRail hR, h, eraseSummed_map_sel_offRail hR]

end Words

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState) (vi : ℕ) (r : SymPlGH.Record.Direct.Expr)

/-- **The segments read at the word nodes of an owner recipe** (as `passReads`, key by key), the summed letters
erased: a transport its first target letter; a strip the run of its far word, then the same run reversed and
dualized; a leaf every target letter at its four slots; another table of list `1` its literal letters; a read cup the
run of its word, then the run at the other ends reversed and dualized; a read cap off the rails the run reversed and
dualized, then the run at the other ends. -/
def passReadSegs : SymPlGH.Record.Direct.Expr → ℕ → List (ℕ × List (ReadSeg R))
  | .coupon l s t, offW =>
      if NT.listOne l then
        if l = transportLabel then
          [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t), letterSegs rail p (t, 0) true false)]
        else match coreOf l with
          | some (.sl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t), [wordRun rail p vi r t
                  (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) true false false,
                wordRun rail p vi r t
                  (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2) true true true])]
          | some (.dl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                (List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap fun j =>
                letterSegs rail p (t, j) true false ++ letterSegs rail p (t, j) true true ++
                  letterSegs rail p (t, j) true true ++ letterSegs rail p (t, j) true false)]
          | _ => ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)).toList
      else []
  | .identity _, _ => []
  | .cup w, offW => [(offW, [wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true false false,
      wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false true true])]
  | .cap w, offW => if railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) then [] else
      [(offW + 4 * (Dd.cutsAt p w).length, [wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true true true,
        wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false false false])]
  | .comp f g, offW => passReadSegs f offW ++
      passReadSegs g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passReadSegs f offW ++
      passReadSegs g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

variable {X NT Dd hpos transportLabel coreOf rail p vi r}

/-- An owned end of the state has its index below the length of its word. -/
theorem lt_length_of_own_mem {w j : ℕ} {b : Bool} (h : CEnd.own (w, j) b ∈ endsOf (fun _ => false) p) :
    j < (p.1.1.word w).length := by
  obtain ⟨v', -, h'⟩ := mem_endsOf.mp h
  rcases h' with ⟨r', -, x, b', he, hx⟩ | ⟨c, -, k, -, i, -, he⟩
  · cases he
    obtain ⟨hpos', -⟩ := Expr.mem_retained.mp hx
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hpos'
    obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp ha
    simp only at h1
    subst h1
    exact h2
  · cases he

variable (rail p) in
/-- **A key of the reads and a key of the segments have the same slots off the rails** in any group: one key, and
the slots of the read items off the rails are those of the segments whenever the items name ends of the state. -/
def SlotsAgree {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) (vals : List (CutValG G))
    (a : ℕ × List (ReadItem R)) (b : ℕ × List (ReadSeg R)) : Prop :=
  a.1 = b.1 ∧ ((∀ e d g, ReadItem.letter e d g ∈ a.2 → e ∈ endsOf (fun _ => false) p) →
    (a.2.flatMap (readSlot leaf v)).filter (offRail rail) = (b.2.flatMap (segSlots leaf vals)).filter (offRail rail))

/-- **The segments read at the word nodes of an owner recipe have the slots of its letters** off the rails, in any
group, key by key. -/
theorem passReadSegs_slots (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) :
    ∀ (r' : SymPlGH.Record.Direct.Expr) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) →
      List.Forall₂ (SlotsAgree rail p leaf v vals)
        (passReads X NT Dd hpos transportLabel coreOf rail p r' offW)
        (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW) := by
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW hsub
      have ht : t ∈ r.addresses := hsub t (by simp [Expr.addresses])
      by_cases h1 : NT.listOne l = true
      · by_cases h2 : l = transportLabel
        · simp only [passReads, passReadSegs, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          refine List.Forall₂.cons ⟨rfl, fun hit => ?_⟩ List.Forall₂.nil
          have he := hit _ _ _ List.mem_cons_self
          rw [List.flatMap_singleton]
          exact filter_letterSegs hdual hrailv hvals hvi hr ht (lt_length_of_own_mem he) true false
        · have htable : List.Forall₂ (SlotsAgree rail p leaf v vals)
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadItem.lit)).toList
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)).toList :=
              by
            cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
            | none => exact List.Forall₂.nil
            | some e =>
                refine List.Forall₂.cons ⟨rfl, fun _ => ?_⟩ List.Forall₂.nil
                simp only [List.flatMap_map]
                rfl
          rcases hc : coreOf l with _ | k
          · simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
            exact htable
          · cases k with
            | sl s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                refine List.Forall₂.cons ⟨rfl, fun _ => ?_⟩ List.Forall₂.nil
                have hm : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                    (p.1.1.word t).length := by rw [← hlen t ht]; omega
                rw [List.flatMap_append, List.filter_append,
                  filter_wordSlots hdual hrailv hvals hnd hvi hr ht true false _ hm,
                  filter_wordSlots_rev hdual hrailv hvals hnd hvi hr ht true true hm]
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
                rfl
            | dl s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                refine List.Forall₂.cons ⟨rfl, fun _ => ?_⟩ List.Forall₂.nil
                rw [List.flatMap_assoc, List.flatMap_assoc, List.filter_flatMap, List.filter_flatMap]
                refine List.flatMap_congr fun j hj => ?_
                have hjl : j < (p.1.1.word t).length := by
                  rw [← hlen t ht]; exact List.mem_range.mp hj
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
                  List.filter_append]
                rw [← filter_letterSegs hdual hrailv hvals hvi hr ht hjl true false,
                  ← filter_letterSegs hdual hrailv hvals hvi hr ht hjl true true]
                simp only [List.append_assoc]
            | cl s' ch =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | cu s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | dp s' =>
                simp only [passReads, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
      · simp only [passReads, passReadSegs, h1, Bool.false_eq_true, ↓reduceIte]
        exact List.Forall₂.nil
  | identity _ => intro _ _; exact List.Forall₂.nil
  | cup w =>
      intro offW hsub
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      refine List.Forall₂.cons ⟨rfl, fun _ => ?_⟩ List.Forall₂.nil
      have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
      rw [List.flatMap_append, List.filter_append,
        filter_wordSlots hdual hrailv hvals hnd hvi hr hw true false _ hm,
        filter_wordSlots_rev hdual hrailv hvals hnd hvi hr hw false true hm]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rfl
  | cap w =>
      intro offW hsub
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      simp only [passReads, passReadSegs]
      split_ifs
      · exact List.Forall₂.nil
      · refine List.Forall₂.cons ⟨rfl, fun _ => ?_⟩ List.Forall₂.nil
        have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
        rw [List.flatMap_append, List.filter_append,
          filter_wordSlots_rev hdual hrailv hvals hnd hvi hr hw true true hm,
          filter_wordSlots hdual hrailv hvals hnd hvi hr hw false false _ hm]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
        rfl
  | comp f g ihf ihg =>
      intro offW hsub
      simp only [passReads, passReadSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))
  | tensor f g ihf ihg =>
      intro offW hsub
      simp only [passReads, passReadSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))

variable (NT Dd transportLabel rail p vi r) in
/-- **The segments read at the inputs of the transports of an owner recipe** (as `passInputReads`): the run of the
source letters of a transport at their first ends, at the word node of its table. -/
def passInputSegs : SymPlGH.Record.Direct.Expr → ℕ → List (ℕ × ReadSeg R)
  | .coupon l s t, offW =>
      if NT.listOne l = true ∧ l = transportLabel then
        [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
          wordRun rail p vi r s (Dd.segsAt p (Dd.raOf p s)).length false false false)]
      else []
  | .identity _, _ => []
  | .cup _, _ => []
  | .cap _, _ => []
  | .comp f g, offW => passInputSegs f offW ++
      passInputSegs g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passInputSegs f offW ++
      passInputSegs g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

/-- **The segment read at the input of a transport has the slots of its source letters**, off the rails, in any
group. -/
theorem passInputSegs_slots (hdual : ∀ a, rail (dualLetter a) = rail a) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G} {vals : List (CutValG G)}
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) :
    ∀ (r' : SymPlGH.Record.Direct.Expr) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) →
      List.Forall₂ (fun (a : ℕ × List (ReadItem R)) (b : ℕ × ReadSeg R) => a.1 = b.1 ∧
          (a.2.flatMap (readSlot leaf v)).filter (offRail rail) = (segSlots leaf vals b.2).filter (offRail rail))
        (passInputReads NT Dd transportLabel p r' offW)
        (passInputSegs NT Dd transportLabel rail p vi r r' offW) := by
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW hsub
      have hs : s ∈ r.addresses := hsub s (by simp [Expr.addresses])
      simp only [passInputReads, passInputSegs]
      split_ifs
      · refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
        exact filter_wordSlots hdual hrailv hvals hnd hvi hr hs false false _ (hlen s hs).le
      · exact List.Forall₂.nil
  | identity _ => intro _ _; exact List.Forall₂.nil
  | cup _ => intro _ _; exact List.Forall₂.nil
  | cap _ => intro _ _; exact List.Forall₂.nil
  | comp f g ihf ihg =>
      intro offW hsub
      simp only [passInputReads, passInputSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))
  | tensor f g ihf ihg =>
      intro offW hsub
      simp only [passInputReads, passInputSegs]
      exact List.rel_append (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))

end Owner

section Members

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)

/-- **A member read off the values at coordinates**: each end at the coordinate of its value. -/
def memberAtOf : MemberRead → MemberAt
  | .at e g => .coord (cutCoord rail p e false) g
  | .ratio t a b => .ratio (memberAtOf t) (memberAtOf a) (memberAtOf b)

variable {rail p}

/-- **The member read at coordinates is the member read off the values** when its ends are off the rails. -/
theorem eval_memberAtOf {leaf : ℕ → R.Perms} {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e)) :
    ∀ m : MemberRead, (∀ e ∈ m.ends, e ∈ endsOf rail p) → (memberAtOf rail p m).eval vals leaf = memberEval leaf v m
  | .at e g, h => by
      simp only [memberAtOf, MemberAt.eval, memberEval, hvals e (h e (by simp [MemberRead.ends])), Option.map_some,
        Option.getD_some]
  | .ratio t a b, h => by
      simp only [memberAtOf, MemberAt.eval, memberEval]
      rw [eval_memberAtOf hvals t fun e he => h e (by simp [MemberRead.ends, he]),
        eval_memberAtOf hvals a fun e he => h e (by simp [MemberRead.ends, he]),
        eval_memberAtOf hvals b fun e he => h e (by simp [MemberRead.ends, he])]

/-- The coordinates read by a member lie below the size of the values. -/
theorem below_memberAtOf {n : ℕ} (hlt : ∀ e ∈ endsOf rail p, cutCoord rail p e false < n) :
    ∀ m : MemberRead, (∀ e ∈ m.ends, e ∈ endsOf rail p) → (memberAtOf rail p m).Below n
  | .at e _, h => hlt e (h e (by simp [MemberRead.ends]))
  | .ratio t a b, h => ⟨below_memberAtOf hlt t fun e he => h e (by simp [MemberRead.ends, he]),
      below_memberAtOf hlt a fun e he => h e (by simp [MemberRead.ends, he]),
      below_memberAtOf hlt b fun e he => h e (by simp [MemberRead.ends, he])⟩

end Members

section RailLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- **Every solution of the cut graph keeps the rails along linked ends**: across a letter the value is kept, through a
join its letter is kept or dualized. -/
theorem rail_linked (hdual : ∀ a, rail (dualLetter a) = rail a) {leaf : ℕ → R.Perms} {v : CEnd → CutVal R}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) {e s : CEnd}
    (h : Linked NT Dd rail listOne tsrc p e s) : rail (v e).1 = rail (v s).1 := by
  unfold Linked at h
  induction h with
  | rel x y hxy =>
      obtain ⟨hx, ha | hb⟩ := hxy
      · rw [hv.letter x hx y ha]
      · rw [hv.join x hx y hb]
        dsimp only
        split_ifs
        · exact (hdual _).symm
        · rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every solution of the cut graph carries rail letters at the ends on the rails**: such an end is linked to a
starting end on the rails, whose value is its letter of the program, a rail letter. -/
theorem rail_of_pathSol (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT Dd rail listOne tsrc p) (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    {leaf : ℕ → R.Perms} {v : CEnd → CutVal R}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true := by
  intro e he hne
  obtain ⟨s, hs, hst, hlink, -⟩ := hC.starts e he
  have hsne : s ∉ endsOf rail p := fun h => hne (((linked_offRail hC hE hlink).1).mpr h)
  rw [rail_linked hdual hv hlink, hv.start s hs hst]
  exact hstart s hs hsne

end RailLetters

end CutGraph

end SymPlGH.Record.Direct
