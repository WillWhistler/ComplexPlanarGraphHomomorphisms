module

public import SymPlGH.Even.Direct.Cut.CutItems
public import SymPlGH.Even.Direct.Cut.CutOriginsLetters

/-!
# The slots of the letters read at the word nodes of an owner, piece by piece

Lemmas 14.22 and 14.23.

At a key of a word node of an owner the read items, the pieces and the segments are cut alike, piece by piece
(`KeyTriples`, `passTriples`): an explicit word is read as its letters by the items and by the segments; a stretch of
the program is read by items whose slots carry the letters of the stretch (`PieceTriple`), and by one run of the values
when it carries a part, by none otherwise; a stretch with a letter off the rails carries a part; and the slots of the
items off the rails are those of its segments. The items read the letters of the program at their ends
(`wordItems_slotLetters`), so this holds at every solution whose values carry the letters of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lists related three at a time -/

section Three

/-- **Three lists related entry by entry.** -/
inductive Forall₃ {α β γ : Type} (P : α → β → γ → Prop) : List α → List β → List γ → Prop
  | nil : Forall₃ P [] [] []
  | cons {a : α} {b : β} {c : γ} {as : List α} {bs : List β} {cs : List γ} :
      P a b c → Forall₃ P as bs cs → Forall₃ P (a :: as) (b :: bs) (c :: cs)

/-- Triple-wise relations are preserved by concatenation. -/
theorem Forall₃.append {α β γ : Type} {P : α → β → γ → Prop} {as as' : List α} {bs bs' : List β}
    {cs cs' : List γ} (h : Forall₃ P as bs cs) (h' : Forall₃ P as' bs' cs') :
    Forall₃ P (as ++ as') (bs ++ bs') (cs ++ cs') := by
  induction h with
  | nil => exact h'
  | cons hp _ ih => exact Forall₃.cons hp ih

/-- **Keyed lists related three at a time with one key list are read alike at every key**: no entry at the key in
all three, or the first entries at the key, related. -/
theorem Forall₃.lookup {β γ δ : Type} {P : ℕ × β → ℕ × γ → ℕ × δ → Prop}
    (hk : ∀ a b c, P a b c → a.1 = b.1 ∧ a.1 = c.1) {as : List (ℕ × β)} {bs : List (ℕ × γ)} {cs : List (ℕ × δ)}
    (h : Forall₃ P as bs cs) (k : ℕ) :
    (as.lookup k = none ∧ bs.lookup k = none ∧ cs.lookup k = none) ∨
      ∃ a b c, as.lookup k = some a.2 ∧ bs.lookup k = some b.2 ∧ cs.lookup k = some c.2 ∧ P a b c := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @cons a b c as bs cs hp _ ih =>
      obtain ⟨h1, h2⟩ := hk a b c hp
      by_cases hka : k = a.1
      · refine Or.inr ⟨a, b, c, ?_, ?_, ?_, hp⟩
        · simp [List.lookup, hka]
        · simp [List.lookup, hka, h1]
        · simp [List.lookup, hka, h2]
      · have hb : k ≠ b.1 := by rw [← h1]; exact hka
        have hc : k ≠ c.1 := by rw [← h2]; exact hka
        simp only [List.lookup, beq_false_of_ne hka, beq_false_of_ne hb, beq_false_of_ne hc]
        exact ih

end Three

/-! ## The pieces of a key with their items and segments -/

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letter of a slot of a letter, none at an explicit letter. -/
def slotLetter {G : Type} : SlotItem R G → Option Letter
  | .inl _ => none
  | .inr x => some x.1

/-- The letters of a stretch of a word of the program. -/
def stretchLetters (P : DecoProgram) (w : ℕ) (b : Bool) (s e : ℕ) : List (Option Letter) :=
  (((decoWordAt P w b).drop s).take (e - s)).map fun u => some u.1

variable (rail : Letter → Bool) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G)
  (vals : List (CutValG G)) (P : DecoProgram)

/-- **A piece with its read items and its segments** (Lemmas 14.22 and 14.23): an explicit word read as its letters by
both; a stretch of the program whose letters the slots of the items carry, read by one run of the values when it
carries a part and by none otherwise, carrying a part when it has a letter off the rails, the slots of its items off
the rails being those of its segments. -/
def PieceTriple (t : List (ReadItem R) × RawPiece R × List (ReadSeg R)) : Prop :=
  match t.2.1 with
  | .inl z => t.1 = z.map ReadItem.lit ∧ t.2.2 = z.map ReadSeg.lit
  | .inr (w, b, s, e, f) =>
      (t.1.flatMap (readSlot leaf v)).map slotLetter = stretchLetters P w b s e ∧
      ((((decoWordAt P w b).drop s).take (e - s)).any (fun u => !rail u.1) = true → f = true) ∧
      (f = true → ∃ st len rev d g, t.2.2 = [ReadSeg.run st len rev d g]) ∧ (f = false → t.2.2 = []) ∧
      (t.1.flatMap (readSlot leaf v)).filter (offRail rail) = (t.2.2.flatMap (segSlots leaf vals)).filter (offRail rail)

/-- **The items, the pieces and the segments of a key cut alike, piece by piece**: an explicit word only alone. -/
def KeyTriples (items : List (ReadItem R)) (raw : List (RawPiece R)) (segs : List (ReadSeg R)) : Prop :=
  ∃ ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R)),
    items = ts.flatMap Prod.fst ∧ raw = ts.map (fun t => t.2.1) ∧ segs = ts.flatMap (fun t => t.2.2) ∧
      (∀ t ∈ ts, PieceTriple rail leaf v vals P t) ∧ ((∀ t ∈ ts, ∃ q, t.2.1 = .inr q) ∨ ts.length ≤ 1)

/-- Lists given by stretches form key triples. -/
theorem keyTriples_of_stretches {items : List (ReadItem R)} {raw : List (RawPiece R)} {segs : List (ReadSeg R)}
    (h : ∃ ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R)),
      items = ts.flatMap Prod.fst ∧ raw = ts.map (fun t => t.2.1) ∧ segs = ts.flatMap (fun t => t.2.2) ∧
        ∀ t ∈ ts, PieceTriple rail leaf v vals P t ∧ ∃ q, t.2.1 = .inr q) :
    KeyTriples rail leaf v vals P items raw segs := by
  obtain ⟨ts, h1, h2, h3, h4⟩ := h
  exact ⟨ts, h1, h2, h3, fun t ht => (h4 t ht).1, Or.inl fun t ht => (h4 t ht).2⟩

/-- A piece triple with a raw piece is a single stretch. -/
theorem stretches_single {t : List (ReadItem R) × RawPiece R × List (ReadSeg R)}
    (h : PieceTriple rail leaf v vals P t) (hq : ∃ q, t.2.1 = .inr q) :
    ∃ ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R)),
      t.1 = ts.flatMap Prod.fst ∧ [t.2.1] = ts.map (fun t => t.2.1) ∧ t.2.2 = ts.flatMap (fun t => t.2.2) ∧
        ∀ t ∈ ts, PieceTriple rail leaf v vals P t ∧ ∃ q, t.2.1 = .inr q :=
  ⟨[t], by simp, rfl, by simp, fun t' ht' => by rw [List.mem_singleton.mp ht']; exact ⟨h, hq⟩⟩

end Pieces

/-! ## The letters read by the items of a word -/

section WordLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {Dd : ReplayDeco} {p : MacroState} {G : Type} [Group G]
  {leaf : ℕ → G} {v : CEnd → CutValG G}

/-- The letter of the slot of a read item at a solution, none at an explicit letter. -/
def itemSlotLetter (v : CEnd → CutValG G) : ReadItem R → Option Letter
  | .letter e d _ => some (if d then dualLetter (v e).1 else (v e).1)
  | .lit _ => none

/-- The letters of the slots read off items are the item letters. -/
theorem map_slotLetter_flatMap : ∀ l : List (ReadItem R),
    (l.flatMap (readSlot leaf v)).map slotLetter = l.map (itemSlotLetter v)
  | [] => rfl
  | it :: l => by
      rw [List.flatMap_cons, List.map_append, map_slotLetter_flatMap l, List.map_cons]
      cases it <;> rfl

/-- **The items of the first letters of a word read the letters of the program**, dualized when flagged, at a
solution whose values carry the letters of the program. -/
theorem wordItems_slotLetters (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1) {w n : ℕ}
    (b d : Bool) (hends : ∀ j < n, CEnd.own (w, j) b ∈ endsOf (fun _ => false) p)
    (hn : n ≤ (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length) :
    ((wordItems (R := R) w n b d).flatMap (readSlot leaf v)).map slotLetter =
      ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).take n).map
        fun u => some (if d then dualLetter u.1 else u.1) := by
  rw [map_slotLetter_flatMap, wordItems, List.map_map]
  refine (List.map_congr_left fun j hj => ?_).trans (range_map_getD_eq_take _ ((0, false), (0, 0), [])
    (fun u : DecoLetter => some (if d then dualLetter u.1 else u.1)) hn |>.trans (List.map_take ..).symm)
  have hl := hlet _ (hends j (List.mem_range.mp hj))
  simp only [endLetter] at hl
  simp only [Function.comp_apply, itemSlotLetter, hl]

end WordLetters

/-! ## The pieces of the word nodes of an owner -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {vi : ℕ} {r : Recipe}
  {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G} {vals : List (CutValG G)}

/-- The letter of the slot read at a letter item is its value, dualized if needed. -/
theorem slotLetter_readSlot (e : CEnd) (d : Bool) (g : AccTerm) :
    (readSlot (R := R) leaf v (.letter e d g)).map slotLetter =
      [some (if d then dualLetter (v e).1 else (v e).1)] := rfl

/-- **The piece of one letter of a word of an owner with its item and its segments.** -/
theorem letter_triple (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r) {t : ℕ} (ht : t ∈ r.addresses)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (Dd.segsAt p (Dd.raOf p t)).length)
    {j : ℕ} (hj : j < (p.1.1.word t).length) (hjN : j < (Dd.segsAt p (Dd.raOf p t)).length) (d : Bool) :
    PieceTriple (R := R) rail leaf v vals (Dd.prog p)
      ([.letter (.own (t, j) true) d .one], letterPiece Dd rail p t j d, letterSegs rail p (t, j) true d) ∧
      ∃ q, (letterPiece (R := R) Dd rail p t j d) = .inr q := by
  have hall : CEnd.own (t, j) true ∈ endsOf (fun _ => false) p := own_mem_endsOf_all hvi hr ht hj true
  have hjW : j < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by rw [hlw]; exact hjN
  have hl := hlet _ hall
  have hlj : (endLetter Dd p (.own (t, j) true)) = (decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j] := by
    simp only [endLetter]
    exact List.getD_eq_getElem _ _ hjW
  rw [hlj] at hl
  -- the flag of the piece is off the rails exactly when the letter of the program is
  have hflag : rail (Expr.letterOf p.1.1 (t, j)) = true →
      rail (decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j].1 = true := fun h => by
    have hne : CEnd.own (t, j) true ∉ endsOf rail p := fun hm => by
      rw [(own_mem_endsOf_iff hvi hr ht hj true).mp hm] at h
      cases h
    have h' := hstart _ hall hne
    rwa [hlj] at h'
  have hfilt := filter_letterSegs (R := R) hdual hrailv hvals hvi hr ht hj true d (leaf := leaf)
  have hsegs : (!rail (Expr.letterOf p.1.1 (t, j))) = true → ∃ st len rev d' g,
      letterSegs (R := R) rail p (t, j) true d = [ReadSeg.run st len rev d' g] := fun h => by
    unfold letterSegs
    rw [Bool.not_eq_true'] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl⟩
  have hnil : (!rail (Expr.letterOf p.1.1 (t, j))) = false → letterSegs (R := R) rail p (t, j) true d = [] :=
    fun h => by
      unfold letterSegs
      rw [Bool.not_eq_false'] at h
      simp only [h, ↓reduceIte]
  cases d with
  | false =>
      refine ⟨⟨?_, ?_, hsegs, hnil, by rw [List.flatMap_singleton]; exact hfilt⟩, _, rfl⟩
      · rw [List.flatMap_singleton, slotLetter_readSlot, stretchLetters, Nat.add_sub_cancel_left,
          take_one_drop _ hjW]
        simp [hl]
      · intro hany
        rw [Nat.add_sub_cancel_left, take_one_drop _ hjW] at hany
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true'] at hany
        cases h : rail (Expr.letterOf p.1.1 (t, j))
        · rfl
        · rw [hflag h] at hany
          cases hany
  | true =>
      have hstr : ((decoWordAt (Dd.prog p) (Dd.raOf p t) false).drop
          ((Dd.segsAt p (Dd.raOf p t)).length - 1 - j)).take
          ((Dd.segsAt p (Dd.raOf p t)).length - j - ((Dd.segsAt p (Dd.raOf p t)).length - 1 - j)) =
          [DecoLetter.dual (decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j]] := by
        have hk : (Dd.segsAt p (Dd.raOf p t)).length - j - ((Dd.segsAt p (Dd.raOf p t)).length - 1 - j) = 1 := by
          omega
        have hlt : (Dd.segsAt p (Dd.raOf p t)).length - 1 - j <
            (decoWordAt (Dd.prog p) (Dd.raOf p t) false).length := by
          rw [show (false : Bool) = !true from rfl, decoWordAt_not, List.length_map, List.length_reverse, hlw]
          omega
        rw [hk, take_one_drop _ hlt]
        congr 1
        simp only [show (false : Bool) = !true from rfl, decoWordAt_not, List.getElem_map, List.getElem_reverse]
        congr 2
        rw [hlw]
        omega
      refine ⟨⟨?_, ?_, hsegs, hnil, by rw [List.flatMap_singleton]; exact hfilt⟩, _, rfl⟩
      · rw [List.flatMap_singleton, slotLetter_readSlot]
        simp only [↓reduceIte, stretchLetters]
        rw [hstr]
        simp [hl, DecoLetter.dual]
      · intro hany
        rw [hstr] at hany
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true'] at hany
        cases h : rail (Expr.letterOf p.1.1 (t, j))
        · rfl
        · have h1 := hflag h
          simp only [DecoLetter.dual, hdual] at hany
          rw [h1] at hany
          cases hany

/-- **A run of the first letters of a word of an owner with its items and its segment.** -/
theorem wordTriple_fwd (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r) {w n : ℕ}
    (hw : w ∈ r.addresses) (hn : n ≤ (p.1.1.word w).length)
    (hlwn : n ≤ (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length) (b : Bool) :
    PieceTriple (R := R) rail leaf v vals (Dd.prog p)
      (wordItems w n b false, .inr (Dd.raOf p w, true, 0, n, true), [wordRun rail p vi r w n b false false]) ∧
      ∃ q, (.inr (Dd.raOf p w, true, 0, n, true) : RawPiece R) = .inr q := by
  refine ⟨⟨?_, fun _ => rfl, fun _ => ⟨_, _, _, _, _, rfl⟩, fun h => absurd h (by decide), ?_⟩, _, rfl⟩
  · rw [wordItems_slotLetters hlet b false (fun j hj => own_mem_endsOf_all hvi hr hw (by omega) b) hlwn,
      stretchLetters]
    simp
  · rw [List.flatMap_singleton]
    exact filter_wordSlots hdual hrailv hvals hnd hvi hr hw b false n hn

/-- **A run of the first letters of a word of an owner read backwards and dualized with its items and its
segment.** -/
theorem wordTriple_rev (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r) {w n : ℕ}
    (hw : w ∈ r.addresses) (hn : n ≤ (p.1.1.word w).length)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (Dd.segsAt p (Dd.raOf p w)).length)
    (hnN : n ≤ (Dd.segsAt p (Dd.raOf p w)).length) {s : ℕ} (hs : s = (Dd.segsAt p (Dd.raOf p w)).length - n)
    (b : Bool) :
    PieceTriple (R := R) rail leaf v vals (Dd.prog p)
      ((wordItems w n b true).reverse, .inr (Dd.raOf p w, false, s, (Dd.segsAt p (Dd.raOf p w)).length, true),
        [wordRun rail p vi r w n b true true]) ∧
      ∃ q, (.inr (Dd.raOf p w, false, s, (Dd.segsAt p (Dd.raOf p w)).length, true) : RawPiece R) = .inr q := by
  subst hs
  refine ⟨⟨?_, fun _ => rfl, fun _ => ⟨_, _, _, _, _, rfl⟩, fun h => absurd h (by decide), ?_⟩, _, rfl⟩
  · rw [flatMap_reverse_readSlot, List.map_reverse,
      wordItems_slotLetters hlet b true (fun j hj => own_mem_endsOf_all hvi hr hw (by omega) b) (by rw [hlw]; exact
        hnN),
      stretchLetters, show (false : Bool) = !true from rfl, decoWordAt_not]
    have hm := mirror_stretch ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).map fun u => some (DecoLetter.dual u).1)
      (n := (Dd.segsAt p (Dd.raOf p w)).length) (s := 0) (e := n) (by rw [List.length_map, hlw]) (Nat.zero_le _) hnN
    simp only [Nat.sub_zero, List.drop_zero] at hm
    conv_rhs => simp only [List.map_take, List.map_drop, List.map_map, List.map_reverse, Function.comp_def]
    rw [hm, ← List.map_take]
    rfl
  · rw [List.flatMap_singleton]
    exact filter_wordSlots_rev hdual hrailv hvals hnd hvi hr hw b true hn

/-- Two piece triples with raw pieces form key triples. -/
theorem keyTriples_pair {P : DecoProgram} {t₁ t₂ : List (ReadItem R) × RawPiece R × List (ReadSeg R)}
    (h₁ : PieceTriple rail leaf v vals P t₁ ∧ ∃ q, t₁.2.1 = .inr q)
    (h₂ : PieceTriple rail leaf v vals P t₂ ∧ ∃ q, t₂.2.1 = .inr q) :
    KeyTriples rail leaf v vals P (t₁.1 ++ t₂.1) [t₁.2.1, t₂.2.1] (t₁.2.2 ++ t₂.2.2) := by
  refine ⟨[t₁, t₂], by simp, rfl, by simp, fun t ht => ?_, Or.inl fun t ht => ?_⟩
  · rcases List.mem_pair.mp ht with rfl | rfl
    · exact h₁.1
    · exact h₂.1
  · rcases List.mem_pair.mp ht with rfl | rfl
    · exact h₁.2
    · exact h₂.2

variable (X NT Dd hpos transportLabel coreOf rail p vi r) in
/-- **The items, the pieces and the segments of the word nodes of a subrecipe cut alike**, key by key, piece by
piece (Lemmas 14.22 and 14.23), at a solution whose values carry the letters of the program. -/
theorem passTriples (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hlw : ∀ a ∈ r.addresses,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length)
    (htr : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
      Dd.segsAt p (Dd.raOf p t) ≠ []) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) → (∀ c ∈ leavesOf r', c ∈ leavesOf r) →
      Forall₃ (fun a b c => a.1 = b.1 ∧ a.1 = c.1 ∧ KeyTriples rail leaf v vals (Dd.prog p) a.2 b.2 c.2)
        (passReads X NT Dd hpos transportLabel coreOf rail p r' offW)
        (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW)
        (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW) := by
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW hsub hleaves
      have ht : t ∈ r.addresses := hsub t (by simp [Expr.addresses])
      by_cases h1 : NT.listOne l = true
      · have htable : Forall₃ (fun a b c => a.1 = b.1 ∧ a.1 = c.1 ∧ KeyTriples rail leaf v vals (Dd.prog p) a.2 b.2 c.2)
            ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadItem.lit)).toList
            ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  [(.inl (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)) : RawPiece R)])).toList
            ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)).toList := by
          cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
          | none => exact Forall₃.nil
          | some e =>
              refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
              exact ⟨[((zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadItem.lit,
                .inl (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)),
                (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)], by simp, rfl,
                by simp, fun t' ht' => by rw [List.mem_singleton.mp ht']; exact ⟨rfl, rfl⟩, Or.inr (le_refl _)⟩
        by_cases h2 : l = transportLabel
        · subst h2
          simp only [passReads, passPieces, passReadSegs, h1, ↓reduceIte]
          have hne := htr _ s t (hleaves _ (by simp [leavesOf])) h1 rfl
          have hN : 0 < (Dd.segsAt p (Dd.raOf p t)).length := List.length_pos_of_ne_nil hne
          have hj : 0 < (p.1.1.word t).length := by rw [← hlen t ht]; exact hN
          have hT := letter_triple (R := R) (leaf := leaf) (vals := vals) hdual hrailv hvals hlet hstart hvi hr ht
            (hlw t ht) hj hN false
          refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
          exact keyTriples_of_stretches rail leaf v vals _ (stretches_single rail leaf v vals _ hT.1 hT.2)
        · rcases hc : coreOf l with _ | k
          · simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
            exact htable
          · cases k with
            | sl s' =>
                simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
                refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
                have hkN : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                    (Dd.segsAt p (Dd.raOf p t)).length := by omega
                have hk : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                    (p.1.1.word t).length := by rw [← hlen t ht]; exact hkN
                exact keyTriples_pair
                  (wordTriple_fwd hdual hrailv hvals hlet hnd hvi hr ht hk (by rw [hlw t ht]; exact hkN) true)
                  (wordTriple_rev hdual hrailv hvals hlet hnd hvi hr ht hk (hlw t ht) hkN rfl true)
            | dl s' =>
                simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
                refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
                have hT : ∀ j ∈ List.range (Dd.segsAt p (Dd.raOf p t)).length, ∀ d : Bool,
                    PieceTriple (R := R) rail leaf v vals (Dd.prog p)
                      ([.letter (.own (t, j) true) d .one], letterPiece Dd rail p t j d,
                        letterSegs rail p (t, j) true d) ∧
                      ∃ q, (letterPiece (R := R) Dd rail p t j d) = .inr q := fun j hj d => by
                  have hjN := List.mem_range.mp hj
                  exact letter_triple hdual hrailv hvals hlet hstart hvi hr ht (hlw t ht)
                    (by rw [← hlen t ht]; exact hjN) hjN d
                refine ⟨(List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap fun j =>
                    [([.letter (.own (t, j) true) false .one], letterPiece Dd rail p t j false,
                        letterSegs rail p (t, j) true false),
                      ([.letter (.own (t, j) true) true .one], letterPiece Dd rail p t j true,
                        letterSegs rail p (t, j) true true),
                      ([.letter (.own (t, j) true) true .one], letterPiece Dd rail p t j true,
                        letterSegs rail p (t, j) true true),
                      ([.letter (.own (t, j) true) false .one], letterPiece Dd rail p t j false,
                        letterSegs rail p (t, j) true false)], ?_, ?_, ?_, ?_, Or.inl ?_⟩
                · simp [List.flatMap_assoc]
                · simp [List.map_flatMap]
                · simp [List.flatMap_assoc]
                · intro x hx
                  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact (hT j hj false).1
                  · exact (hT j hj true).1
                  · exact (hT j hj true).1
                  · exact (hT j hj false).1
                · intro x hx
                  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact (hT j hj false).2
                  · exact (hT j hj true).2
                  · exact (hT j hj true).2
                  · exact (hT j hj false).2
            | cl s' ch =>
                simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | cu s' =>
                simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
            | dp s' =>
                simp only [passReads, passPieces, passReadSegs, h1, h2, ↓reduceIte, hc]
                exact htable
      · simp only [passReads, passPieces, passReadSegs, h1, Bool.false_eq_true, ↓reduceIte]
        exact Forall₃.nil
  | identity _ => intro _ _ _; exact Forall₃.nil
  | cup w =>
      intro offW hsub _
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
      refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
      exact keyTriples_pair
        (wordTriple_fwd hdual hrailv hvals hlet hnd hvi hr hw hm (by rw [hlw w hw]) true)
        (wordTriple_rev hdual hrailv hvals hlet hnd hvi hr hw hm (hlw w hw) (le_refl _) (by simp) false)
  | cap w =>
      intro offW hsub _
      have hw : w ∈ r.addresses := hsub w (by simp [Expr.addresses])
      have hm : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := (hlen w hw).le
      simp only [passReads, passPieces, passReadSegs]
      split_ifs
      · exact Forall₃.nil
      · refine Forall₃.cons ⟨rfl, rfl, ?_⟩ Forall₃.nil
        exact keyTriples_pair
          (wordTriple_rev hdual hrailv hvals hlet hnd hvi hr hw hm (hlw w hw) (le_refl _) (by simp) true)
          (wordTriple_fwd hdual hrailv hvals hlet hnd hvi hr hw hm (by rw [hlw w hw]) false)
  | comp f g ihf ihg =>
      intro offW hsub hleaves
      simp only [passReads, passPieces, passReadSegs]
      exact (ihf offW (fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (fun c hc => hleaves c (by simp [leavesOf, hc]))).append
        (ihg _ (fun a ha => hsub a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
  | tensor f g ihf ihg =>
      intro offW hsub hleaves
      simp only [passReads, passPieces, passReadSegs]
      exact (ihf offW (fun a ha => hsub a (by simp [Expr.addresses, ha]))
        (fun c hc => hleaves c (by simp [leavesOf, hc]))).append
        (ihg _ (fun a ha => hsub a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))

variable (NT Dd transportLabel rail p vi r) in
/-- **The item, the piece and the segment of the input of every transport of a subrecipe cut alike** (Lemma 14.34),
key by key, at a solution whose values carry the letters of the program: the source word of the transport, read
forward, fitting in the program. -/
theorem passInputTriples (hdual : ∀ a, rail (dualLetter a) = rail a)
    (hrailv : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (v e).1 = true)
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hlw : ∀ a ∈ r.addresses,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) →
      Forall₃ (fun (a : ℕ × List (ReadItem R)) (b : ℕ × RawPiece R) (c : ℕ × ReadSeg R) => a.1 = b.1 ∧ a.1 = c.1 ∧
          PieceTriple rail leaf v vals (Dd.prog p) (a.2, b.2, [c.2]) ∧
          ∃ w bb s e f, b.2 = .inr (w, bb, s, e, f) ∧ e ≤ (decoWordAt (Dd.prog p) w bb).length)
        (passInputReads NT Dd transportLabel p r' offW)
        (passInputPieces NT Dd transportLabel p r' offW)
        (passInputSegs NT Dd transportLabel rail p vi r r' offW) := by
  intro r'
  induction r' with
  | coupon l s t =>
      intro offW hsub
      have hs : s ∈ r.addresses := hsub s (by simp [Expr.addresses])
      simp only [passInputReads, passInputPieces, passInputSegs]
      split_ifs
      · refine Forall₃.cons ⟨rfl, rfl, ?_, _, _, _, _, _, rfl, by rw [hlw s hs]⟩ Forall₃.nil
        have hm : (Dd.segsAt p (Dd.raOf p s)).length ≤ (p.1.1.word s).length := (hlen s hs).le
        exact (wordTriple_fwd hdual hrailv hvals hlet hnd hvi hr hs hm (by rw [hlw s hs]) false).1
      · exact Forall₃.nil
  | identity _ => intro _ _; exact Forall₃.nil
  | cup _ => intro _ _; exact Forall₃.nil
  | cap _ => intro _ _; exact Forall₃.nil
  | comp f g ihf ihg =>
      intro offW hsub
      simp only [passInputReads, passInputPieces, passInputSegs]
      exact (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha])).append
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))
  | tensor f g ihf ihg =>
      intro offW hsub
      simp only [passInputReads, passInputPieces, passInputSegs]
      exact (ihf offW fun a ha => hsub a (by simp [Expr.addresses, ha])).append
        (ihg _ fun a ha => hsub a (by simp [Expr.addresses, ha]))

end Owner

end CutGraph

end SymPlGH.Record.Direct
