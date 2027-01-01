module

public import SymPlGH.Even.Direct.Compile.CompileForced
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots

/-!
# The unread caps of the rail words

Lemmas 14.36 and 14.37 (the rails are never selected at a block), Lemma 14.34 (the physical rails are
auxiliary letters. Their own data do not create reader variables),
with Lemma 14.34 (genuine cups and caps carry no positions; a word cap is read at its input).

A rail word (`railWord`) is a nonempty word of rail letters. The expansion of the cap of a word (`wordCapAt`) is the
genuine cap of the word, unread, at a rail word, and its read cap at every other word: no reader reads a rail letter.
With no rail letter every cap is read (`wordCapAt_noRail`). The two branches have the same value (`mapRep_wordCapAt`)
and both are forced up to their reader layers (`forcedR_wordCapAt`); the reader slots of an unread cap are empty, those
of a read cap its reader layer (`readSlots_wordCapAt`). The expansion over the datum with these caps
(`datumExpansionAt`) has forced lists (`forcedLists_datumExpansionAt`) and genuine cups and caps
(`genuineTurns_datumExpansionAt`), and is the expansion over the datum when no letter is a rail letter
(`datumExpansionAt_noRail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The rail words -/

/-- **A rail word** (Lemmas 14.34, 14.36 and 14.37): a nonempty word of rail letters. -/
def railWord (rail : Letter → Bool) (w : Word) : Bool := !w.isEmpty && w.all rail

/-- **With no rail letter no word is a rail word.** -/
theorem railWord_noRail (w : Word) : railWord (fun _ => false) w = false := by
  cases w with
  | nil => rfl
  | cons a w => simp [railWord]

/-- **A rail word has rail letters only.** -/
theorem rail_of_railWord {rail : Letter → Bool} {w : Word} (h : railWord rail w = true) : ∀ a ∈ w, rail a = true := by
  simp only [railWord, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- **A word with a letter off the rails is no rail word.** -/
theorem railWord_eq_false {rail : Letter → Bool} {w : Word} {a : Letter} (ha : a ∈ w) (h : rail a = false) :
    railWord rail w = false := by
  cases hw : railWord rail w
  · rfl
  · rw [rail_of_railWord hw a ha] at h
    cases h

/-! ## The cap of a word -/

section Cap

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (rail : Letter → Bool)

/-- **The cap of the expansion at a word** (Lemmas 14.34, 14.36 and 14.37): the genuine cap of a rail word, unread; the
read cap of every other word. -/
def wordCapAt (w : Word) : OExpr S ((WordNode.dualWord w ++ w).map lo) [] :=
  if railWord rail w then wordCap lo letterCap w else readCap lo letterCap w

variable {lo letterCap rail}

/-- The word cap of a rail word is its unread cap. -/
theorem wordCapAt_of_railWord {w : Word} (h : railWord rail w = true) :
    wordCapAt lo letterCap rail w = wordCap lo letterCap w := by
  simp [wordCapAt, h]

/-- The word cap of a word that is not a rail word is its read cap. -/
theorem wordCapAt_of_not_railWord {w : Word} (h : railWord rail w = false) :
    wordCapAt lo letterCap rail w = readCap lo letterCap w := by
  simp [wordCapAt, h]

/-- **With no rail letter every cap is read.** -/
theorem wordCapAt_noRail (w : Word) : wordCapAt lo letterCap (fun _ => false) w = readCap lo letterCap w :=
  wordCapAt_of_not_railWord (railWord_noRail w)

end Cap

/-! ## Over a record datum -/

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {lo : Letter → Fin R.letters}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []} (rail : Letter → Bool)

/-- **The reader slots of the cap of a word** (Lemmas 14.36 and 14.37): none at a rail word, the reader layer of the
read cap at every other word, when the caps of the letters are forced. -/
theorem readSlots_wordCapAt (hF : ∀ a, Forced R laws (letterCap a)) (w : Word) :
    readSlots (wordCapAt lo letterCap rail w) =
      if railWord rail w then [] else (readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1) := by
  unfold wordCapAt
  split_ifs
  · exact readSlots_forced _ (forced_wordCap_of (laws := laws) lo letterCap hF w)
  · exact readSlots_readCap (laws := laws) lo letterCap hF w

/-- **The cap of a word is forced up to its reader layer** when the caps of the letters are forced. -/
theorem forcedR_wordCapAt (hF : ∀ a, Forced R laws (letterCap a)) (w : Word) :
    ForcedR R laws (wordCapAt lo letterCap rail w) := by
  unfold wordCapAt
  split_ifs
  · exact forcedR_of_forced _ (forced_wordCap_of (laws := laws) lo letterCap hF w)
  · exact Or.inr (Or.inr ⟨isReadLayer_readsOn _, forced_wordCap_of (laws := laws) lo letterCap hF w⟩)

/-- **The cap of a word has the value of the genuine cap**: the reader layer of a read cap does not change it. -/
theorem mapRep_wordCapAt {w : Word} {G : List ℕ → List ℕ → L.K}
    (h : MapRep R.letterDim R.signatureMat (wordCap lo letterCap w) G) :
    MapRep R.letterDim R.signatureMat (wordCapAt lo letterCap rail w) G := by
  unfold wordCapAt
  split_ifs
  · exact h
  · exact mapRep_readCap h

end Datum

/-! ## The expansion over the datum with unread rail caps -/

section Expansion

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))

/-- **The expansion over the datum with unread rail caps** (for Lemma 14.13): the letter map, the coupons of list
`1`, the read cups of the words, the caps `wordCapAt` of the words: unread at the rail words, read elsewhere. -/
def datumExpansionAt : CompressedExpansion R.signature where
  letterOf := lo
  table := table
  cup w := some (readCup lo (letterCupOf lo hdual) w)
  cap w := some (wordCapAt lo (letterCapOf lo hdual) rail w)

/-- **With no rail letter the expansion is the expansion over the datum.** -/
theorem datumExpansionAt_noRail : datumExpansionAt lo hdual (fun _ => false) table = datumExpansion lo hdual table := by
  simp only [datumExpansionAt, datumExpansion, wordCapAt_noRail]

/-- **The expansion with unread rail caps has forced lists** (Lemma 14.34) when its table entries are forced
up to their reader layers and the cup and cap coupons of the datum are natural. -/
theorem forcedLists_datumExpansionAt (laws : R.Laws)
    (tableForced : ∀ l u v e, table l u v = some e → ForcedR R laws e)
    (cups : ∀ b, R.NaturalCoupon laws (datumCup R b)) (caps : ∀ b, R.NaturalCoupon laws (datumCap R b)) :
    (datumExpansionAt lo hdual rail table).ForcedLists R laws where
  table := tableForced
  cup w e h := by
    cases h
    exact Or.inr (Or.inl ⟨forced_wordCup lo hdual cups w, isReadLayer_readsOn _⟩)
  cap w e h := by
    cases h
    unfold wordCapAt
    split_ifs
    · exact forcedR_of_forced _ (forced_wordCap lo hdual caps w)
    · exact Or.inr (Or.inr ⟨isReadLayer_readsOn _, forced_wordCap lo hdual caps w⟩)

/-- **The cups and caps of the expansion with unread rail caps are genuine** when those of the datum are: a rail cap is
the genuine cap itself. -/
theorem genuineTurns_datumExpansionAt (cups : CupsGenuine R) (caps : CapsGenuine R) (D : ℕ → ℕ) :
    GenuineTurns R.letterDim R.signatureMat (datumExpansionAt lo hdual rail table) D where
  cup W _ := ⟨_, rfl, mapRep_readCup (mapRep_wordCup (fun a => by
    unfold letterCupOf
    rw [mapRep_castTarget, mapRep_castSource]
    exact mapRep_cupCoupon R cups (lo a)) W)⟩
  cap W _ := ⟨_, rfl, mapRep_wordCapAt rail (mapRep_wordCap (fun a => by
    unfold letterCapOf
    rw [mapRep_castTarget, mapRep_castSource]
    exact mapRep_capCoupon R caps (lo a)) W)⟩

end Expansion

end SymPlGH.Record.Direct
