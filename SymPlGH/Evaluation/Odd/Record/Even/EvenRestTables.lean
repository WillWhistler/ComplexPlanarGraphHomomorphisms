module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestPass

/-!
# The fallbacks at the word nodes as finite tables

See Section 14. At a node read through its expansion the port word is the empty word or a
letter of the alphabet in one of its orientations, the selected words have at most two letters, and the currents are
among the listed ones. So the read cup, the read cap and the transports through the expansion, read on explicit
selected words (`readCupL_den`, `capFallback_den`, `trFallback_den`), are fixed finite tables (`cupTableProgram`,
`capTableProgram`, `trTableP`), and these tables give the fallbacks of the pass (`fbOK_tables`). Their entries weigh at most
a constant (`tableW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode DecoLetter eraseDecorated trW decoNodeBits decoNodeCode decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The keys -/

section Keys

variable (alpha : List Letter) (Gl : List ℕ) (B : ℕ)

/-- The port words read through their expansions: the empty word and the letters of the alphabet in both
orientations. -/
def fbWords : List Word := [] :: alpha.flatMap fun a => [[a], [(a.1, !a.2)]]

/-- The selected words of at most two letters. -/
def shortSels : List (SelWord R) :=
  [] :: ((MemoKey.slotsList (R := R)).map fun s => [s]) ++
    (MemoKey.slotsList (R := R)).flatMap fun s => (MemoKey.slotsList (R := R)).map fun t => [s, t]

/-- Every slot is in the list of slots. -/
theorem mem_slotsList (s : Slot R) : s ∈ MemoKey.slotsList (R := R) :=
  Finset.mem_toList.mpr (Finset.mem_univ s)

/-- Every label is in the list of labels. -/
theorem mem_permsList (g : R.Perms) : g ∈ MemoKey.permsList (R := R) :=
  Finset.mem_toList.mpr (Finset.mem_univ g)

/-- Every selected word of length at most two is in the list of short selected words. -/
theorem mem_shortSels {w : SelWord R} (hw : w.length ≤ 2) : w ∈ shortSels (R := R) := by
  match w, hw with
  | [], _ => simp [shortSels]
  | [s], _ => simp [shortSels, mem_slotsList]
  | [s, t], _ => simp [shortSels, mem_slotsList]

/-- The word of a late node of a program with letters in `alpha` is in the list of fallback words. -/
theorem mem_fbWords (P : DecoProgram) (hα : ∀ j p, P.node j = .letter p → p.1 ∈ alpha) {j : ℕ} (hj : Late P j)
    (b : Bool) : pw (eraseDecorated P) j b ∈ fbWords alpha := by
  rw [pw_late P hj]
  rcases hn : P.node j with _ | p | _ | _ | _
  · simp [pwOf, fbWords]
  · have ha := hα j p hn
    cases b
    · simp only [pwOf, Bool.false_eq_true, ↓reduceIte, fbWords, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨p.1, ha, by simp⟩
    · simp only [pwOf, ↓reduceIte, fbWords, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨p.1, ha, by simp⟩
  all_goals simp [pwOf, fbWords]

/-- The keys of the read cups through the expansion. -/
def cupKeys : List (Word × R.Perms × SelWord R × Fin B) :=
  (fbWords alpha).flatMap fun w => (MemoKey.permsList (R := R)).flatMap fun h => (shortSels (R := R)).flatMap fun s =>
    (List.finRange B).map fun c => (w, h, s, c)

/-- The keys of the read caps through the expansion. -/
def capKeys : List (Word × R.Perms × SelWord R × SelWord R × Fin B) :=
  (fbWords alpha).flatMap fun w => (MemoKey.permsList (R := R)).flatMap fun h => (shortSels (R := R)).flatMap fun s =>
    (shortSels (R := R)).flatMap fun t => (List.finRange B).map fun c => (w, h, s, t, c)

/-- The keys of the transports through the expansion (the currents listed, and the current `0` of the empty
word). -/
def trKeys : List (Word × ℕ × R.Perms × SelWord R × Fin B) :=
  (fbWords alpha).flatMap fun w => (0 :: Gl).flatMap fun N => (MemoKey.permsList (R := R)).flatMap fun h =>
    (shortSels (R := R)).flatMap fun s => (List.finRange B).map fun c => (w, N, h, s, c)

/-- A fallback word with a label, a short selected word and a column is a key of the cup table. -/
theorem mem_cupKeys {w : Word} (hw : w ∈ fbWords alpha) (h : R.Perms) {s : SelWord R} (hs : s.length ≤ 2) (c : Fin B) :
    (w, h, s, c) ∈ cupKeys alpha B := by
  simp only [cupKeys, List.mem_flatMap, List.mem_map]
  exact ⟨w, hw, h, mem_permsList h, s, mem_shortSels hs, c, List.mem_finRange c, rfl⟩

/-- A fallback word with a label, two short selected words and a column is a key of the cap table. -/
theorem mem_capKeys {w : Word} (hw : w ∈ fbWords alpha) (h : R.Perms) {s t : SelWord R} (hs : s.length ≤ 2)
    (ht : t.length ≤ 2) (c : Fin B) : (w, h, s, t, c) ∈ capKeys alpha B := by
  simp only [capKeys, List.mem_flatMap, List.mem_map]
  exact ⟨w, hw, h, mem_permsList h, s, mem_shortSels hs, t, mem_shortSels ht, c, List.mem_finRange c, rfl⟩

/-- A fallback word with a line value in `0 :: Gl`, a label, a short selected word and a column is a key of the
transport table. -/
theorem mem_trKeys {w : Word} (hw : w ∈ fbWords alpha) {N : ℕ} (hN : N ∈ 0 :: Gl) (h : R.Perms) {s : SelWord R}
    (hs : s.length ≤ 2) (c : Fin B) : (w, N, h, s, c) ∈ trKeys alpha Gl B := by
  simp only [trKeys, List.mem_flatMap, List.mem_map]
  exact ⟨w, hw, N, hN, h, mem_permsList h, s, mem_shortSels hs, c, List.mem_finRange c, rfl⟩

end Keys

/-! ## The weights of a fixed table -/

section TableWeights

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The largest weight of the values of a fixed table. -/
def tableW {Key : Type} (keys : List Key) (value : Key → T.Entry) : ℕ := (keys.map fun k => ew T LB (value k)).sum

/-- The value of a fixed finite table at any key has weight at most the total weight of its values. -/
theorem ew_table_le {Key : Type} [BEq Key] [LawfulBEq Key] (keyBits : BitEncoding Key) (keys : List Key)
    (value : Key → T.Entry) (key : Key) :
    ew T LB ((fixedFiniteValueTableProgram keyBits (eBits T LB) keys value none).run key) ≤ tableW T LB keys value := by
  rw [fixedFiniteValueTableProgram_run]
  unfold tableW
  rcases hget : (keys.map value)[keys.idxOf key]? with _ | v
  · simp [ew]
  · simp only [Option.getD_some]
    have hmem : v ∈ keys.map value := List.mem_of_getElem? hget
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
    have := List.single_le_sum (l := keys.map fun k => ew T LB (value k)) (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨k, hk, rfl⟩)
    exact this

end TableWeights

/-! ## The tables of the fallbacks -/

section Tables

variable (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterHE : Letter → R.Perms → (SelAlg.explicit R).Sel → Fin M.blocks → T.Entry)
  (LB : LedgerOps Λ) (alpha : List Letter) (Gl : List ℕ)

/-- The read cup through the expansion on explicit selected words. -/
def cupFbVal (k : Word × R.Perms × SelWord R × Fin M.blocks) : T.Entry :=
  readCupL X.letterOf letterCup (SelAlg.explicit R) T couponOut carries leaf letterHE k.1 k.2.1 k.2.2.1 k.2.2.2

/-- The read cap through the expansion on explicit selected words. -/
def capFbVal (k : Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) : T.Entry :=
  capFallback X.letterOf letterCap hF (SelAlg.explicit R) T couponOut carries leaf k.1 k.2.1 k.2.2.1 k.2.2.2.1
    k.2.2.2.2

/-- **The table of the read cups through the expansion.** -/
def cupTableProgram : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks)))) (eBits T LB) :=
  fixedFiniteValueTableProgram _ (eBits T LB) (cupKeys alpha M.blocks)
    (cupFbVal X letterCup T couponOut carries leaf letterHE) none

/-- **The table of the read caps through the expansion.** -/
def capTableProgram : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB) :=
  fixedFiniteValueTableProgram _ (eBits T LB) (capKeys alpha M.blocks)
    (capFbVal X letterCap hF T couponOut carries leaf) none

variable (P : DecoProgram) (D : DecoReading R)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

/-- The denotation of a reference to a late node has length at most one. -/
theorem len_den_late {j : ℕ} (hj : Late P j) (g : R.Perms) (b : Bool) :
    (DecoSel.den P D (.ref j g b)).length ≤ 1 := by
  rw [← DecoSel.len_eq P D]
  exact len_le_one_of_late P j hj

end Tables

end SymPlGH.Evaluation.Odd.Record.EvenProg
