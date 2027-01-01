module

public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Even.Direct.Replay.ReplayOracleRankLift
public import SymPlGH.Evaluation.Odd.Record.SummedOutputs
public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Even.Direct.TD.TDKappa

/-!
# The letters of the oracle values along the elimination

Lemmas 14.34 and 14.37 (the oracle values of the word nodes; forward replay of a
recorded operation preserves the origin and transported position of every surviving old letter), Lemma 14.23.

The letters of a term over the decorated program are read by a word node (`LettersRead`) when they are the letters of
the readers of its expansion, in order. The oracle values of an instrumented state carry the letters read by its
word nodes (`LettersW`) when this holds at every word node, each at its key. The elimination moves the keys of the
values and maps their members, never their letters (`decoSelLetters_map`), and the new word nodes it creates
read what their values carry: the identities read nothing and carry the empty word, the read cup of a rotation reads
the dual of the word of the moved port and the word, as its value carries the moved runs of the two ends, and the read
caps of a rotation and of a cap read the same, at a port whose cap reads its slots. So the property holds at the
compiled expression of a state when it holds at its nodes (`finalW_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Words of conditions at the word nodes -/

section Shapes

variable {S S' : CExpr R.signature → ℕ → Prop}

/-- A condition at the word nodes depends only on the condition at the keys of the expression. -/
theorem shapesAt_congr : ∀ (c : CExpr R.signature) (off : ℕ),
    (∀ J k, off ≤ k → k < off + nWord c → (S J k ↔ S' J k)) → (ShapesAt S c off ↔ ShapesAt S' c off)
  | .comp f g, off, h => by
      simp only [ShapesAt]
      rw [shapesAt_congr f off fun J k h1 h2 => h J k h1 (by simp only [nWord]; omega),
        shapesAt_congr g _ fun J k h1 h2 => h J k (by omega) (by simp only [nWord]; omega)]
  | .tensor f g, off, h => by
      simp only [ShapesAt]
      rw [shapesAt_congr f off fun J k h1 h2 => h J k h1 (by simp only [nWord]; omega),
        shapesAt_congr g _ fun J k h1 h2 => h J k (by omega) (by simp only [nWord]; omega)]
  | .table _ _ _, off, h => h _ off le_rfl (by simp [nWord])
  | .identity _, off, h => h _ off le_rfl (by simp [nWord])
  | .cup _, off, h => h _ off le_rfl (by simp [nWord])
  | .cap _, off, h => h _ off le_rfl (by simp [nWord])
  | .occ _, _, _ => Iff.rfl
  | .read _, _, _ => Iff.rfl
  | .select _, _, _ => Iff.rfl

/-- A condition at the word nodes read after `k` more keys. -/
theorem shapesAt_add : ∀ (c : CExpr R.signature) (off k : ℕ),
    ShapesAt S c (off + k) ↔ ShapesAt (fun J j => S J (j + k)) c off
  | .comp f g, off, k => by
      simp only [ShapesAt]
      rw [shapesAt_add f off k, ← shapesAt_add g (off + nWord f) k, Nat.add_right_comm]
  | .tensor f g, off, k => by
      simp only [ShapesAt]
      rw [shapesAt_add f off k, ← shapesAt_add g (off + nWord f) k, Nat.add_right_comm]
  | .table _ _ _, _, _ => Iff.rfl
  | .identity _, _, _ => Iff.rfl
  | .cup _, _, _ => Iff.rfl
  | .cap _, _, _ => Iff.rfl
  | .occ _, _, _ => Iff.rfl
  | .read _, _, _ => Iff.rfl
  | .select _, _, _ => Iff.rfl

/-- A condition at the word nodes gives every weaker condition. -/
theorem shapesAt_mono (h : ∀ J k, S J k → S' J k) :
    ∀ (c : CExpr R.signature) (off : ℕ), ShapesAt S c off → ShapesAt S' c off
  | .comp f g, off, hc => ⟨shapesAt_mono h f off hc.1, shapesAt_mono h g _ hc.2⟩
  | .tensor f g, off, hc => ⟨shapesAt_mono h f off hc.1, shapesAt_mono h g _ hc.2⟩
  | .table _ _ _, off, hc => h _ off hc
  | .identity _, off, hc => h _ off hc
  | .cup _, off, hc => h _ off hc
  | .cap _, off, hc => h _ off hc
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial

end Shapes

/-! ## The letters read by the word nodes -/

section Letters

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (P : DecoProgram)

/-- **The letters of a term are read by a word node** (Lemmas 14.34 and 14.37): at the expansion of
the word node, the letters of
the term over the decorated program are the letters of the readers of the expansion, in order. -/
def LettersRead {G : Type} (J : CExpr R.signature) (σ : DecoSel R G) : Prop :=
  ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), CExpr.expandVars X ws J = some (E, ps) →
    decoSelLetters X.letterOf P σ = SymPlGH.Evaluation.Odd.Record.Expr.readLetters E.2.2

/-- **The values of an oracle carry the letters read by the word nodes of an expression**, each word node at its key. -/
abbrev LettersReadAt {G : Type} (O : ℕ → DecoSel R G) (c : CExpr R.signature) (off : ℕ) : Prop :=
  ShapesAt (fun J k => LettersRead X ws P J (O k)) c off

/-- The value of an instrumented state at a key: its listed term, the empty word off the list. -/
def valueW (x : NodeW R) (k : ℕ) : DecoSel R AccTerm := (x.2.2.1.lookup k).getD (.lit [])

/-- **The oracle values of an instrumented state carry the letters read by its word nodes** (Lemmas 14.34 and 14.37). -/
def LettersW (x : NodeW R) : Prop := LettersReadAt X ws P (valueW x) x.1 0

variable {X ws P}

/-- Letters read depend only on the letters of the selection. -/
theorem lettersRead_congr {G G' : Type} {J : CExpr R.signature} {σ : DecoSel R G} {σ' : DecoSel R G'}
    (h : decoSelLetters X.letterOf P σ = decoSelLetters X.letterOf P σ') :
    LettersRead X ws P J σ ↔ LettersRead X ws P J σ' := by
  unfold LettersRead
  rw [h]

/-- The letters at the word nodes depend only on the letters of the values at the keys of the expression. -/
theorem lettersAt_congr {G G' : Type} {O : ℕ → DecoSel R G} {O' : ℕ → DecoSel R G'} (c : CExpr R.signature)
    (off : ℕ) (h : ∀ k, off ≤ k → k < off + nWord c →
      decoSelLetters X.letterOf P (O k) = decoSelLetters X.letterOf P (O' k)) :
    LettersReadAt X ws P O c off ↔ LettersReadAt X ws P O' c off :=
  shapesAt_congr c off fun _ k h1 h2 => lettersRead_congr (h k h1 h2)

/-- The letters at the word nodes read after `k` more keys. -/
theorem lettersAt_add {G : Type} (O : ℕ → DecoSel R G) (c : CExpr R.signature) (off k : ℕ) :
    LettersReadAt X ws P O c (off + k) ↔ LettersReadAt X ws P (fun j => O (j + k)) c off :=
  shapesAt_add c off k

/-- **An identity reads no letter**: a term of no letters is read by it. -/
theorem lettersRead_identity {G : Type} (q : ℕ × Bool) {σ : DecoSel R G} (h : decoSelLetters X.letterOf P σ = []) :
    LettersRead X ws P (.identity q) σ := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact h

/-- **The identities of a row read no letter.** -/
theorem lettersAt_idRow (e0 : ℕ) (addr : ℕ → ℕ) {G : Type} {O : ℕ → DecoSel R G} :
    ∀ (row : List (ℕ × Bool)) (off : ℕ), (∀ k, off ≤ k → decoSelLetters X.letterOf P (O k) = []) →
      LettersReadAt X ws P O (idRow (S := R.signature) e0 addr row) off
  | [], off, h => lettersRead_identity _ (h off le_rfl)
  | _ :: row, off, h =>
      ⟨lettersRead_identity _ (h off le_rfl), lettersAt_idRow e0 addr row _ fun k hk => h k (by omega)⟩

/-- The value of an instrumented state read through the members at the lists and the frames. -/
theorem nodeO_eq_valueW (leaf fr : ℕ → R.Perms) (x : NodeW R) (k : ℕ) :
    nodeO leaf fr x k = (valueW x k).map (AccTerm.eval leaf fr) := rfl

/-- The letters of the node oracle are the letters of the node value. -/
theorem decoSelLetters_nodeO (lo : Letter → Fin R.letters) (leaf fr : ℕ → R.Perms) (x : NodeW R) (k : ℕ) :
    decoSelLetters lo P (nodeO leaf fr x k) = decoSelLetters lo P (valueW x k) := by
  rw [nodeO_eq_valueW, decoSelLetters_map]

/-- **The letters of an instrumented state read at the members at any lists and frames.** -/
theorem lettersW_iff_nodeO (leaf fr : ℕ → R.Perms) (x : NodeW R) :
    LettersW X ws P x ↔ LettersReadAt X ws P (nodeO leaf fr x) x.1 0 :=
  lettersAt_congr x.1 0 fun k _ _ => (decoSelLetters_nodeO X.letterOf leaf fr x k).symm

end Letters

/-! ## The steps of the elimination -/

section Steps

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}

/-- The value of a substituted node is the substituted value. -/
theorem valueW_substW (f : AccTerm → AccTerm) (x : NodeW R) (k : ℕ) :
    valueW (substW f x) k = (valueW x k).map f := by
  simp only [valueW, substW, lookup_map_snd]
  cases x.2.2.1.lookup k <;> rfl

/-- **A substitution of the members keeps the letters.** -/
theorem lettersW_substW (f : AccTerm → AccTerm) {x : NodeW R} (h : LettersW X ws P x) :
    LettersW X ws P (substW f x) :=
  (lettersAt_congr x.1 0 fun k _ _ => by rw [valueW_substW, decoSelLetters_map]).mpr h

/-- The value of a tensor at a left word is the value of the left node. -/
theorem valueW_tensorW_lt (x y : NodeW R) {k : ℕ} (hk : k < wordCount x.1) :
    valueW (tensorW x y) k = valueW x k := by
  simp only [valueW, tensorW, List.lookup_append, lookup_shiftTurns_lt _ _ hk, Option.or_none]

/-- The value of a tensor at a right word is the shifted value of the right node. -/
theorem valueW_tensorW_add (x y : NodeW R) (hx : KeysOK x) (j : ℕ) :
    valueW (tensorW x y) (j + wordCount x.1) = (valueW y j).map (AccTerm.shift (CExpr.varKinds x.1).length) := by
  simp only [valueW, tensorW, List.lookup_append, lookup_shiftTurns_add,
    lookup_eq_none_of_keys hx.2 (Nat.le_add_left _ _), Option.none_or]
  cases y.2.2.1.lookup j <;> rfl

/-- **The tensor product of two states carrying their letters carries its letters.** -/
theorem lettersW_tensorW {x y : NodeW R} (hx : KeysOK x) (lx : LettersW X ws P x) (ly : LettersW X ws P y) :
    LettersW X ws P (tensorW x y) := by
  refine ⟨(lettersAt_congr x.1 0 fun k _ hk => ?_).mpr lx, ?_⟩
  · rw [valueW_tensorW_lt x y (by rw [← nWord_eq_wordCount]; omega)]
  · have h := (lettersAt_add (X := X) (ws := ws) (P := P) (valueW (tensorW x y)) y.1 0 (wordCount x.1)).mpr
      ((lettersAt_congr y.1 0 fun j _ _ => by rw [valueW_tensorW_add x y hx, decoSelLetters_map]).mpr ly)
    rw [Nat.zero_add] at h
    rw [Nat.zero_add, nWord_eq_wordCount]
    exact h

end Steps

/-! ## The word nodes created by the elimination -/

section New

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (addr : ℕ → ℕ)

/-- **The letters of the runs of a port are the letters of its word** (Lemma 14.34), at one member per segment. -/
def RunLettersAt (q : ℕ × Bool) : Prop :=
  ∀ ms : List AccTerm, ms.length = (segs q.1).length →
    decoSelLetters X.letterOf P (runSel segs q ms) = (portWordAt ws (portAt addr q)).map X.letterOf

/-- **The runs of the two ends of every port of a row carry the letters of their words** (Lemma 14.34). -/
def RunLettersRow (row : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ row, RunLettersAt X ws P segs addr q ∧ RunLettersAt X ws P segs addr (q.1, !q.2)

/-- **The cups read the word and its dual** (the read cups of the words, Lemma 14.23). -/
def CupLetters : Prop :=
  ∀ (w : Word) (e : OExpr R.signature [] ((w ++ WordNode.dualWord w).map X.letterOf)), X.cup w = some e →
    SymPlGH.Evaluation.Odd.Record.Expr.readLetters e = (w ++ WordNode.dualWord w).map X.letterOf

/-- **A cap reading slots reads the dual of its word and the word** (the read caps; a genuine cap of a rail word reads
no slot, Lemmas 14.23 and 14.37). -/
def CapLettersRead : Prop :=
  ∀ (w : Word) (e : OExpr R.signature ((WordNode.dualWord w ++ w).map X.letterOf) []), X.cap w = some e →
    readSlots e ≠ [] → SymPlGH.Evaluation.Odd.Record.Expr.readLetters e = (WordNode.dualWord w ++ w).map X.letterOf

/-- **The cap at a port reads the dual of its word and the word.** -/
def CapLetters (q : ℕ × Bool) : Prop :=
  ∀ e : OExpr R.signature ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) [],
    X.cap (portWordAt ws q) = some e →
      SymPlGH.Evaluation.Odd.Record.Expr.readLetters e = (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map
        X.letterOf

variable {X ws}

/-- **The cap at a port whose cap is read reads the dual of its word and the word**: it has two turn slots per letter,
so it reads slots unless the word is empty. -/
theorem capLetters_of_read (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hcapL : CapLettersRead X) {q : ℕ × Bool}
    (hq : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length) :
    CapLetters X ws q := by
  intro e he
  have hlen : (readSlots e).length = (portWordAt ws q).length + (portWordAt ws q).length := by
    have h : (turnCoords X letterCup ws (.cap q)).length =
        (portWordAt ws q).length + (portWordAt ws q).length := hq
    simpa only [turnCoords, he] using h
  by_cases hw : portWordAt ws q = []
  · have h0 : (readSlots e).length = 0 := by rw [hlen, hw]; rfl
    have h1 : SymPlGH.Evaluation.Odd.Record.Expr.readLetters e = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_readLetters, h0])
    rw [h1, hw]
    rfl
  · refine hcapL _ e he fun h => hw ?_
    have h0 : (portWordAt ws q).length + (portWordAt ws q).length = 0 := by rw [← hlen, h]; rfl
    exact List.eq_nil_of_length_eq_zero (by omega)

variable {P segs addr}

/-- The letters of a run pair are the letters of the cut word. -/
theorem letters_runPair {q : ℕ × Bool} (HL : RunLettersAt X ws P segs addr q ∧ RunLettersAt X ws P segs addr
    (q.1, !q.2)) (m0 m1 : List AccTerm)
    (h0 : m0.length = (segs q.1).length) (h1 : m1.length = (segs q.1).length) :
    decoSelLetters X.letterOf P (DecoSel.cat (runSel segs (q.1, !q.2) m0) (runSel segs q m1)) =
      (WordNode.dualWord (portWordAt ws (portAt addr q)) ++ portWordAt ws (portAt addr q)).map X.letterOf := by
  have hpw : portWordAt ws (portAt addr (q.1, !q.2)) = WordNode.dualWord (portWordAt ws (portAt addr q)) :=
    portWordAt_flip ws _ _
  simp only [decoSelLetters]
  rw [HL.2 m0 h0, HL.1 m1 h1, hpw, List.map_append]

/-- **The read cup of a rotation reads the moved runs of the two ends of the port.** -/
theorem lettersRead_cup (hcup : CupLetters X) (q : ℕ × Bool)
    (HL : RunLettersAt X ws P segs addr q ∧ RunLettersAt X ws P segs addr (q.1, !q.2)) {m0 m1 : List AccTerm}
    (h0 : m0.length = (segs q.1).length) (h1 : m1.length = (segs q.1).length) {G : Type} {σ : DecoSel R G}
    (hσ : decoSelLetters X.letterOf P σ =
      decoSelLetters X.letterOf P (DecoSel.cat (runSel segs (q.1, !q.2) m0) (runSel segs q m1))) :
    LettersRead X ws P (.cup ((portAt addr q).1, !(portAt addr q).2)) σ := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  rw [hσ, letters_runPair HL m0 m1 h0 h1, hcup _ e he]
  show _ = (portWordAt ws ((addr q.1), !q.2) ++ WordNode.dualWord (portWordAt ws ((addr q.1), !q.2))).map X.letterOf
  rw [portWord_cup_eq (ws := ws)]
  rfl

/-- **The read cap at a port whose cap reads its letters reads the runs of the two ends of the port.** -/
theorem lettersRead_cap (q : ℕ × Bool)
    (HL : RunLettersAt X ws P segs addr q ∧ RunLettersAt X ws P segs addr (q.1, !q.2))
    (hcap : CapLetters X ws (portAt addr q))
    {m0 m1 : List AccTerm} (h0 : m0.length = (segs q.1).length) (h1 : m1.length = (segs q.1).length) {G : Type}
    {σ : DecoSel R G}
    (hσ : decoSelLetters X.letterOf P σ =
      decoSelLetters X.letterOf P (DecoSel.cat (runSel segs (q.1, !q.2) m0) (runSel segs q m1))) :
    LettersRead X ws P (.cap (portAt addr q)) σ := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  rw [hσ, letters_runPair HL m0 m1 h0 h1, hcap e he]

end New

/-! ## The rotation and the cap -/

section RotCap

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram} (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **A rotation keeps the letters** (Section 14): the read cup reads the moved runs of the port at its two ends, the
identities read nothing, and the read cap reads the runs of the port, its cap reading its letters. -/
theorem lettersW_rotNodeW (hcup : CupLetters X) {p : ℕ × Bool}
    (HL : RunLettersAt X ws P segs addr p ∧ RunLettersAt X ws P segs addr (p.1, !p.2))
    {row : List (ℕ × Bool)} {x : NodeW R} (hcap : CapLetters X ws (portAt addr p))
    (hms : (x.2.1.headD []).length = (segs p.1).length) (kx : KeysOK x) (hx : LettersW X ws P x) :
    LettersW X ws P (rotNodeW segs e0 addr p row x) := by
  set O := nodeO (fun _ => (1 : R.Perms)) (fun _ => 1) (rotNodeW segs e0 addr p row x) with hO
  rw [lettersW_iff_nodeO (fun _ => (1 : R.Perms)) (fun _ => 1)] at hx ⊢
  have hhigh : ∀ k, wordCount x.1 + 2 ≤ k → k ≠ wordCount x.1 + 3 → O k = .lit [] := fun k h1 h2 =>
    nodeO_rot_high segs e0 addr _ _ p row x kx h1 h2
  have hid : ∀ (k : ℕ) (q : ℕ × Bool), O k = .lit [] → LettersRead X ws P (.identity q) (O k) := fun k q h =>
    lettersRead_identity q (by rw [h]; rfl)
  have hc : LettersReadAt X ws P (fun j => O (j + 2)) x.1 0 :=
    (lettersAt_congr x.1 0 fun k _ hk => by
      rw [hO, nodeO_rot_add segs e0 addr _ _ p row x (by rw [← nWord_eq_wordCount]; omega)]).mpr hx
  have hc' := (lettersAt_add O x.1 0 2).mpr hc
  rw [Nat.zero_add] at hc'
  have hir : LettersReadAt X ws P O (idRow e0 addr row) (wordCount x.1 + 4) :=
    lettersAt_idRow e0 addr row _ fun k hk => by rw [hhigh k (by omega) (by omega)]; rfl
  have hWl : ((x.2.1.headD []).map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a).length = (segs p.1).length := by
    rw [List.length_map, hms]
  have hcup_r : LettersRead X ws P (.cup ((portAt addr p).1, !(portAt addr p).2)) (O 0) :=
    lettersRead_cup hcup p HL (by rw [List.length_reverse]; exact hWl) hWl
      (by rw [hO, nodeO_rot_zero, decoSelLetters_map])
  have hcapR : LettersRead X ws P (.cap (portAt addr p)) (O (wordCount x.1 + 3)) :=
    lettersRead_cap p HL hcap (by rw [List.length_reverse]; exact hms) hms
      (by rw [hO, nodeO_rot_cap segs e0 addr _ _ p row x kx, decoSelLetters_map])
  show ShapesAt _ (rotNode e0 addr p row x.1) 0
  simp only [rotNode, rotateExpr, ShapesAt, nWord_eq_wordCount, wordCount, zero_add]
  refine ⟨⟨hcup_r, ⟨hid 1 _ (by rw [hO, nodeO_rot_one]), hc'⟩, hid _ _ (hhigh _ (by omega) (by omega))⟩,
    ⟨⟨?_, ?_⟩, hid _ _ (hhigh _ (by omega) (by omega))⟩⟩
  · rw [show 1 + (1 + wordCount x.1 + 1) = wordCount x.1 + 3 by omega]; exact hcapR
  · rw [show 1 + (1 + wordCount x.1 + 1) + 1 = wordCount x.1 + 4 by omega]; exact hir

/-- The value of a capped node at an inner word is the capped value. -/
theorem valueW_cap_lt (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R) {k : ℕ} (hk : k < wordCount x.1) :
    valueW (capNodeW segs e0 addr ent p' row x) k = (valueW x k).map (capF ent p' x) := by
  have hb : (k == wordCount x.1) = false := beq_false_of_ne (by omega)
  simp only [valueW, capNodeW, substW, List.lookup_append, lookup_map_snd, List.lookup, hb, Option.or_none]
  cases x.2.2.1.lookup k <;> rfl

/-- The value of a capped node at the new word is the cap of the run pair. -/
theorem valueW_cap_wc (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R) (hx : KeysOK x) :
    valueW (capNodeW segs e0 addr ent p' row x) (wordCount x.1) =
      (DecoSel.cat (runSel segs (p'.1, !p'.2) (x.2.1.headD [])) (runSel segs p' ((x.2.1.drop 1).headD []))).map
        (capF ent p' x) := by
  simp only [valueW, capNodeW, substW, List.lookup_append, lookup_map_snd,
    lookup_eq_none_of_keys hx.2 le_rfl, Option.map_none, Option.none_or, List.lookup, beq_self_eq_true,
    Option.getD_some]
  rfl

/-- The value of a capped node beyond its words is empty. -/
theorem valueW_cap_high (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R) (hx : KeysOK x) {k : ℕ}
    (hk : wordCount x.1 < k) : valueW (capNodeW segs e0 addr ent p' row x) k = .lit [] := by
  have hb : (k == wordCount x.1) = false := beq_false_of_ne (by omega)
  simp only [valueW, capNodeW, substW, List.lookup_append, lookup_map_snd,
    lookup_eq_none_of_keys hx.2 (by omega : wordCount x.1 ≤ k), Option.map_none, Option.none_or, List.lookup, hb]
  rfl

/-- **A cap keeps the letters** (Lemma 14.23, the cap of the two ends of a ribbon): the members are substituted, the
read cap reads the runs of the two ends, and the identities read nothing. -/
theorem lettersW_capNodeW {p' : ℕ × Bool}
    (HL : RunLettersAt X ws P segs addr p' ∧ RunLettersAt X ws P segs addr (p'.1, !p'.2)) {row : List (ℕ × Bool)}
    {x : NodeW R}
    (hcap : CapLetters X ws (portAt addr p')) (h0 : (x.2.1.headD []).length = (segs p'.1).length)
    (h1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length) (kx : KeysOK x) (hx : LettersW X ws P x) :
    LettersW X ws P (capNodeW segs e0 addr ent p' row x) := by
  have hc : LettersReadAt X ws P (valueW (capNodeW segs e0 addr ent p' row x)) x.1 0 :=
    (lettersAt_congr x.1 0 fun k _ hk => by
      rw [valueW_cap_lt segs e0 addr ent p' row x (by rw [← nWord_eq_wordCount]; omega),
        decoSelLetters_map]).mpr hx
  have hcapR : LettersRead X ws P (.cap (portAt addr p'))
      (valueW (capNodeW segs e0 addr ent p' row x) (wordCount x.1)) :=
    lettersRead_cap p' HL hcap h0 h1 (by rw [valueW_cap_wc segs e0 addr ent p' row x kx, decoSelLetters_map])
  have hir : LettersReadAt X ws P (valueW (capNodeW segs e0 addr ent p' row x)) (idRow e0 addr row)
      (wordCount x.1 + 1) :=
    lettersAt_idRow e0 addr row _ fun k hk => by rw [valueW_cap_high segs e0 addr ent p' row x kx (by omega)]; rfl
  show ShapesAt _ (capNode e0 addr p' row x.1) 0
  simp only [capNode, ShapesAt, nWord_eq_wordCount, wordCount, zero_add]
  exact ⟨hc, hcapR, hir⟩

end RotCap

/-! ## The letters along the elimination -/

section Chain

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))

/-- **An instrumented state carries its letters** with the row `row`: one list of runs per port, distinct keys, and the
oracle values carrying the letters read by the word nodes. -/
def ElimLetters (row : List (ℕ × Bool)) (x : NodeW R) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ KeysOK x ∧ LettersW X ws P x

variable {X ws P segs} (e0 : ℕ) {addr : ℕ → ℕ} (ent : ℕ × Bool → List Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The rotation keeps the letters.** -/
theorem lettersOK_rotNodeW (hcup : CupLetters X) {p : ℕ × Bool}
    (HL : RunLettersAt X ws P segs addr p ∧ RunLettersAt X ws P segs addr (p.1, !p.2))
    {row : List (ℕ × Bool)} {x : NodeW R} (hcap : CapLetters X ws (portAt addr p))
    (hx : ElimLetters X ws P segs (p :: row) x) :
    ElimLetters X ws P segs (row ++ [p]) (rotNodeW segs e0 addr p row x) := by
  obtain ⟨lx, kx, Fx⟩ := hx
  obtain ⟨ms, rest, hms, hrest, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  have hms : ms.length = (segs p.1).length := hms
  have hhead : x.2.1.headD [] = ms := by rw [hxm]; rfl
  have htail : x.2.1.tail = rest := by rw [hxm]; rfl
  refine ⟨?_, keysOK_rotNodeW segs e0 addr p row x kx,
    lettersW_rotNodeW segs e0 addr hcup HL hcap (by rw [hhead, hms]) kx Fx⟩
  show List.Forall₂ _ (row ++ [p]) (x.2.1.tail ++ [(x.2.1.headD []).map _])
  rw [hhead, htail]
  exact forall₂_append' hrest (.cons (by simp [hms]) .nil)

/-- **The cap keeps the letters.** -/
theorem lettersOK_capNodeW {p' : ℕ × Bool}
    (HL : RunLettersAt X ws P segs addr p' ∧ RunLettersAt X ws P segs addr (p'.1, !p'.2)) {row : List (ℕ × Bool)}
    {x : NodeW R} (hcap : CapLetters X ws (portAt addr p'))
    (hx : ElimLetters X ws P segs ((p'.1, !p'.2) :: p' :: row) x) :
    ElimLetters X ws P segs row (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨lx, kx, Fx⟩ := hx
  obtain ⟨ms0, t, hm0, ht, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  obtain ⟨ms1, rest, hm1, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp ht
  have hm0 : ms0.length = (segs p'.1).length := hm0
  have hm1 : ms1.length = (segs p'.1).length := hm1
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  refine ⟨?_, keysOK_capNodeW segs e0 addr ent p' row x kx,
    lettersW_capNodeW segs e0 addr ent HL hcap (by rw [h0, hm0]) (by rw [h1, hm1]) kx Fx⟩
  show List.Forall₂ _ row ((x.2.1.drop 2).map (List.map _))
  rw [hxm]
  exact forall₂_map_runs segs _ hrest

/-- **The tensor product keeps the letters.** -/
theorem lettersOK_tensorW {rowx rowy : List (ℕ × Bool)} {x y : NodeW R} (hx : ElimLetters X ws P segs rowx x)
    (hy : ElimLetters X ws P segs rowy y) : ElimLetters X ws P segs (rowx ++ rowy) (tensorW x y) :=
  ⟨forall₂_append' hx.1 (forall₂_map_runs segs _ hy.1), keysOK_tensorW x y hx.2.1 hy.2.1,
    lettersW_tensorW hx.2.1 hx.2.2 hy.2.2⟩

/-- **A substitution of the members keeps the letters.** -/
theorem lettersOK_substW (f : AccTerm → AccTerm) {row : List (ℕ × Bool)} {x : NodeW R}
    (hx : ElimLetters X ws P segs row x) : ElimLetters X ws P segs row (substW f x) :=
  ⟨forall₂_map_runs segs _ hx.1, keysOK_substW f hx.2.1, lettersW_substW f hx.2.2⟩

/-- The run letters of the rows are kept by the rotations. -/
theorem runLettersRow_rotKW (k : ℕ) (s : List (ℕ × Bool) × NodeW R) (h : RunLettersRow X ws P segs addr s.1) :
    RunLettersRow X ws P segs addr (rotKW segs e0 addr k s).1 := fun q hq =>
  h q (List.mem_rotate.mp (by rwa [rotKW_fst] at hq))

/-- The ports of a fusion keep the run letters of the ports of its two nodes. -/
theorem runLettersRow_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R}
    (hx : RunLettersRow X ws P segs addr x.1) (hy : RunLettersRow X ws P segs addr y.1) :
    RunLettersRow X ws P segs addr (fuseNodesW segs e0 addr ent e b x y).1 := fun q hq => by
  simp only [fuseNodesW, rotKW_fst] at hq
  rcases List.mem_append.mp (List.mem_rotate.mp (List.mem_of_mem_drop hq)) with h | h
  · exact hx q (List.mem_rotate.mp h)
  · exact hy q (List.mem_rotate.mp h)

/-- The ports of the cap of a loop keep the run letters of the ports of its node. -/
theorem runLettersRow_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R}
    (hx : RunLettersRow X ws P segs addr x.1) :
    RunLettersRow X ws P segs addr (capLoopW segs e0 addr ent e b x).1 := fun q hq => by
  simp only [capLoopW, rotKW_fst] at hq
  exact hx q (List.mem_rotate.mp (List.mem_of_mem_drop hq))

/-- **The run letters of the rows are kept along a step of the elimination.** -/
theorem runLettersRow_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R))
    (h : ∀ n ∈ nodes, RunLettersRow X ws P segs addr n.1) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, RunLettersRow X ws P segs addr n.1 := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · dsimp only
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · dsimp only
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact runLettersRow_capLoopW e0 ent p.1 p.2 (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · dsimp only
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact runLettersRow_fuseNodesW e0 ent p.1 p.2 (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

variable (hcapL : CapLettersRead X)
include hcapL

/-- **The rotations keep the letters.** -/
theorem lettersOK_rotKW (hcup : CupLetters X) :
    ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), CapsRead X ws letterCup addr s.1 →
      RunLettersRow X ws P segs addr s.1 → ElimLetters X ws P segs s.1 s.2 →
      ElimLetters X ws P segs (rotKW segs e0 addr k s).1 (rotKW segs e0 addr k s).2
  | 0, _, _, _, h => h
  | _ + 1, ([], _), _, _, h => h
  | k + 1, (p :: row, c), hc, hr, h =>
      lettersOK_rotKW hcup k (row ++ [p], rotNodeW segs e0 addr p row c) (capsRead_rotKW 1 (p :: row, c) hc)
        (runLettersRow_rotKW e0 1 (p :: row, c) hr)
        (lettersOK_rotNodeW e0 hcup (hr p List.mem_cons_self)
          (capLetters_of_read letterCup hcapL (hc p List.mem_cons_self)) h)

/-- **The fusion keeps the letters.** -/
theorem lettersOK_fuseNodesW (hcup : CupLetters X) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (cx : CapsRead X ws letterCup addr x.1) (cy : CapsRead X ws letterCup addr y.1)
    (rx : RunLettersRow X ws P segs addr x.1) (ry : RunLettersRow X ws P segs addr y.1)
    (hx : ElimLetters X ws P segs x.1 x.2) (hy : ElimLetters X ws P segs y.1 y.2) :
    ElimLetters X ws P segs (fuseNodesW segs e0 addr ent e b x y).1 (fuseNodesW segs e0 addr ent e b x y).2 := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
  have ix' := lettersOK_rotKW e0 letterCup hcapL hcup (x.1.idxOf (e,b) + 1) x cx rx hx
  have iy' := lettersOK_rotKW e0 letterCup hcapL hcup (y.1.idxOf (e,!b)) y cy ry hy
  have cxy : CapsRead X ws letterCup addr (x'.1 ++ y'.1) := fun q hq =>
    (List.mem_append.mp hq).elim (capsRead_rotKW _ x cx q) (capsRead_rotKW _ y cy q)
  have rxy : RunLettersRow X ws P segs addr (x'.1 ++ y'.1) := fun q hq =>
    (List.mem_append.mp hq).elim (runLettersRow_rotKW e0 _ x rx q) (runLettersRow_rotKW e0 _ y ry q)
  have it := lettersOK_rotKW e0 letterCup hcapL hcup (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) cxy rxy
    (lettersOK_tensorW ix' iy')
  have hrow : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row hex hey, Bool.not_not]
    rfl
  have hmem : (e, !b) ∈ t.1 := by rw [hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hcap := capsRead_rotKW (segs := segs) (e0 := e0) (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) cxy
    (e, !b) (by rw [← ht]; exact hmem)
  have hrun := runLettersRow_rotKW e0 (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) rxy (e, !b)
    (by rw [← ht]; exact hmem)
  rw [hrow] at it
  exact lettersOK_capNodeW e0 ent hrun (capLetters_of_read letterCup hcapL hcap) it

/-- **The cap of a loop keeps the letters.** -/
theorem lettersOK_capLoopW (hcup : CupLetters X) (e : ℕ) (b : Bool)
    {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (cx : CapsRead X ws letterCup addr x.1)
    (rx : RunLettersRow X ws P segs addr x.1) (hx : ElimLetters X ws P segs x.1 x.2) :
    ElimLetters X ws P segs (capLoopW segs e0 addr ent e b x).1 (capLoopW segs e0 addr ent e b x).2 := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e, b)) x with hx'
  have ix' := lettersOK_rotKW e0 letterCup hcapL hcup (x.1.idxOf (e, b)) x cx rx hx
  have hrow : x'.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: x'.1.drop 2 := by
    rw [hx', rotKW_fst, hadj, Bool.not_not]
    rfl
  have hmem : (e, !b) ∈ x'.1 := by rw [hrow]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hcap := capsRead_rotKW (segs := segs) (e0 := e0) (x.1.idxOf (e, b)) x cx (e, !b)
    (by rw [← hx']; exact hmem)
  have hrun := runLettersRow_rotKW e0 (x.1.idxOf (e, b)) x rx (e, !b) (by rw [← hx']; exact hmem)
  rw [hrow] at ix'
  exact lettersOK_capNodeW e0 ent hrun (capLetters_of_read letterCup hcapL hcap) ix'

/-- **One step of the elimination keeps the letters of every state.** -/
theorem lettersOK_elimStepW (hcup : CupLetters X)
    (nodes : List (List (ℕ × Bool) × NodeW R)) (hcr : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1)
    (hrr : ∀ n ∈ nodes, RunLettersRow X ws P segs addr n.1)
    (h : ∀ n ∈ nodes, ElimLetters X ws P segs n.1 n.2) :
    ∀ n ∈ elimStepW segs e0 addr ent nodes, ElimLetters X ws P segs n.1 n.2 := by
  unfold elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · dsimp only
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · dsimp only
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact lettersOK_capLoopW e0 ent letterCup hcapL hcup p.1 p.2 hR'
          (hcr x (perm.symm.subset List.mem_cons_self)) (hrr x (perm.symm.subset List.mem_cons_self))
          (h x (perm.symm.subset List.mem_cons_self))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · dsimp only
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact lettersOK_fuseNodesW e0 ent letterCup hcapL hcup p.1 p.2 hp hq
        (hcr x (perm.symm.subset List.mem_cons_self))
        (hcr y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hrr x (perm.symm.subset List.mem_cons_self))
        (hrr y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
        (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- **The elimination keeps the letters of every state.** -/
theorem lettersOK_eliminateW (hcup : CupLetters X) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)), (∀ n ∈ nodes, CapsRead X ws letterCup addr n.1) →
      (∀ n ∈ nodes, RunLettersRow X ws P segs addr n.1) → (∀ n ∈ nodes, ElimLetters X ws P segs n.1 n.2) →
      ∀ n ∈ eliminateW segs e0 addr ent k nodes, ElimLetters X ws P segs n.1 n.2
  | 0, _, _, _, h => h
  | k + 1, nodes, hc, hr, h =>
      lettersOK_eliminateW hcup k _ (capsRead_elimStepW nodes hc) (runLettersRow_elimStepW e0 ent nodes hr)
        (lettersOK_elimStepW e0 ent letterCup hcapL hcup nodes hc hr h)

omit hcapL in
/-- **The closure of states carrying their letters carries its letters**, with the concatenated rows. -/
theorem lettersOK_closeNodesW :
    ∀ nodes : List (List (ℕ × Bool) × NodeW R), (∀ n ∈ nodes, ElimLetters X ws P segs n.1 n.2) →
      ElimLetters X ws P segs (nodes.flatMap Prod.fst) (closeNodesW e0 nodes)
  | [], _ => ⟨.nil, ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩,
      lettersRead_identity _ (by rfl)⟩
  | x :: rest, h => by
      have := lettersOK_tensorW (h x List.mem_cons_self)
        (lettersOK_closeNodesW rest fun n hn => h n (List.mem_cons_of_mem _ hn))
      simpa only [List.flatMap_cons, closeNodesW] using this

/-- **The compiled state carries its letters**: the closure of the eliminated nodes, from the letters of the nodes,
the cups and the caps, and the read caps and the run letters at the ports of the nodes. -/
theorem lettersOK_final (hcup : CupLetters X) (k : ℕ)
    (nodes : List (List (ℕ × Bool) × NodeW R)) (hc : ∀ n ∈ nodes, CapsRead X ws letterCup addr n.1)
    (hr : ∀ n ∈ nodes, RunLettersRow X ws P segs addr n.1) (h : ∀ n ∈ nodes, ElimLetters X ws P segs n.1 n.2) :
    ElimLetters X ws P segs ((eliminateW segs e0 addr ent k nodes).flatMap Prod.fst)
      (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)) :=
  lettersOK_closeNodesW e0 _ (lettersOK_eliminateW e0 ent letterCup hcapL hcup k nodes hc hr h)

end Chain

/-! ## The compiled expression of a state -/

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The nodes of a state carry their letters** when each node does, with its frames local. -/
theorem stateNodesW_letters (p : MacroState)
    (hnodes : ∀ v ∈ p.1.2.2, ElimLetters X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p)
      v.2 (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)) :
    ∀ n ∈ stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p,
      ElimLetters X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p) n.1 n.2 := by
  intro n hn
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
  exact lettersOK_substW (AccTerm.shiftFrame b) (hnodes v hv)

/-- **The runs at the ports of the nodes of a state carry their letters** when those at the ports of its ribbons do. -/
theorem stateNodesW_runLetters (p : MacroState)
    (HL : RunLettersRow X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p) (addrOf p)
      (p.1.2.2.flatMap (·.2))) :
    ∀ n ∈ stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p,
      RunLettersRow X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p) (addrOf p) n.1 := by
  intro n hn q hq
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
  exact HL q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)

/-- **The oracle values of the compiled expression of a state carry the letters read by its word nodes**
(Lemmas 14.34 and 14.37): from the letters of its nodes, the read cups and caps of the expansion,
and the read caps and the run
letters at the ports of its ribbons. -/
theorem finalW_letters (p : MacroState)
    (HL : RunLettersRow X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p) (addrOf p)
      (p.1.2.2.flatMap (·.2)))
    (hcup : CupLetters X) (hcapL : CapLettersRead X)
    (capN : CapsRead X (compressWords progOf addrOf p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ v ∈ p.1.2.2, ElimLetters X (compressWords progOf addrOf p) (compressDeco progOf addrOf p) (segsOf p)
      v.2 (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)) :
    LettersW X (compressWords progOf addrOf p) (compressDeco progOf addrOf p)
      (finalW X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) :=
  (lettersOK_final (progOf p).length (entOf p) letterCup hcapL hcup p.1.ribbonNames.length _
    (stateNodesW_capsRead X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried letterCup p capN)
    (stateNodesW_runLetters X NT T progOf addrOf raOf capOf segsOf nodePorts nodeTurns nodeCarried p HL)
    (stateNodesW_letters X NT T progOf addrOf raOf capOf segsOf nodePorts nodeTurns nodeCarried p hnodes)).2.2

end Final

end SymPlGH.Record.Direct
