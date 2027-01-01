module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingDen
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns

/-!
# The turn slots of the private reading at the ordinary word nodes (Section 14.10, Lemma 14.47; Lemma 14.37)

At a word node of the evaluation expression that is a word node of `D⁺` (an ordinary node, read by the site map), the
oracle table of the evaluation expression (`privTurnAt`) has the shape of the oracle table of `D⁺` (`wordTurnAt`):
references in the same orientations under the members of the two offsets, to nodes whose words are the public words
with their labels read by `fl` (`privTurnAt_shape`): the leaf of its own of the node, or the node of its port. Where
`fl` translates every label to the label of the private copy of its variable, the two references read the same
letters from the same starts (`SelShape`, then `selPairAt_of_shape` and `untypeSel_den_pairAt`): the private turn
slots of the node are its public turn slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-! ## Terms of the same shape -/

/-- **Two terms of the same shape**: equal explicit words, references in the same orientation related by `Rj` (their
nodes and members), concatenations of terms of the same shape. -/
inductive SelShape (Rj : ℕ → ℕ → ℕ → ℕ → Prop) : DecoSel R₀ ℕ → DecoSel R₀ ℕ → Prop
  | lit (s : SelWord R₀) : SelShape Rj (.lit s) (.lit s)
  | ref {j' m' j m : ℕ} (b : Bool) (h : Rj j' m' j m) : SelShape Rj (.ref j' m' b) (.ref j m b)
  | cat {x' x y' y : DecoSel R₀ ℕ} : SelShape Rj x' x → SelShape Rj y' y → SelShape Rj (.cat x' y') (.cat x y)

theorem selShape_catAll {Rj : ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {xs' xs : List (DecoSel R₀ ℕ)}, List.Forall₂ (SelShape Rj) xs' xs →
      SelShape Rj (DecoSel.catAll xs') (DecoSel.catAll xs)
  | [], [], .nil => .lit []
  | _ :: _, _ :: _, .cons h hs => .cat h (selShape_catAll hs)

/-- **Terms of the same shape are read alike** from every lift, when the related references agree there. -/
theorem selPairAt_of_shape {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (lo : Letter → Fin R₀.letters) (P : DecoProgram) {Rj : ℕ → ℕ → ℕ → ℕ → Prop}
    (RefOK : ℕ → ℕ → ℕ → ℕ → Bool → H → Prop) (h : ∀ j' m' j m b l, Rj j' m' j m → RefOK j' m' j m b l) :
    ∀ {σ' σ : DecoSel R₀ ℕ}, SelShape Rj σ' σ → ∀ l, SelPairAt T lo RefOK P σ' σ l
  | _, _, .lit s, _ => rfl
  | _, _, .ref b hr, l => ⟨rfl, h _ _ _ _ b l hr⟩
  | _, _, .cat hx hy, l => ⟨selPairAt_of_shape T lo P RefOK h hx l, selPairAt_of_shape T lo P RefOK h hy _⟩

/-! ## The oracle tables at an ordinary word node -/

set_option quotPrecheck false in
/-- The label of a decorated letter read by `fl`. -/
local notation "𝐫𝐥 " fl => fun t : DecoLetter => (t.1, fl t.2.1, t.2.2)

theorem decoWordAt_relabel {P P' : DecoProgram} {j j' : ℕ} (fl : ℕ × ℕ → ℕ × ℕ)
    (h : P'.word j' = (P.word j).map (𝐫𝐥 fl)) (b : Bool) :
    decoWordAt P' j' b = (decoWordAt P j b).map (𝐫𝐥 fl) := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, h, List.map_reverse, List.map_map]
    rfl
  · simp only [decoWordAt, ↓reduceIte, h]

theorem segNode_append (ws more : WordProgram) (base base' off off' : ℕ) {q : ℕ × Bool} (hq : q.1 < ws.length) :
    (segNode (ws ++ more) base' off' q = base' + off' ∧ segNode ws base off q = base + off) ∨
      (segNode (ws ++ more) base' off' q = q.1 ∧ segNode ws base off q = q.1) := by
  have hl : isLitNode (ws ++ more) q.1 = isLitNode ws q.1 := by
    unfold isLitNode
    rw [List.getD_append _ _ _ _ hq]
  have hw : (ws ++ more).word q.1 = ws.word q.1 := WordProgram.word_append ws more hq
  unfold segNode
  rw [hl, hw]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem wordExtraLetter_append (ws more : WordProgram) {N : CExpr R₀.signature}
    (hN : (∀ q, N = .cup q → q.1 < ws.length) ∧ (∀ q, N = .cap q → q.1 < ws.length) ∧
      ∀ l s t, N = .table l s t → t.1 < ws.length) :
    wordExtraLetter (ws ++ more) N = wordExtraLetter ws N := by
  obtain ⟨h1, h2, h3⟩ := hN
  cases N with
  | cup q => simp only [wordExtraLetter]; rw [portWordAt_append ws more (q := (q.1, false)) (h1 q rfl)]
  | cap q => simp only [wordExtraLetter]; rw [portWordAt_append ws more (q := (q.1, false)) (h2 q rfl)]
  | table l s t => simp only [wordExtraLetter]; rw [portWordAt_append ws more (h3 l s t rfl)]
  | _ => rfl

theorem word_extra_at (Pd : DecoProgram) (ws : WordProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) :
    (Pd ++ wordExtras ws lab c).word (Pd.length + e.1) = [(wordExtraLetter ws e.2.2, lab e, [])] := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom c he
  have h : (Pd ++ wordExtras ws lab c)[Pd.length + e.1]? = some (.letter (wordExtraLetter ws e.2.2, lab e)) := by
    rw [List.getElem?_append_right (by omega), show Pd.length + e.1 - Pd.length = e.1 by omega]
    unfold wordExtras
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
    rfl
  exact word_letter_at _ _ _ h

/-- **The oracle table of the evaluation expression at an ordinary word node has the shape of the oracle table of
`D⁺`**: at a word node `N` of `D⁺` at the offset `e.1`, also a word node of the evaluation expression at the offset
`e'.1` (its program `ws` followed by the words `more`, its decorated prefix `Pd'` reading the words of the decorated
prefix `Pd` with their labels read by `fl`, the label of its leaf of its own the label of the public one read by `fl`),
every reference of the private table reads the public word of the related reference with its labels read by `fl`,
under the member of its offset; when the ports of `N` are in `ws`, every table of `N` is a transport, and no cap of `N`
is on a rail word. -/
theorem privTurnAt_shape (ws more : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool)
    (cb : ℕ → ℕ) (Pd Pd' : DecoProgram) (hPd : Pd.length = ws.length)
    (hPd' : Pd'.length = (ws ++ more).length) (fl : ℕ × ℕ → ℕ × ℕ)
    (hw : ∀ j < ws.length, Pd'.word j = (Pd.word j).map (𝐫𝐥 fl))
    (lab lab' : NodeLab R₀) (c c' : CExpr R₀.signature) {e e' : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) (he' : e' ∈ wordNodesFrom c' 0 0) (hN : e'.2.2 = e.2.2)
    (hlab : lab' e' = fl (lab e))
    (hports : (∀ q, e.2.2 = .cup q → q.1 < ws.length) ∧ (∀ q, e.2.2 = .cap q → q.1 < ws.length) ∧
      ∀ l s t, e.2.2 = .table l s t → t.1 < ws.length)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = trL)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (ws ++ more) q) = false) :
    SelShape (fun j' m' j m => (Pd' ++ wordExtras (ws ++ more) lab' c').word j' =
        ((Pd ++ wordExtras ws lab c).word j).map (𝐫𝐥 fl) ∧ m' = e'.1 ∧ m = e.1)
      (privTurnAt (ws ++ more) rail trL slL dlL cb Pd'.length e'.1 e'.2.2)
      (wordTurnAt ws trL Pd.length e.1 e.2.2) := by
  -- the leaf of its own
  have hleaf : (Pd' ++ wordExtras (ws ++ more) lab' c').word (Pd'.length + e'.1) =
      ((Pd ++ wordExtras ws lab c).word (Pd.length + e.1)).map (𝐫𝐥 fl) := by
    rw [word_extra_at Pd' (ws ++ more) lab' c' he', word_extra_at Pd ws lab c he, hN,
      wordExtraLetter_append ws more hports, hlab]
    rfl
  -- the node of a port
  have hport : ∀ n, n < ws.length → (Pd' ++ wordExtras (ws ++ more) lab' c').word n =
      ((Pd ++ wordExtras ws lab c).word n).map (𝐫𝐥 fl) := by
    intro n hn
    rw [DecoProgram.word_append Pd' _ (by rw [hPd']; simp; omega), DecoProgram.word_append Pd _ (by omega), hw n hn]
  have hseg : ∀ q : ℕ × Bool, q.1 < ws.length →
      (Pd' ++ wordExtras (ws ++ more) lab' c').word (segNode (ws ++ more) Pd'.length e'.1 q) =
        ((Pd ++ wordExtras ws lab c).word (segNode ws Pd.length e.1 q)).map (𝐫𝐥 fl) := by
    intro q hq
    rcases segNode_append ws more Pd.length Pd'.length e.1 e'.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hleaf
    · rw [h1, h2]; exact hport q.1 hq
  rw [hN]
  obtain ⟨h1, h2, -⟩ := hports
  cases hc : e.2.2 with
  | cup q =>
      have hq := h1 q hc
      simp only [privTurnAt, wordTurnAt, cupSegs, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append]
      exact selShape_catAll (.cons (.ref _ ⟨hseg q hq, rfl, rfl⟩) (.cons (.ref _ ⟨hseg q hq, rfl, rfl⟩) .nil))
  | cap q =>
      have hq := h2 q hc
      simp only [privTurnAt, hrail q hc, Bool.false_eq_true, ↓reduceIte, wordTurnAt, cupSegs, List.map_cons,
        List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      exact selShape_catAll (.cons (.ref _ ⟨hseg q hq, rfl, rfl⟩) (.cons (.ref _ ⟨hseg q hq, rfl, rfl⟩) .nil))
  | table l s t =>
      have hl := hT l s t hc
      subst hl
      simp only [privTurnAt, wordTurnAt, ↓reduceIte]
      exact .ref true ⟨hleaf, rfl, rfl⟩
  | occ _ => exact .lit []
  | read _ => exact .lit []
  | select _ => exact .lit []
  | identity _ => exact .lit []
  | comp _ _ => exact .lit []
  | tensor _ _ => exact .lit []

end SymPlGH.Paper.Section14Record
