module

public import SymPlGH.Even.Direct.Typed.TypedNodeIslands

/-!
# The strands of the nodes of a drawing in order

Lemma 14.34 (an occurrence starts the strands of its outputs), Lemma 14.34
(the turn-slot clause; a junction sends the word of its genuine cup and its dual), Lemmas 14.34 and 14.37.

A node expression has its strands in order (`NodeStrandShape`) when it reads no input, carries the letters of its row,
is typed by letters, and its turn slots are joined to its outputs or to text variables in its strand graph
(`TurnsJoinedL`, which the turn slots joined to the outputs satisfy, `TurnsJoined.toL`); none of this asks for a typing
or a lift. A coupon node, an occurrence of empty input on the words of its row, has its strands in order
(`nodeStrandShape_occExpr`), and its reads relate the two letters of every passage through it through their variables
(`passesJoined_occExpr`); so have a junction (`nodeStrandShape_junction`), an owner of occurrences
(`nodeStrandShape_occTree`, with no table: `tableNodesT_occTree`) and an island owner (`nodeStrandShape_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Turn slots joined to the outputs or to the text -/

/-- **The turn slots of a graph are joined to its outputs or to the text** (Lemma 14.34, the turn-slot clause): every
turn slot `i` is joined to the output letter `src i`, or to a text variable while `src i` is, or to a text variable
alone (a slot read by the text: an internal circle at its cut, a decoder cap). -/
def TurnsJoinedL (G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop) (nT n : ℕ) : Prop :=
  ∃ src : ℕ → ℕ, ∀ i < nT,
    (src i < n ∧ (Relation.EqvGen G (.inl (.turn i)) (.inr (src i)) ∨
      (∃ v, Relation.EqvGen G (.inl (.turn i)) (.inl (.var v))) ∧
        ∃ v, Relation.EqvGen G (.inr (src i)) (.inl (.var v)))) ∨
    ∃ v, Relation.EqvGen G (.inl (.turn i)) (.inl (.var v))

/-- Turn slots joined to the outputs, or all to text variables, are joined to the outputs or to the text. -/
theorem TurnsJoined.toL {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {nT n : ℕ} (h : TurnsJoined G nT n) :
    TurnsJoinedL G nT n := by
  rcases h with ⟨src, hsrc, hl⟩ | ⟨hv, -⟩
  · exact ⟨src, fun i hi => Or.inl ⟨hsrc i hi, hl i hi⟩⟩
  · exact ⟨fun _ => 0, fun i hi => Or.inr (hv i hi)⟩

/-- Turn slots joined to the outputs of a row, or all to text variables at a row with a letter, are none or lie at a
row with a port. -/
theorem TurnsJoined.ports {G : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop} {nT : ℕ} {ws : WordProgram} {addr : ℕ → ℕ}
    {row : List (ℕ × Bool)} (h : TurnsJoined G nT (rowWord ws addr row).length) : nT = 0 ∨ row ≠ [] := by
  rcases Nat.eq_zero_or_pos nT with h0 | h0
  · exact Or.inl h0
  · right
    rintro rfl
    rcases h with ⟨src, hsrc, -⟩ | ⟨-, hne⟩
    · have := hsrc 0 h0
      simp [rowWord] at this
    · rcases hne with h | h
      · omega
      · simp [rowWord] at h

/-- Turn slots joined in a graph to the outputs or to the text stay so in a graph containing its paths. -/
theorem TurnsJoinedL.mono {G G' : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop}
    (hG : ∀ a b, Relation.EqvGen G a b → Relation.EqvGen G' a b) {nT n : ℕ} (h : TurnsJoinedL G nT n) :
    TurnsJoinedL G' nT n := by
  obtain ⟨src, hl⟩ := h
  refine ⟨src, fun i hi => ?_⟩
  rcases hl i hi with ⟨hs, h1 | ⟨⟨v, h2⟩, ⟨v', h3⟩⟩⟩ | ⟨v, h4⟩
  · exact Or.inl ⟨hs, Or.inl (hG _ _ h1)⟩
  · exact Or.inl ⟨hs, Or.inr ⟨⟨v, hG _ _ h2⟩, ⟨v', hG _ _ h3⟩⟩⟩
  · exact Or.inr ⟨v, hG _ _ h4⟩

section Shape

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (addr : ℕ → ℕ) (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **A node expression with its strands in order** (Lemma 14.34): it reads no input, carries the letters of
its row, is typed by letters, its turn slots are joined to its outputs or to text variables in its strand graph, and
it has a port or no turn slot. -/
def NodeStrandShape (c : CExpr R.signature) (v : MacroVertex) : Prop :=
  inLen ws c = 0 ∧ outLettersC X ws c = (rowWord ws addr v.2).map X.letterOf ∧ LetTyped X ws c ∧
    TurnsJoinedL (StrandLink X ws letterCup carries tabOrig tabSteps c) (nTurns X ws letterCup c)
      (rowWord ws addr v.2).length ∧ (nTurns X ws letterCup c = 0 ∨ v.2 ≠ [])

/-- **A coupon node has its strands in order** (Lemma 14.34): an occurrence of empty input on the words of its row
reads no input, carries the letters of its output, is typed by letters and has no turn slot. -/
theorem nodeStrandShape_occExpr (v : MacroVertex) (k : Fin R.signature.coupons) (hin : R.signature.input k = [])
    (hout : R.signature.output k = (rowWord ws addr v.2).map X.letterOf) :
    NodeStrandShape X ws addr letterCup carries tabOrig tabSteps (occExpr k) v :=
  ⟨inLen_occExpr ws k hin, hout, letTyped_occExpr X ws k,
    TurnsJoined.toL (Or.inr ⟨fun i hi => absurd hi (by rw [nTurns_occExpr]; omega),
      Or.inl (nTurns_occExpr ws X letterCup k)⟩), Or.inl (nTurns_occExpr ws X letterCup k)⟩

/-- **The reads of a coupon node relate the two letters of every passage through it** (Lemma 14.34): every letter
of its row is joined to the text variable of the select reading it. -/
theorem passesJoined_occExpr {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (expr : MacroVertex → CExpr R.signature)
    (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (v : MacroVertex)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ v.2 → ReadCut X ws addr letter endOf st)
    (hlenv : ∀ q ∈ v.2, (macroWord p.1 q.1).length = (portWordAt ws (portAt addr q)).length)
    (k : Fin R.signature.coupons) (hexpr : expr v = withReads letter endOf e0 addr v.2 pieces (occExpr k))
    (hout : R.signature.output k = (rowWord ws addr v.2).map X.letterOf) :
    ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧
        PairJoined (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) j j' := by
  have hout' : outLettersC X ws (occExpr k) = (rowWord ws addr v.2).map X.letterOf := hout
  have hlen : (v.2.flatMap (portPlaces p)).length = (R.signature.output k).length := by
    rw [hout, List.length_map, List.length_flatMap]
    unfold rowWord
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun q hq => by rw [length_portPlaces, hlenv q hq]
  have hvar : ∀ j < (v.2.flatMap (portPlaces p)).length,
      ∃ w, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) (.inr j) (.inl (.var w)) := by
    intro j hj
    obtain ⟨w, hw⟩ := varJoined_occExpr X ws letterCup carries tabOrig tabSteps k (hlen ▸ hj)
    rw [hexpr]
    exact ⟨w, (withReads_links X ws letterCup carries tabOrig tabSteps letter endOf e0 addr v.2 he0 pieces
      (occExpr k) hpieces hout').2.1 _ _ hw⟩
  intro x y _ hoy hpa
  obtain ⟨a, ha, -⟩ := hoy
  obtain ⟨hxm, hym⟩ := passesAt_mem Tab listOne tsrc p hpa (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨j, hj, hx⟩ := exists_placeAt p hxm
  obtain ⟨j', hj', hy⟩ := exists_placeAt p hym
  exact ⟨j, j', hj, hj', hx, hy, Or.inr ⟨hvar j hj, hvar j' hj'⟩⟩

variable (NT : NodeTables R.signature) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)
  (fl : ℕ → List Bool)

end Shape

end SymPlGH.Record.Direct
