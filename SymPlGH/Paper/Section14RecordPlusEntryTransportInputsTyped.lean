module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputs
public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Cut.CutCapShapes

/-!
# The typed input references of the transports of `D⁺` (Section 14.10, proof of Lemma 14.23)

The input oracle of the walk is the typed term (`mixSel`) of the input table `inTurns` at the lifts of the inputs of
the word nodes. At a transport table whose source node is a concatenation it is one reference, forwards, to the typed
port of the concatenation of the two decorations at the lift of the input (`mixSel_inTurns_cat`), and its typed word is
the typed word of the input word of the table at that lift (`pw_mixSel_inTurns_cat`, with `pw_inSuffix_cat`): the shape
of the input reference at a transport (`OracleShapeT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (ws : WordProgram) (trL : ℕ)

theorem lookup_map_pairSnd {α β γ : Type} [BEq α] (f : β → γ) :
    ∀ (l : List (α × β)) (k : α), (l.map fun p => (p.1, f p.2)).lookup k = (l.lookup k).map f
  | [], _ => rfl
  | p :: l, k => by
      cases h : k == p.1
      · simp only [List.map_cons, List.lookup, h, lookup_map_pairSnd f l k]
      · simp only [List.map_cons, List.lookup, h, Option.map_some]

/-- **At a transport table whose source node is a concatenation the input oracle is one reference**, forwards, to the
typed port of the concatenation of the two decorations at the fifth address of the word node, read from the lift of
the input of the word node. -/
theorem mixSel_inTurns_cat (base : ℕ) (c : CExpr R₀.signature) (v : ℕ → RT.Perms) (lifts : List H) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) :
    mixSel T lo hreaders P ((inTurns ws trL base c).map fun p => (p.1, p.2.map v)) lifts [] u =
      .ref (typedDecoPort T lo P (base + 5 * u + 4, true)
        (refLiftZ P (base + 5 * u + 4) true (lifts.getD u 1))).1 (v 0) true := by
  unfold mixSel
  rw [if_neg (by simp), lookup_map_pairSnd, lookup_inTurns_cat ws trL base c he hs]
  rfl

/-- **The typed word of the input reference of a transport** is the typed word of the word of the concatenation of
the two decorations at the lift of the input, when that word has a letter. -/
theorem pw_mixSel_inTurns_cat {tl : Letter → H → Letter} (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (base u : ℕ) (l : H)
    (hne : (decoWordAt P (base + 5 * u + 4) true).length ≠ 0) :
    pw (eraseDecorated (typedDecoProgram T lo tl P))
        (typedDecoPort T lo P (base + 5 * u + 4, true) (refLiftZ P (base + 5 * u + 4) true l)).1 false =
      typedWordAt T lo tl (pw (eraseDecorated P) (base + 5 * u + 4) false) l := by
  have hl : refLiftZ P (base + 5 * u + 4) true l = l := by
    unfold refLiftZ
    rw [if_neg hne]
  rw [hl]
  exact pw_typedDecoProgram hmate hdual P (base + 5 * u + 4) false l

variable {ws trL}

/-- **The word of the input reference of a transport is the input word of the table**: the word of the node `x` of
the travelling word followed by the one letter of the node `y` of the current, when the decorated program carries the
word of `x` and the source node is the concatenation of `x` and `y`. -/
theorem pw_inSuffix_cat (P₀ : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) (hx : x < P₀.length) (hPx : (P₀.word x).map Prod.fst = ws.word x)
    (hy : ws.word y = [(ws.word y).headD (0, false)]) (hcat : ws.word s.1 = ws.word x ++ ws.word y) :
    pw (eraseDecorated (P₀ ++ inSuffix ws trL P₀.length lab c)) (P₀.length + 5 * u + 4) false = ws.word s.1 := by
  rw [CutGraph.pw_eraseDecorated, Bool.not_false]
  show ((P₀ ++ inSuffix ws trL P₀.length lab c).word (P₀.length + 5 * u + 4)).map Prod.fst = _
  rw [word_inSuffix_cat P₀ lab c he hs hx hPx, hcat, ← hy]

end SymPlGH.Paper.Section14Record
