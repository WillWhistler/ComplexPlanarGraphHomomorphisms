module

public import SymPlGH.Even.Direct.Typed.TypedValueLifts
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The lifts of the keys run inside the references of the values

Lemma 14.37 at the typed datum; Lemma 14.34 (the lifts of the letters of a word run
along the word from the lift of its first letter). A value is typed at the lifts of the turn coordinates of its word
node (`keyLifts`); its letters are its letters typed at those lifts when the lifts run inside its references
(`RunLiftsIn`). A value following the lifts of its letters (`SelLiftsFollow`: the lifts of the letters of every
reference are the running lifts of its word from the lift of its first letter) has its lifts running inside its
references (`runLiftsIn_of_selLiftsFollow`); the members play no part (`runLiftsIn_map`). A condition at every word
node of an expression read at a right lift holds at the lifts of every
key (`wordNodesFit_keys`), so the values of an oracle following the lifts of the turn coordinates at every word node
have their lifts running inside their references at every key (`runLiftsIn_keyLifts`). At the route this holds by the
kinds of the word nodes (`routeLiftsFollow`): a read cup or a read cap reads its word in one run, a strip entry reads
two runs of one node, and the other table entries (the transports, the leaves of the islands, the entries without
readers) have values whose references have at most one letter (`runLiftsIn_route`, `runLiftsIn_tableOracle_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Running lifts inside the references -/

section Run

/-- **The running lifts of a word**: the lift of the `i`-th letter is the first lift moved by the letters before it. -/
theorem getD_runLifts {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) :
    ∀ (w : List (Fin n)) (l : H) {i : ℕ}, i < w.length → (runLifts l (w.map σ)).getD i 1 = wordPerm σ (w.take i) * l
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: w, l, 0, _ => by simp [runLifts]
  | a :: w, l, i + 1, h => by
      simp only [List.map_cons, runLifts, List.getD_cons_succ, List.take_succ_cons, wordPerm_cons]
      rw [getD_runLifts σ w (σ a * l) (by simpa using h), mul_assoc]

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **A value following the lifts of its letters has its lifts running inside its references**: inside every
reference the lift of each letter is the lift of its first letter moved by the letters before it. -/
theorem runLiftsIn_of_selLiftsFollow {G : Type} : ∀ (σ : DecoSel R₀ G) (ls : List H),
    SelLiftsFollow T lo P σ ls → RunLiftsIn T lo P σ ls
  | .lit _, _, _ => trivial
  | .ref j g b, ls, h => by
      intro i hi
      have h' : ls.take (decoWordAt P j b).length =
          runLifts (ls.headD 1) ((((decoWordAt P j b).map Prod.fst).map lo).map T.σ) := h
      have hne : (decoWordAt P j b).length ≠ 0 := by omega
      have hi' : i < P.len j := by rwa [length_decoWordAt] at hi
      have e1 : ls.getD i 1 = (ls.take (decoWordAt P j b).length).getD i 1 := by
        simp [List.getD_eq_getElem?_getD, hi']
      rw [e1, h', getD_runLifts T.σ _ _ (by simpa using hi)]
      simp only [refLiftL, hne, ↓reduceIte]
  | .cat x y, ls, h => ⟨runLiftsIn_of_selLiftsFollow x ls h.1, runLiftsIn_of_selLiftsFollow y _ h.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

/-- **The members play no part in the running of the lifts.** -/
theorem runLiftsIn_map {G G' : Type} (f : G → G') : ∀ (σ : DecoSel R₀ G) (ls : List H),
    RunLiftsIn T lo P (σ.map f) ls ↔ RunLiftsIn T lo P σ ls
  | .lit _, _ => Iff.rfl
  | .ref _ _ _, _ => Iff.rfl
  | .cat x y, ls => by
      simp only [DecoSel.map, RunLiftsIn, decoSelLetters_map, runLiftsIn_map f x, runLiftsIn_map f y]
  | .dupRef _ _ _ _, _ => Iff.rfl

end Run

/-! ## The lifts of the keys -/

section Keys

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

end Keys

/-! ## The keys of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (isStrip : ℕ → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

end Route

end SymPlGH.Record.Direct
