module

public import SymPlGH.Even.Direct.LabelsCoveredRoute
public import SymPlGH.Even.Direct.Route.RouteNodeLetters
public import SymPlGH.Even.Direct.CarriedCover
public import SymPlGH.Even.Direct.Replay.ReplayReadingAt
public import SymPlGH.Even.Direct.NodeReadsListed

/-!
# The carried positions of the compiled state of the route are covered by starts

For Lemma 14.34: every strand of the expansion (Lemma 14.23) has a chosen start, at an end or at a cut of a circle,
with a variable; with Lemma 14.36.

At the respelled terminal state of the route, in the decorated replay of the route, every carried position of the
compiled state reads a decorated letter of the program at a reader variable of the compiled expression, and the label
of that letter is the label of a start of the compiled state (`routeFinalW_covered`), the hypothesis `hcover` of the
carried slots at the reading at an assignment (`carriedSlot_of_positionsCarried`). The members at the ports of a node
read the letters of the words of the ports (`forall₂_portLetters`). The nodes are ranked with their read runs listed
(`nodes_rank_deco`, `nodes_readsListed`), their carried positions read decorated letters at reader variables
(`coverI_coupon`, `coverI_owner`), the labels they read are labels of starts (`labelsCovered_routeAt`, from the facts of
the starts of the owners, `ownerLiveFacts_route`), and no start is at a turn slot (`nodeMarksOfF_turns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The members at the ports of a node read the letters of the words of the ports** (Lemma 14.34): at ports whose
ribbons carry their segments, under one member per segment, at every value of the members. -/
theorem forall₂_portLetters (Dd : ReplayDeco) (p : MacroState) (X : CompressedExpansion R.signature)
    (D : DecoReading R) (hDlo : D.lo = X.letterOf) (ev : AccTerm → R.Perms) :
    ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
      (∀ q ∈ row, segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)) →
      List.Forall₂ (fun q m => m.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) row mss →
      List.Forall₂ (fun q ms => SelWord.letters (DecoSel.den (Dd.prog p) D
        ((segSel (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q) ms).map ev)) =
          (portWordAt (Dd.words p) (portAt (Dd.addrOf p) q)).map X.letterOf) row mss
  | _, _, _, .nil => .nil
  | q :: _, m :: _, hrib, .cons h t => by
      refine .cons ?_ (forall₂_portLetters Dd p X D hDlo ev (fun q' hq' => hrib q' (List.mem_cons_of_mem _ hq')) t)
      rw [letters_den_segSel (Dd.prog p) D _ m ev h.symm]
      have hs : segDecoWord (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q) =
          decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2) := by
        obtain ⟨e, b⟩ := q
        cases b
        · simp only [portSegsAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false, decoWordAt]
          exact hrib _ List.mem_cons_self
        · simp only [portSegsAt, ↓reduceIte, Bool.not_true, decoWordAt, Bool.false_eq_true]
          rw [segDecoWord_dualSegs, hrib _ List.mem_cons_self]
      have hm : (decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2)).map Prod.fst =
          portWordAt (Dd.words p) (Dd.addrOf p q.1, q.2) := by
        rw [map_fst_decoWordAt (Dd.words p) (Dd.prog p) (fun a => word_eraseDecorated _ a), Bool.not_not]
      rw [hs, hDlo, show (fun t : DecoLetter => X.letterOf t.1) = X.letterOf ∘ Prod.fst from rfl, ← List.map_map, hm]
      rfl

end Generic

section Route

end Route

end SymPlGH.Record.Direct
