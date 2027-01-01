module

public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The twists of the decorations at the route type the nodes at the values of the shared group words

Lemma 14.37, at the typed datum of Lemmas 14.24 and 14.37. The twist of the value of a
group word at the leaves of a tuple at the lifts is the value of the word at the twists of the leaves, which do not
depend on the tuple (`twist_pairValue_liftLeaf`). So the twists of the decorations read off the typing table type every
node typed by some twist, at the twists of the values of the shared group words (`routeKappaL_types_pairValue`): the
hypothesis on the twists of the nodes of the compressed program in the comparison of the walk with the replay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d) {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

omit [Fintype H] in
/-- **The twists of the values of group words at the leaves of a tuple at the lifts** are the twists of the words at
the route. -/
theorem twist_pairValue_liftLeaf (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) :
    (fun h => (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) =
      routeWordTw T X ws c words := by
  funext h
  rw [pairValue_right]
  unfold routeWordTw
  congr 1
  funext j
  exact liftLeaf_snd T code _ c y j

/-- **The twists of the decorations read off the typing table type every node typed by some twist**, at the twists of
the values of the shared group words at the leaves of a tuple. -/
theorem routeKappaL_types_pairValue (c : CExpr R₀.signature) (y : List (Fin d)) (mk : StartMarks)
    (words : List GroupWordNode) (P : DecoProgram) (i : ℕ) (u : H)
    (h : TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i u) :
    TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i
      (routeKappaL T X ws c mk words P i) := by
  rw [twist_pairValue_liftLeaf T X ws code hact hmul c y words] at h ⊢
  exact routeKappaL_types T X ws c mk words P i u h

end Route

end SymPlGH.Record.Direct
