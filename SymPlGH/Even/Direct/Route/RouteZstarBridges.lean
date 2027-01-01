module

public import SymPlGH.Even.Direct.Route.RouteZstarGate
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.Replay.ReplaySegments
public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.Route.RoutePortAddrs

/-!
# The premises of the gate of the carried positions that move with the ports

Lemmas 14.36 and 14.37, read at the typed datum (Lemma 14.24). Moving the ports of an
expression to ports carrying the same words keeps the right lifts of its variables (`CExpr.rightLifts_mapAddr`), so the
lifts of the variables of an expression at the root lift `1` are the right lifts of the moved expression
(`varLiftsL_outPC_mapAddr`), and the kinds of its variables are kept (`varKinds_mapAddr`). An undecorated letter has
the unit as the value of its decorations (`decoPairU_of_nil`), as every letter of a plain program
(`decoPairU_of_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

end Lifts

section Deco

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H]
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H)

/-- **An undecorated letter has the unit as the value of its decorations.** -/
theorem decoPairU_of_nil {t : DecoLetter} (h : t.2.2 = []) : decoPairU hact hmul pv t = 1 := by
  simp [decoPairU, h]

/-- **The letters of a plain program are undecorated in either orientation**, so their decorations have the unit as
value. -/
theorem decoPairU_of_plain {Q : DecoProgram} (hQ : Q.Plain) (a : ℕ) (b : Bool) (j : ℕ) (t : DecoLetter)
    (ht : (decoWordAt Q a b)[j]? = some t) : decoPairU hact hmul pv t = 1 := by
  refine decoPairU_of_nil hact hmul pv ?_
  have hm : t ∈ decoWordAt Q a b := List.mem_of_getElem? ht
  unfold decoWordAt at hm
  split at hm
  · exact ReplayDeco.decos_nil_of_plain hQ a t hm
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    exact ReplayDeco.decos_nil_of_plain hQ a s (List.mem_reverse.mp hs)

end Deco


section Phi

open SymPlGH.Record.Direct.KeyRuns

variable {dd : MacroState → RecipeDatum} {p : MacroState}

end Phi


end SymPlGH.Record.Direct
