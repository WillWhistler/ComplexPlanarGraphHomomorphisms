module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrips

/-!
# The strip values of the oracle table of the evaluation expression (Section 14.10)

The strip value of the oracle table of the evaluation expression (`stripSelN`) is the value of a strip at its node
(`stripRefsAt`, `stripSelN_eq_stripRefsAt`). At every strip node it names the node of the strip word of the coupon,
and the target of the strip is as long as its source and twice that node (`hst_privTurns`, the hypothesis of the fit
of the oracle at the strips).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The strip value of the oracle table is the value of a strip at its node** (`stripRefsAt`), the length of the
node read off the erased program. -/
theorem stripSelN_eq_stripRefsAt (P : DecoProgram) (j m : ℕ) :
    (stripSelN ((eraseDecorated P).word j).length j m : DecoSel R₀ ℕ) = stripRefsAt (R₀ := R₀) P j m := by
  have h : ((eraseDecorated P).word j).length = P.len j := by
    rw [← word_eraseDecorated, List.length_map]; rfl
  rw [h]; rfl

/-- **At every strip node the oracle table of the evaluation expression is the value of a strip at the copy of its
word** (the hypothesis `hst` of the fit at the strips), on the decorated program followed by any nodes `Q`: the copy
carries the strip word of the coupon, and the target of the strip is as long as the source and twice the copy. -/
theorem hst_privTurns {α : Type} {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ)
    (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature)
    (Q : DecoProgram) (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length) (fw : Letter → α)
    (stripOf : ℕ → Word → Word → Option (List α)) (htr : ∀ l, slL l = true → l ≠ trL)
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t)
    (hso : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → slL l = true →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some ((stripWord (portWordAt ws t)).map fw) ∧
        (portWordAt ws t).length = 2 * (stripWord (portWordAt ws t)).length + (portWordAt ws s).length) (ρ : H) :
    WordNodesFit T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) (fun _ J off => ∀ l s t, J = .table l s t →
      slL l = true → ∃ j,
        (privTurns ws rail trL slL dlL cb Pd.length c).lookup off =
          some (stripRefsAt (R₀ := R₀) (Pd ++ wordExtras ws lab c ++ Q) j off) ∧
        stripOf l (portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) s)
            (portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) t) =
          some (((Pd ++ wordExtras ws lab c ++ Q).word j).map fun t => fw t.1) ∧
        2 * (Pd ++ wordExtras ws lab c ++ Q).len j +
            (portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) s).length =
          (portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) t).length) ρ c 0 := by
  apply wordNodesFit_of_shapesAt T X _ _ ρ c 0
  apply shapesAt_of_wordNodes _ c 0 0
  intro e he l s t hJ hs
  have hl := htr l hs
  have hw := (hlp e he l s t hJ hl).1 hs
  obtain ⟨hso1, hso2⟩ := hso e he l s t hJ hs
  have hp := portsBelow_of_mem_wordNodes ws.length c 0 0 hports e he
  rw [hJ] at hp
  obtain ⟨M, hM⟩ := erase_extras_append Pd lab c Q hPd
  have hpw : ∀ q : ℕ × Bool, q.1 < ws.length →
      portWordAt (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) q = portWordAt ws q := fun q hq => by
    rw [hM]
    exact portWordAt_append ws _ hq
  set j := cb e.1 with hj
  have hlen : (Pd ++ wordExtras ws lab c ++ Q).len j = (stripWord (portWordAt ws t)).length := by
    show ((Pd ++ wordExtras ws lab c ++ Q).word j).length = _
    rw [← List.length_map (f := Prod.fst), hw]
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [lookup_privTurns ws rail trL slL dlL cb Pd.length c he, hJ]
    simp only [privTurnAt, hl, hs, ↓reduceIte, Option.some.injEq]
    have hlen' := hlen
    rw [hj] at hlen'
    simp only [stripRefsAt, stripSelN, hj, hlen']
  · rw [hpw s hp.1, hpw t hp.2, hso1]
    congr 1
    rw [show (fun t : DecoLetter => fw t.1) = fw ∘ Prod.fst from rfl, ← List.map_map, hw]
  · rw [hpw s hp.1, hpw t hp.2, hlen, hso2]

end SymPlGH.Paper.Section14Record
