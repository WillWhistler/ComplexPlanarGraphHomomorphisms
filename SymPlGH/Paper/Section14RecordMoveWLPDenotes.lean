module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotesHub
public import SymPlGH.Paper.Section14RecordMoveWLPStepAll
public import SymPlGH.Paper.Section14RecordMoveWLPLegs

/-!
# The record after the move describes the state after the move (Lemma 14.11, Lemma 14.23)

Let the record `r` describe the stripped state `c.strip` (a cleared state with the data of the move of a folded white
petal, `LeafData`), with the enumeration `e` of the darts, and let `r'` be the record after the move at the doubled
leaf `e d` (`wlpStep`). With the legs named after the move by `leafNaming` (the legs of the readout leaf of (B2) are
the legs `n` of the decoder of the term, the legs of the interval are renamed to the new names `y'`), the record `r'`
describes the stripped state after the move (`wlp_denotesE`), when the emitted vector of the record reads the map
`c · L` of the term and its readout leaf the decoder of the term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Main

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

/-- The renaming of the legs of the interval to the new names. -/
abbrev wlpRename (c : OState Dt) (pl : LeafPlan Dt) : ℕ → ℕ := renameTo (intervalLegs (c.lpInterval pl)) pl.y'

include inv dat in
/-- The renaming keeps the letters. -/
theorem ltr_wlpRename (x : ℕ) : c.ltr (wlpRename c pl x) = c.ltr x := by
  by_cases hx : x ∈ intervalLegs (c.lpInterval pl)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have nd := dat.del_nodup inv
    have hnd : (intervalLegs (c.lpInterval pl)).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
    have hlen := (dat.len_y' inv).symm
    have h₁ := map_renameTo _ _ hnd hlen
    have e₁ : wlpRename c pl (intervalLegs (c.lpInterval pl))[k] = pl.y'[k]'(by omega) := by
      have := List.getElem_of_eq h₁ (show k < ((intervalLegs (c.lpInterval pl)).map (wlpRename c pl)).length by simpa)
      simpa using this
    rw [e₁]
    have h₂ := dat.letters_y.trans (dat.intervalWord_eq inv)
    have := List.getElem_of_eq h₂ (show k < (c.legWord pl.y').length by simp [OState.legWord]; omega)
    simpa [OState.legWord] using this
  · simp only [wlpRename]; rw [renameTo_of_not_mem hx]

end Main

end SymPlGH.Paper.Section14Record
