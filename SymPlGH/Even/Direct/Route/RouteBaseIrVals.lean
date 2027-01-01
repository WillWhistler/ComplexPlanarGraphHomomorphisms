module

public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.Route.RouteLiveAssembly

/-!
# The references of the typed terms of a table at two readings of its members

Lemmas 14.24 and 14.37.

Where the typed term of a table of turns, its members read by one function, is a reference at an offset, the typed
term of the table with its members read by any other function is the same reference with another member
(`mixSel_ref_vals`): the typed term of a reference is the reference at the typed port of its address, which reads the
address only, with the member unchanged.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Vals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The references of the typed term of a table do not depend on the reading of its members**
(Lemmas 14.24 and 14.37): at a table of turns with its members read by `v`, a reference of the typed term at an offset
is a reference at the same address and end with its members read by `v'`. -/
theorem mixSel_ref_vals (turns : List (ℕ × DecoSel R₀ ℕ)) (v v' : ℕ → RT.Perms) (lifts : List H) (off : ℕ)
    {i : ℕ} {g : RT.Perms} {fb : Bool}
    (h : mixSel T lo hreaders P (turns.map fun p => (p.1, p.2.map v)) lifts [] off = .ref i g fb) :
    ∃ g', mixSel T lo hreaders P (turns.map fun p => (p.1, p.2.map v')) lifts [] off = .ref i g' fb := by
  simp only [mixSel, List.getD_nil, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have e := lookup_map_values (fun σ : DecoSel R₀ ℕ => σ.map v) turns off
  have e' := lookup_map_values (fun σ : DecoSel R₀ ℕ => σ.map v') turns off
  beta_reduce at e e'
  rw [e] at h
  rw [e']
  cases hl : turns.lookup off with
  | none =>
      rw [hl] at h
      simp [typedSelZ] at h
  | some σ =>
      rw [hl] at h
      cases σ with
      | lit s => simp [DecoSel.map, typedSelZ] at h
      | ref j k b =>
          simp only [Option.map_some, Option.getD_some, DecoSel.map, typedSelZ, DecoSel.ref.injEq] at h ⊢
          exact ⟨v' k, h.1, rfl, h.2.2⟩
      | cat x y => simp [DecoSel.map, typedSelZ] at h
      | dupRef s j k b => simp [DecoSel.map, typedSelZ] at h

end Vals

end SymPlGH.Record.Direct
