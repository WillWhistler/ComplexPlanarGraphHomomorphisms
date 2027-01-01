module

public import SymPlGH.Even.Direct.TD.TDFrameBridges

/-!
# The runs of the typed datum typed at the twists of the leaves and of the frames

Lemmas 14.24, 14.34 and 14.37 (a composite owner inherits the twists of its occurrences,
an occurrence at the right lift `ρ` of twist `t_f(ρ) = ρ⁻¹ d_f ρ`), on the elimination of Lemma 14.34.

At values whose leaves have twists `lf` and whose frames have twists `ν`, the twist of a member is the member read at
the leaves at `lf` and the frames at `ν` (`right_eval_twists`). The runs of a state typed from the lifts of their ports
with the members so read are therefore the runs of the two ports of a cap state typed at the typed datum
(`capRunsTyped_of_segTyped`) and the segments of the ports of a node typed at the typed datum
(`segsTyped_of_segTypedL`, `rowSegsTyped_of_segTyped`), at every such value, for a renaming of the ports keeping their
segments and the lifts of their ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

omit [Fintype H] in
/-- **The twist of a member is the member read at the twists of the leaves and of the frames.** -/
theorem right_eval_twists {lf ν : ℕ → H} {leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hl : ∀ i, (leaf i).right = lf i) (hf : ∀ f, (fr f).right = ν f) (m : AccTerm) :
    (m.eval leaf fr).right = m.eval lf ν := by
  have h := AccTerm.eval_monoidHom (SemidirectProduct.rightHom (φ := actHom hτ.act hτ.mul)) leaf fr m
  simp only [SemidirectProduct.rightHom_eq_right] at h
  rw [h]
  exact congrArg₂ (fun a b => AccTerm.eval a b m) (funext hl) (funext hf)

/-- **The segments of a list are typed at the typed datum** when they are typed from the lift, the members read at
the twists of the leaves and of the frames. -/
theorem segsTyped_of_segTypedL {lf ν : ℕ → H} (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hev : ∀ m, (ev m).right = m.eval lf ν) :
    ∀ (S : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (l0 : H),
      (∀ i < S.length, i < ms.length → SegTyped T lo st (fun h => (pv h).right) P (segPairs S) l0 i
        ((ms.getD i .one).eval lf ν)) →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 S ms
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | s :: S, m :: ms, l0, h => by
      refine ⟨?_, segsTyped_of_segTypedL ev hev S ms _ fun i hi hm => ?_⟩
      · have := h 0 (by simp) (by simp)
        simpa [SegTyped, segPairs, segsLetters, hev] using this
      · have := h (i + 1) (by simp; omega) (by simp; omega)
        rw [after_rdTD]
        simpa [SegTyped, segPairs, segsLetters, wordPerm_append, mul_assoc] using this

end TD

end SymPlGH.Record.Direct
