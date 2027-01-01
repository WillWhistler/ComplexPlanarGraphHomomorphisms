module

public import SymPlGH.Even.Direct.Elim.ElimMemberData
public import SymPlGH.Even.Direct.Elim.ElimSlots

/-!
# The typing of values with members at the lifts

Lemmas 13.25 and 14.37 (every key so generated is typed by the propagation rules), on the instrumented elimination of
Lemma 14.37.

The members of the elimination are terms in the leaves and the frames; read in `G ⋊ H` at the leaves at their lifts,
their twists are the terms read at the twists of the leaves (`AccTerm.eval_monoidHom`, at the projection to the
lifts). A value with members in `G ⋊ H` is typed at the lifts of its letters exactly when the value with its members
read as their twists is (`typedSelLM_iff_typedSelLH`): the typing reads a member only through its twist.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace AccTerm

/-- **A term read through a homomorphism is the term read at the images** of the leaves and the frames. -/
theorem eval_monoidHom {G G' : Type} [Group G] [Group G'] (φ : G →* G') (leaf fr : ℕ → G) :
    ∀ a : AccTerm, φ (a.eval leaf fr) = a.eval (fun j => φ (leaf j)) (fun j => φ (fr j))
  | .var _ => rfl
  | .frame _ => rfl
  | .one => map_one φ
  | .mul a b => by simp only [eval, map_mul, eval_monoidHom φ leaf fr a, eval_monoidHom φ leaf fr b]
  | .inv a => by simp only [eval, map_inv, eval_monoidHom φ leaf fr a]

end AccTerm

section Twists

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (st : ℕ × ℕ → H × Fin R₀.letters)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)

/-- **A value with members at the lifts is typed exactly when the value with its members read as their twists is**
Lemma 14.37: the clauses of the typing read a member only through its twist. -/
theorem typedSelLM_iff_typedSelLH {G : Type} (f : G → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ (σ : DecoSel R₀ G) (ls : List H),
      TypedSelLM hτ st pv P (lo := lo) (σ.map f) ls ↔
        TypedSelLH T lo st (fun h => (pv h).right) P (σ.map fun a => (f a).right) ls
  | .lit _, _ => Iff.rfl
  | .ref _ _ _, _ => Iff.rfl
  | .cat x y, ls => by
      simp only [DecoSel.map, TypedSelLM, TypedSelLH, decoSelLetters_map, typedSelLM_iff_typedSelLH f x ls,
        typedSelLM_iff_typedSelLH f y]
  | .dupRef _ _ _ _, _ => Iff.rfl

end Twists

end SymPlGH.Record.Direct
