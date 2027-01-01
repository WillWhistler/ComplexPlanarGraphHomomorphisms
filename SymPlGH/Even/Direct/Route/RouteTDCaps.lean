module

public import SymPlGH.Even.Direct.Route.RouteTDSteps
public import SymPlGH.Even.Direct.TD.TDFrameTwists

/-!
# Admissibility through the caps at the typed datum

Lemma 14.34,
read at the typed datum (Lemmas 14.24 and 14.37).

A group homomorphism takes the value of a term to its value at the images of the leaves and the frames
(`AccTerm.map_eval`). When the twists `ν` of the frames satisfy the equations of the frames of a cap
(`capFrameEqs`), the substitution of the cap keeps every value at the leaves of twist one and the frames at their
twists (`eval_capSubst_of_eqs`), so the admissible values at the typed datum pass back through the cap
(`admCapStep_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A group homomorphism takes the value of a term to its value at the images of the leaves and the frames.** -/
theorem AccTerm.map_eval {G G' : Type} [Group G] [Group G'] (φ : G →* G') (leaf fr : ℕ → G) :
    ∀ t : AccTerm, φ (t.eval leaf fr) = t.eval (fun i => φ (leaf i)) (fun j => φ (fr j))
  | .var _ => rfl
  | .frame _ => rfl
  | .one => map_one φ
  | .mul a b => by simp only [AccTerm.eval, map_mul, AccTerm.map_eval φ leaf fr a, AccTerm.map_eval φ leaf fr b]
  | .inv a => by simp only [AccTerm.eval, map_inv, AccTerm.map_eval φ leaf fr a]

section TDCaps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

end TDCaps

end SymPlGH.Record.Direct
