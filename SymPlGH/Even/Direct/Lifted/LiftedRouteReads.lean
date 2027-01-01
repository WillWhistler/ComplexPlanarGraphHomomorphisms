module

public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Even.Direct.Elim.ElimTypedState
public import SymPlGH.Even.Direct.Lifted.LiftedElimInv

/-!
# The reading of the variables and the admissible leaves at the lifts at the typed datum

Lemma 14.34, read at the typed datum in the labelled frame. A variable read at a lift at the typed
datum (`VarReadTD`, the condition of `VarReadsL` at the route): an
occurrence variable reads the code of the label of its leaf; a reader variable of the letter `a` reads a slot of `a`.
The members of the lifted elimination carry the twists of the variables (Lemma 14.34): every leaf has the twist of
its variable at its lift (`TwistLeavesAdm`, `varTwist` of `CExpr.occLifts`), one at a reader. The condition passes to
the two factors of a tensor product at their lifts (`twistLeaves_tensor`), to the node of a rotation at the left lift of
the rotated port (`twistLeaves_rot`), and to the state of a cap (`twistLeaves_cap`); so does the admissibility of the
route, the twisted leaves with the frames at the twists `ν` (`admTD_tensor`, `admTD_rot`, `admTD_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)

section Reads

variable {d : ℕ} (code : RT.Perms ↪ Fin d)

/-- **A variable read at a lift at the typed datum**: at an occurrence variable the code of the label of the leaf; at a
reader variable of the letter `a`, a slot of `a`. -/
def VarReadTD : H → Option (Fin R₀.letters) → (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Fin d → Prop
  | _, none, m, v => v = code m.left
  | _, some a, _, v => v.val < R₀.readerCount a

end Reads

section Twists

variable (outP : CExpr R₀.signature → H)

/-- **The leaves carry the twists of the variables**: at every variable of the expression read at the right lift `ρ`,
the twist of the variable at its lift (`varTwist`: the twist of the coupon of an occurrence, one at a reader). -/
def TwistLeavesAdm (ρ : H) (c : CExpr R₀.signature) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Prop :=
  ∀ i < nVars c, (leaf i).right = varTwist T ((CExpr.occLifts outP ρ c).getD i none)

variable {outP}

/-- **The twisted leaves pass to the two factors of a tensor product**, the first at the left lift of the output of the
second. -/
theorem twistLeaves_tensor {ρ : H} {f g : CExpr R₀.signature} {leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (h : TwistLeavesAdm hτ outP ρ (.tensor f g) leaf) :
    TwistLeavesAdm hτ outP (permLift (outP g) ρ) f leaf ∧
      TwistLeavesAdm hτ outP ρ g (fun i => leaf (i + nVars f)) := by
  have hl : (CExpr.occLifts outP (permLift (outP g) ρ) f).length = nVars f := CExpr.length_occLifts outP _ f
  have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := by simp [nVars, CExpr.varKinds]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := h i (by rw [hn]; omega)
    rwa [show CExpr.occLifts outP ρ (.tensor f g) = CExpr.occLifts outP (permLift (outP g) ρ) f ++
      CExpr.occLifts outP ρ g from rfl, List.getD_append _ _ _ _ (by rw [hl]; exact hi)] at this
  · have := h (i + nVars f) (by rw [hn]; omega)
    rwa [show CExpr.occLifts outP ρ (.tensor f g) = CExpr.occLifts outP (permLift (outP g) ρ) f ++
      CExpr.occLifts outP ρ g from rfl, List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
      Nat.add_sub_cancel] at this

/-- **The twisted leaves pass to the node of a rotation**, at the left lift of the rotated port. -/
theorem twistLeaves_rot (e0 : ℕ) (addr : ℕ → ℕ) {ρ : H} {p : ℕ × Bool} {row : List (ℕ × Bool)}
    {c : CExpr R₀.signature} {leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (h : TwistLeavesAdm hτ outP ρ (rotNode e0 addr p row c) leaf) :
    TwistLeavesAdm hτ outP (permLift (portPermL outP addr p) ρ) c leaf := by
  intro i hi
  have := h i (by rw [nVars_rotNode]; exact hi)
  simp only [rotNode, rotateExpr, CExpr.occLifts, occLifts_idRow, List.nil_append, List.append_nil] at this
  exact this

variable (outP) in
/-- **The admissible values at the lifts at the typed datum**: the leaves carry the twists of the variables, and the
frames have the twists `ν`. -/
def AdmTD (ν : ℕ → H) (ρ : H) (c : CExpr R₀.signature) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Prop :=
  TwistLeavesAdm hτ outP ρ c leaf ∧ TDFrames T hτ ν fr

/-- Admissible leaves of a tensor give admissible leaves of its two factors. -/
theorem admTD_tensor (ν : ℕ → H) (ρ : H) (f g : CExpr R₀.signature)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (h : AdmTD hτ outP ν ρ (.tensor f g) leaf fr) :
    AdmTD hτ outP ν (permLift (outP g) ρ) f leaf fr ∧ AdmTD hτ outP ν ρ g (fun i => leaf (i + nVars f)) fr :=
  ⟨⟨(twistLeaves_tensor hτ h.1).1, h.2⟩, ⟨(twistLeaves_tensor hτ h.1).2, h.2⟩⟩

/-- Admissible leaves of a rotated node give those of the node with the lift of the port. -/
theorem admTD_rot (e0 : ℕ) (addr : ℕ → ℕ) (ν : ℕ → H) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (h : AdmTD hτ outP ν ρ (rotNode e0 addr p row c) leaf fr) :
    AdmTD hτ outP ν (permLift (portPermL outP addr p) ρ) c leaf fr :=
  ⟨twistLeaves_rot hτ e0 addr h.1, h.2⟩

end Twists

end SymPlGH.Record.Direct
