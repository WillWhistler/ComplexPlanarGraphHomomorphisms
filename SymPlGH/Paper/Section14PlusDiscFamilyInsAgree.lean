module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotArmAt

/-!
# The quantities preserved under insertion of a balanced pair in a front

The target list may grow. Its ordered permutation is the quantity used by the
expressions surrounding the insertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 X ws

/-- The input data, variables and moves of the old and new parts agree. -/
structure InsAgree (f g : CExpr R₀.signature) : Prop where
  input : inLettersC X ws f = inLettersC X ws g
  output : 𝐨 f = 𝐨 g
  vars : f.varKinds = g.varKinds
  top : ∀ (y : List (Fin d)) (l : H), 𝐭 f (y.take (nVars f)) l = 𝐭 g (y.take (nVars g)) l
  src : ∀ (l : H) (vb : ℕ) (y : List (Fin d)) (j : ℕ), j < inLen ws f →
    movesPerm (𝐬 l f vb y j) = movesPerm (𝐬 l g vb y j)

variable {T code act X ws} {f g r s : CExpr R₀.signature}
local notation "𝐡" => InsAgree T code act X ws

theorem InsAgree.refl (f : CExpr R₀.signature) : 𝐡 f f :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem InsAgree.nv (h : 𝐡 f g) : nVars f = nVars g := congrArg List.length h.vars

theorem InsAgree.ip (h : 𝐡 f g) : 𝐢 f = 𝐢 g := by rw [inPC, inPC, h.input]

theorem InsAgree.len (h : 𝐡 f g) : inLen ws f = inLen ws g := by
  rw [← length_inLettersC X, ← length_inLettersC X, h.input]

theorem InsAgree.trans (h : 𝐡 f g) (h' : 𝐡 g r) : 𝐡 f r where
  input := h.input.trans h'.input
  output := h.output.trans h'.output
  vars := h.vars.trans h'.vars
  top y l := (h.top y l).trans (h'.top y l)
  src l vb y j hj := (h.src l vb y j hj).trans (h'.src l vb y j (h.len ▸ hj))

end SymPlGH.Paper.Section14Record
