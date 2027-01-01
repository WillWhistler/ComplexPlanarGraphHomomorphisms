module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocOffset
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocBands
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14PlusDiscNodeSimSeg

/-!
# The same local tensor at two different positions (Lemma 14.47)

Only the variables of the local tensor are compared. All leaf addresses
are translated by their relative distance from the start of the tensor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD e : CExpr R₀.signature} {yT yD : List (Fin d)} {oT oD iT iD vbT vbD : ℕ} {l : H}

theorem NodeSim.wireLoc (ht : PosAt cT e oT iT vbT) (hd : PosAtL outP 1 cD e oD iD vbD l)
    (hseg : (yT.drop vbT).take (nVars e) = (yD.drop vbD).take (nVars e))
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → U x → lm x = (oD + (x.1-oT), x.2))
    (hsel : ∀ f, selAfterOcc f e = false) :
    NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD e e oT oD vbT vbD l l where
  src j x hx hu := by
    refine ⟨lm x.1, wireLoc_src hlm hx hu, WireMove.refl _, ?_⟩
    rw [srcMoves_seg T code act inProgram outP X ws e l vbT vbD yT yD j hseg]
  tgt j x hx hu := ⟨lm x.1, wireLoc_tgt hlm hx hu, WireMove.refl _⟩
  top := congrArg (fun s => topCL code act inProgram outP e s l) hseg
  bands := wireLoc_bands hd.wireBands (compMoves_seg T code act inProgram outP X ws e l vbT vbD yT yD hseg) hlm
  leaves := wireLoc_leaves ht hd.posAt hlm (hd.posAt.freeSelects_visible hsel)

end SymPlGH.Paper.Section14Record
