module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs

/-!
# The conditions at the word nodes at the root of the walk of an island core

Lemmas 14.36 and 14.37, at a string passing a node. A condition at every word node at its right lift holding at
the root of the walk of the text holds at the root of the walk of every island core it reaches: along the walk of the
text (`wordNodesFit_rowVisits`) to the core, and at the second arm of its composite (`wordNodesFit_coreRoot`); then at
every visit of the walk of the core (`wordNodesFit_coreReached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

/-- **A condition at every word node holding at the root of the walk of the text holds at the root of the walk of an
island core it reaches** (Lemma 14.37): at the second arm `U` of the composite `.comp cl U` of the core, at its right
lift and at the offset after the word nodes of `cl`. -/
theorem wordNodesFit_coreRoot {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
    {Q : H → CExpr R₀.signature → ℕ → Prop} (houtP : ∀ g, Wk.outP g = EvenProg.outPC T X ws g)
    {v₀ vR : RowVisit R₀.signature H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ vR)
    (h₀ : WordNodesFit T X ws Q v₀.ρ v₀.node v₀.off) {cl U : CExpr R₀.signature} (hn : vR.node = .comp cl U) :
    WordNodesFit T X ws Q (CoreVisit.armCR Wk (EvenProg.rowCoreVisit Wk vR) cl U).row.ρ
      (CoreVisit.armCR Wk (EvenProg.rowCoreVisit Wk vR) cl U).row.node
      (CoreVisit.armCR Wk (EvenProg.rowCoreVisit Wk vR) cl U).row.off := by
  have h := wordNodesFit_rowVisits T X ws Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island houtP hv h₀
  rw [hn] at h
  exact h.2

end Root

end SymPlGH.Record.Direct
