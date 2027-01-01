module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSegments

/-!
# The bands of a placed subterm in the ambient disc (Lemma 14.47)

The bands of a subterm placed in a disc give chains of the ambient disc, at the right lift of the subterm
(`PosAtL.wireBands`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ : H} {c : CExpr R₀.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c
local notation "𝐬" => srcMoves T code act inProgram outP X ws
local notation "𝐛" => WireBands T code act inProgram outP X ws passes ρ c

variable {f : CExpr R₀.signature} {o vb : ℕ} {y : List (Fin d)}


/-- Bands in a placed subterm give chains in the ambient disc, at the
    subterm's own right lift. -/
theorem PosAtL.wireBands {i : ℕ} {l : H} (hp : PosAtL outP ρ c f o i vb l) :
    𝐛 y l f o vb := by
  induction hp with
  | refl => exact WireBands.root _ _ _ _ _ _ _ _ _ _ _
  | compL _ ih => exact ih.comp_left
  | compR _ ih => exact ih.comp_right
  | tens_l _ ih => exact ih.tensor_left
  | tens_r _ ih => exact ih.tensor_right


end SymPlGH.Paper.Section14Record
