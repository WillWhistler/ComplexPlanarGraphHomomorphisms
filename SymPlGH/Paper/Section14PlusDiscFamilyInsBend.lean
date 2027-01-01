module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsUnit
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign

/-! # Insertion at the middle gap of a bend -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
    {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐂" w:arg => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)

/-- The new cup lies between the original bend and its reflected half.
Its unit output remains the unit after conjugation by the outer word. -/
theorem InsAgree.bend (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {Y X : Word} (hY : Cat.Listed Y) (_hX : Cat.Listed X) :
    InsAgree T code act P.X (𝐖) (𝐅 (.bend Y)) (𝐅 (.wrap [] Y (.ident Y) (.bend X))) := by
  obtain ⟨hiY,hoY,hvY,hfY⟩ := ins_cup_plain Cat ws T hσ Y
  obtain ⟨-,hoX,-,hfX⟩ := ins_cup_plain Cat ws T hσ X
  refine InsAgree.none hact hiY ?_ ?_ hvY ?_ hfY ?_
  · change inLettersC P.X (𝐖) (.tensor (𝐈 []) (𝐂 Y)) = []
    rw [inLettersC, (ins_id_empty Cat ws T).1, hiY, List.nil_append]
  · rw [rotOut_wrap T P.X hσ (.bend X) hY]
    change outPC T P.X (𝐖) (𝐂 Y) = _ * outPC T P.X (𝐖) (𝐂 X) * _
    rw [hoY, hoX, mul_one, inv_mul_cancel]
  · simp only [Disc.term, flatten, plusKinds, CExpr.varKinds, varKinds_idPorts,
      varKinds_cupPorts, List.nil_append]
  · exact ⟨⟨occless_idPorts Cat ws _, hfY⟩,
      ⟨occless_idPorts Cat ws _, occless_idPorts Cat ws _⟩, occless_idPorts Cat ws _,
      hfX, occless_idPorts Cat ws _⟩


end SymPlGH.Paper.Section14Record
