module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotArmAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotLift

/-! # Right lift at the left identity of a wrap in a rotation -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {Cat : PlusCatalogue P} {ws : WordProgram}
  {c₁ : List Item} {pre suf : List (ℕ × Bool)} {q : ℕ × Bool} {J : CExpr P.R.signature}
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝐰" ps:arg => wordPerm T.σ ((Cat.pws ws ps).map P.X.letterOf)
local notation "𝐃" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (𝐊) (Cat.pws ws [q])))
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)

include hσ hW

/-- The child may be any expression with the prescribed conjugated output. -/
theorem entLeftPerm_of_output {B : CExpr P.R.signature} (hs : rotPorts Cat ws c₁ = pre ++ q :: suf)
    (hB : 𝐨 B = (𝐰 suf)⁻¹ * 𝐨 J * (𝐰 suf)) (l : H) :
    permLift (𝐨 (.tensor B (𝐃))) (permLift ((𝐰 pre)⁻¹) l) =
      permLift (𝐰 suf) (permLift (𝐨 (.tensor J (𝐏))) l) := by
  have hP := (rotArm_port_block Cat ws T hσ c₁ hs).2
  have hY : Cat.Listed (Cat.pws ws [q]) := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
      using PlusCatalogue.portWordAt_listed hW q
  rw [outPC_tensor, outPC_tensor, hB, rotOut_D T P.X hσ hY, hP]
  exact (rotArm_lift (𝐰 pre) (𝐰 [q]) (𝐰 suf) (𝐨 J) l).symm

/-- The lift at the left identity of the selected wrap, including the last wrap. -/
theorem entLeftPerm (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    {dJ : Disc Letter (Section14Composite.Piece P)}
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) (hJo : 𝐨 (𝐅 dJ) = 𝐨 J) (l : H) :
    permLift (𝐨 (.tensor (𝐅 (rotEdgeInside Cat ws oR oL ss pre suf dJ)) (𝐃))) (permLift ((𝐰 pre)⁻¹) l) =
      permLift (𝐰 suf) (permLift (𝐨 (.tensor J (𝐏))) l) :=
  entLeftPerm_of_output hσ hW hs (rotLift_inside_out hσ hW oR oL ss pre suf hJo) l


end SymPlGH.Paper.Section14Record
