module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign

/-! The identity and cup factors used for insertion into a front. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐂" w:arg => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐢" => inPC T P.X (𝐖)
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐋" => inLettersC P.X (𝐖)

theorem ins_id_plain (w : Word) :
    (𝐈 w).varKinds = [] ∧ Occless (𝐈 w) ∧ 𝐢 (𝐈 w) = 𝐨 (𝐈 w) :=
  ⟨varKinds_idPorts Cat ws _, occless_idPorts Cat ws _, rotArm_idPorts_eq Cat ws T _⟩

theorem ins_id_empty : 𝐋 (𝐈 []) = [] ∧ 𝐨 (𝐈 []) = 1 :=
  ⟨(rot_idPorts_letters Cat ws _).1, rotOut_empty T P.X Cat ws⟩

/-- Concatenating the port lists computes the input without any listing hypothesis. -/
theorem ins_id_append (u v : Word) :
    𝐋 (𝐈 (u ++ v)) = 𝐋 (𝐈 u) ++ 𝐋 (𝐈 v) := by
  rw [(rot_idPorts_letters Cat ws _).1, (rot_idPorts_letters Cat ws _).1,
    (rot_idPorts_letters Cat ws _).1]
  simp only [Section14Composite.leafPorts, List.map_append, PlusCatalogue.pws, List.flatMap_append]

theorem ins_id_split (w : Word) (n : ℕ) :
    𝐋 (𝐈 w) = 𝐋 (𝐈 (w.take n)) ++ 𝐋 (𝐈 (w.drop n)) := by
  rw [← ins_id_append, List.take_append_drop]

theorem ins_id_output_split (w : Word) (n : ℕ) :
    𝐨 (𝐈 w) = 𝐨 (𝐈 (w.drop n)) * 𝐨 (𝐈 (w.take n)) := by
  rw [← (ins_id_plain Cat ws T w).2.2, ← (ins_id_plain Cat ws T (w.drop n)).2.2,
    ← (ins_id_plain Cat ws T (w.take n)).2.2]
  simp only [inPC, ins_id_split Cat ws w n, wordPerm_append]

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
include hσ

/-- The first port and its dual surround the cup on the remaining ports.
Their two permutations cancel after the inner cup has been evaluated. -/
private theorem ins_cupPorts_out : ∀ ps : List (ℕ × Bool), 𝐨 (Cat.cupPorts ws ps) = 1
  | [] => (ins_id_empty Cat ws T).2
  | [p] => wordPerm_append_dualWord T.σ P.X.letterOf hσ (portWordAt (𝐖) p)
  | p :: q :: ps => by
    have hdual : portWordAt (𝐖) (p.1,!p.2) = WordNode.dualWord (portWordAt (𝐖) p) := by
      simpa only [dualPorts, List.reverse_singleton, List.map_cons, List.map_nil, PlusCatalogue.pws,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] using pws_dualPorts (Cat := Cat) (ws := ws) [p]
    change 𝐨 (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps)) (.identity (p.1,!p.2)))) = 1
    rw [outPC_tensor, outPC_tensor,
      ins_cupPorts_out (q :: ps), mul_one]
    simp only [outPC, outLettersC, hdual]
    rw [← wordPerm_append, ← List.map_append]
    exact wordPerm_append_dualWord T.σ P.X.letterOf hσ _

theorem ins_cupPorts_plain (ps : List (ℕ × Bool)) :
    𝐋 (Cat.cupPorts ws ps) = [] ∧ 𝐨 (Cat.cupPorts ws ps) = 1 ∧
      (Cat.cupPorts ws ps).varKinds = [] ∧ Occless (Cat.cupPorts ws ps) := by
  refine ⟨?_, ins_cupPorts_out Cat ws T hσ ps, varKinds_cupPorts Cat ws _, occless_cupPorts Cat ws _⟩
  cases ps with
  | nil => exact (ins_id_empty Cat ws T).1
  | cons p ps => cases ps <;> rfl

/-- This also covers the cup on the empty word. -/
theorem ins_cup_plain (X : Word) :
    𝐋 (𝐂 X) = [] ∧ 𝐨 (𝐂 X) = 1 ∧ (𝐂 X).varKinds = [] ∧ Occless (𝐂 X) :=
  ins_cupPorts_plain Cat ws T hσ _


end SymPlGH.Paper.Section14Record
