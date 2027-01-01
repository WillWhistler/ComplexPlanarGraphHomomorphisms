module

public import SymPlGH.Paper.Section14PlusWrapOwnBase
public import SymPlGH.Paper.Section14PlusDiscFamilyRotLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

/-- The lift at a letter of a cup is obtained by passing the remaining letters on its right. -/
def bandTLift (oT st : ℕ) (μ : H) : Prop :=
  ∃ q iT vbT ρ, PosAtL 𝐎 1 𝐓 (.cup q) oT iT vbT ρ ∧
    μ = leftLift T.σ ((((portWordAt 𝐖 q) ++ WordNode.dualWord (portWordAt 𝐖 q)).map P.X.letterOf).drop
      (2 * (portWordAt 𝐖 q).length - st)) ρ

variable {Cat K r T} in
/-- At offset zero the cup carries its own right lift. -/
theorem bandTLift.zero {q : ℕ × Bool} {o i vb : ℕ} {l : H}
    (hp : PosAtL 𝐎 1 𝐓 (.cup q) o i vb l) : 𝐅 o 0 l := by
  refine ⟨q, i, vb, l, hp, ?_⟩
  rw [List.drop_eq_nil_of_le (by simp [WordNode.dualWord, two_mul])]
  simp [leftLift, wordPerm]

/-- Each row of the disc or body, evaluated at the right lift of its node, selects
an actual cup at the corresponding leaf and offset of the original expression. -/
def Record.BandLiftAt (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL 𝐎 1 𝐓 (Record.xAt Cat K r i) o iT vbT lT →
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      BandRowLift Cat r.program T (𝐅) (Δ.term 𝐊) (Record.bandRows Cat K r leg cands i o).1 lT) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      BandRowLift Cat r.program T (𝐅) (b.term 𝐊) (Record.bandRows Cat K r leg cands i o).2 lT)

end SymPlGH.Paper.Section14Record
