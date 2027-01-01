module

public import SymPlGH.Paper.Section14PlusCrossOwnIH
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

local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))

/-- The empty rotation can record an identity, for which no cup is required. -/
def Record.CrossEntryLift (d : Term Letter 𝐀) (es : List GeomEntry) (l : H) : Prop :=
  ∀ e ∈ es, e.2.1 ≠ [] → bandTLift Cat K r T (bandKeyStart Cat K r e.2.2).1
    (bandKeyStart Cat K r e.2.2).2 (tLift 𝐨 d e.1 l)

/-- Every nonempty crossing entry has the right lift of its cup at the stored position. -/
def Record.CrossEntryAt (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL 𝐎 1 𝐓 (Record.xAt Cat K r i) o iT vbT lT →
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      Record.CrossEntryLift Cat K r T (Δ.term 𝐊) (Record.wrapEs' Cat K r leg cands i o).1 lT) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      Record.CrossEntryLift Cat K r T (b.term 𝐊) (Record.wrapEs' Cat K r leg cands i o).2 lT)



theorem Record.CrossLiftAt.toEntry {i o : ℕ} (h : Record.CrossLiftAt Cat K r leg cands T i o) :
    Record.CrossEntryAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨hd,hb⟩ := h iT vbT l hp
  exact ⟨fun d he e hm _ => hd d he e hm, fun b he e hm _ => hb b he e hm⟩

end SymPlGH.Paper.Section14Record
