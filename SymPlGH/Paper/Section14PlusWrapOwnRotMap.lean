module

public import SymPlGH.Paper.Section14PlusWrapOwnLift
public import SymPlGH.Paper.Section14PlusDiscFamilySyncLift
public import SymPlGH.Paper.Section14PlusDiscRotPlaced

/-! Transport of the cup rows of the middle child under a map of a rotated form. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))


local notation "𝐎" => outPC T P.X 𝐖

/-- A path above a term gives the same lift in the term and in its written
expression. Below this path the remainder can be arbitrary. -/
theorem bandRow_tLift_sub {f g : Term Letter 𝐀} {p : List Step}
    (hp : f.sub p = some g) (q : List Step) (l : H) :
    tLift 𝐨 f (p ++ q) l = tLift 𝐨 g q (wireLift 𝐎 (flatten Cat ws f) p l) := by
  induction p generalizing f l with
  | nil =>
    simp only [Term.sub, Option.some.injEq] at hp
    subst g
    rw [List.nil_append, wireLift]
  | cons st p ih =>
    cases f with
    | atom a => cases st <;> simp [Term.sub] at hp
    | ident w => cases st <;> simp [Term.sub] at hp
    | comp a b =>
      cases st with
      | compL => exact ih (f := a) hp l
      | compR => exact ih (f := b) hp l
      | _ => simp [Term.sub] at hp
    | tensor a b =>
      cases st with
      | tens_l => exact ih (f := a) hp (permLift (𝐨 b) l)
      | tens_r => exact ih (f := b) hp l
      | _ => simp [Term.sub] at hp

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)

include hσ hW in
/-- The maps at the sides and between the wraps keep the right lift of
the original middle child. -/
theorem BandRowLift.rotMap (oR oL : Option (RotSide P))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    {F : ℕ → ℕ → H → Prop} {dJ : Disc Letter 𝐀} {cs : List CupRow} {l : H}
    (hold : BandRowLift Cat ws T F (dJ.term 𝐊) cs
      (permLift (𝐎 (Cat.idPorts ws (Cat.ports ws c₁))) l)) :
    BandRowLift Cat ws T F ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term 𝐊)
      (cupPrefR (rotInnerPath oR oL ss (rotPorts Cat ws c₁).length) cs) l := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  have hp := (rotInner_famDisc Cat ws oR oL ss c₁ c₂ dJ).sub (K := 𝐊)
  dsimp only
  rw [bandRow_tLift_sub hp a.1 l]
  have he : rotInnerPath oR oL ss (rotPorts Cat ws c₁).length =
      Step.compL :: rotMidPath oR oL ss (rotPorts Cat ws c₁) := by
    simp only [rotInnerPath, rotMidPath, List.cons_append, List.nil_append]
  rw [he]
  change F a.2.2.1 (bandSt a)
    (tLift 𝐨 (dJ.term 𝐊) a.1 (wireLift 𝐎
      (flatten Cat ws ((rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ).term 𝐊))
      (rotMidPath oR oL ss (rotPorts Cat ws c₁)) l))
  rw [rotLift_inner T Cat ws oR oL hσ hW ss c₁ dJ l]
  exact hold a ha

end SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Record
