module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut

/-! # Equality of right lifts at the final cap, with later cups on the front -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
  (inProgram outP : CExpr P.R.signature → H) (X : CompressedExpansion P.R.signature) (U : ℕ × ℕ → Prop)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃


open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {Cat K r leg cands ext extMap T U Δr}
    {ps : List (ℕ × Bool)} {l : H} {o oD iD vD : ℕ} {dimE : ℕ → ℕ} {σ : ℕ → ℕ}

local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐭" w:arg => T.word (List.map P.X.letterOf w) (leftLift T.σ (List.map P.X.letterOf w) l)
local notation "𝐅" δ:arg => flatten Cat r.program ((δ).term 𝐊)
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐢 𝐨 P.X U Δr

variable {ws : WordProgram}

theorem wordPerm_insert_cup
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (F X : Word) (n : ℕ) :
    wordPerm T.σ ((F.take n ++ (X ++ WordNode.dualWord X) ++ F.drop n).map P.X.letterOf) =
      wordPerm T.σ (F.map P.X.letterOf) := by
  rw [List.map_append, List.map_append, wordPerm_append, wordPerm_append,
    wordPerm_append_dualWord T.σ P.X.letterOf hσ X, one_mul, ← wordPerm_append,
    ← List.map_append, List.take_append_drop]

theorem discInsAt_front_perm
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Disc Letter (Section14Composite.Piece P)}
    (hi : DiscInsAt (plusKinds Cat ws) d F σ) :
    wordPerm T.σ ((F.front (plusKinds Cat ws)).map P.X.letterOf) =
      wordPerm T.σ ((d.front (plusKinds Cat ws)).map P.X.letterOf) := by
  induction hi with
  | refl => rfl
  | cup n X _ hp _ _ ih =>
    rw [Disc.front_insertCup _ n X hp, dualStr_eq, wordPerm_insert_cup hσ, ih]

theorem bodyInsAt_front_perm
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Body Letter (Section14Composite.Piece P)}
    (hi : BodyInsAt (plusKinds Cat ws) d F σ) :
    wordPerm T.σ ((F.front (plusKinds Cat ws)).map P.X.letterOf) =
      wordPerm T.σ ((d.front (plusKinds Cat ws)).map P.X.letterOf) := by
  induction hi with
  | refl => rfl
  | cup n X _ hp _ _ ih =>
    rw [Body.front_insertCup _ n X hp, dualStr_eq, wordPerm_insert_cup hσ, ih]

theorem discInsAt_idPorts_out
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Disc Letter (Section14Composite.Piece P)}
    (hi : DiscInsAt 𝐊 d F σ)
    (hw : Cat.pws r.program ps = d.front 𝐊) (hv : F.Valid 𝐊) (hd : PartsDen Cat r.program (F.term 𝐊)) :
    𝐨 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (F.front 𝐊))) =
      𝐨 (Cat.idPorts r.program ps) := by
  have hL := hd.tgt_listed'
  rw [(Disc.term_typed 𝐊 F hv).2.2] at hL
  unfold outPC
  rw [bandIds_out Cat r.program P.X _ hL, (rot_idPorts_letters Cat r.program ps).2, hw,
    discInsAt_front_perm hσ hi]


end SymPlGH.Paper.Section14Record
