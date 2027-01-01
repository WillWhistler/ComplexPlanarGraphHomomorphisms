module

public import SymPlGH.Paper.Section14PlusDiscEntInv
public import SymPlGH.Paper.Section14PlusDiscFamilyEntId
public import SymPlGH.Paper.Section14PlusDiscFamilyEntTarget
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent

/-! # The typed letters of an identity string at the old slots of a moved front -/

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

theorem Record.entSim_idPorts_of_entry
    (hread : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j →
      U x → ∀ a : Fin RT.letters, (𝐭 (Cat.pws r.program ps))[j]? = some a → 𝐄 (𝐌 x) a) :
    𝐄𝐒 (Cat.idPorts r.program ps) o l := by
  intro x a hx ha
  obtain ⟨j,he,hw⟩ := idPorts_entry Cat r.program ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨ho,hi⟩ := identsLetter_tgt Cat r.program ps o j z hz
  exact ⟨a, hread _ _ ho hi hx a hw, rfl⟩

theorem Record.entSim_idPorts_discInsAt
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Disc Letter (Section14Composite.Piece P)} (hi : DiscInsAt 𝐊 d F σ)
    (hpiece : PieceHyps Cat r.program dimE) (hv : F.Valid 𝐊) (hd : PartsDen Cat r.program (F.term 𝐊))
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 F) oD iD vD l) (hw : Cat.pws r.program ps = d.front 𝐊)
    (hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j → U x →
      ((runTgt 𝐖 (𝐅 F) oD)[σ j]?).map Prod.fst = some (𝐌 x)) :
    𝐄𝐒 (Cat.idPorts r.program ps) o l := by
  refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx a ha => ?_
  rw [hw] at ha
  exact typed_target_of_discInsAt hσ hi hpiece hv hd hp (hm x j h1 h2 hx) ha


theorem Record.entSim_idPorts_bodyInsAt
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Body Letter (Section14Composite.Piece P)} (hi : BodyInsAt 𝐊 d F σ)
    (hpiece : PieceHyps Cat r.program dimE) (hv : F.Valid 𝐊) (hd : PartsDen Cat r.program (F.term 𝐊))
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 F) oD iD vD l) (hw : Cat.pws r.program ps = d.front 𝐊)
    (hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j → U x →
      ((runTgt 𝐖 (𝐅 F) oD)[σ j]?).map Prod.fst = some (𝐌 x)) :
    𝐄𝐒 (Cat.idPorts r.program ps) o l := by
  refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx a ha => ?_
  rw [hw] at ha
  exact typed_target_of_bodyInsAt hσ hi hpiece hv hd hp (hm x j h1 h2 hx) ha


end SymPlGH.Paper.Section14Record
