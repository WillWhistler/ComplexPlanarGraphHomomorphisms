module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCap
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCapSlot
public import SymPlGH.Paper.Section14PlusDiscFamilyEntPerm
public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront
public import SymPlGH.Paper.Section14PlusDiscFamilySyncFront

/-! # Typed entries at the final cap and identity of a rotation -/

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


variable {rs : List (ℕ × Bool)} {G d : Disc Letter (Section14Composite.Piece P)} {Y R' : Word}
    {pp : Section14Composite.Piece P}
local notation "𝐰" => Cat.pws r.program ps
local notation "𝐪" => Section14Composite.leafPorts Cat r.program 𝐰
local notation "𝐝" => Disc.pairing G [] Y R' pp

theorem Record.entSim_rotZ
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) =
      RT.dual (T.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hi : DiscInsAt 𝐊 d 𝐝 σ)
    (hpiece : PieceHyps Cat r.program dimE) (hv : 𝐝.Valid 𝐊) (hd : PartsDen Cat r.program (𝐝.term 𝐊))
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 𝐝) oD iD vD l) (hcap : pp.expr = Cat.capPorts r.program 𝐪)
    (hw : Cat.pws r.program (rs ++ ps) = d.front 𝐊) (hl : Cat.Listed 𝐰)
    (hm : ∀ x j, capGroupIndex (portLens 𝐖 ps) o x = some j → U x →
      𝐌 x = (oD + leafCount (𝐅 G) + 1 + capSlotBase Cat r.program 𝐪 j, 0))
    (hr : ∀ (x : ℕ × ℕ) j, o + leafCount (Cat.capPorts r.program ps) ≤ x.1 →
      identsLetter (portLens 𝐖 (rs ++ ps)) (x.1 - (o + leafCount (Cat.capPorts r.program ps))) x.2 = some j →
      U x → ((runTgt 𝐖 (𝐅 𝐝) oD)[σ j]?).map Prod.fst = some (𝐌 x)) :
    𝐄𝐒 (.tensor (Cat.capPorts r.program ps) (Cat.idPorts r.program (rs ++ ps))) o l := by
  refine Record.entSim_tensor ?_ (Record.entSim_idPorts_discInsAt hσ hi hpiece hv hd hp hw hr)
  have hp' : PosAtL 𝐨 1 𝐜𝐃 (CExpr.comp (𝐅 G) (.tensor (Cat.idPorts r.program [])
      (.tensor pp.expr (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))))) oD iD vD l := hp
  rw [hcap] at hp'
  have hc := hp'.compR.tens_r.tens_l
  have hout : 𝐨 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')) =
      𝐨 (Cat.idPorts r.program (rs ++ ps)) := discInsAt_idPorts_out (r:=r) hσ hi hw hv hd
  rw [hout] at hc
  intro x a hx ha
  obtain ⟨j, b, hj,hb,he⟩ := capPorts_entry Cat r.program hσ hdualL hds ha
  refine ⟨b,?_,he⟩
  rw [hm x j hj hx]
  exact capSlot_entry hl hc hb


end SymPlGH.Paper.Section14Record
