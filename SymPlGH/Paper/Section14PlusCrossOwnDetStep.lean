module

public import SymPlGH.Paper.Section14PlusCrossOwnDetBase
public import SymPlGH.Paper.Section14PlusCrossOwnDetWrap
public import SymPlGH.Paper.Section14PlusDetachedCrossInv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed r.program) (hB : Backward r.program) (wl : ℕ → Word)
  (hf : Cat.flat r.program = flatD wl r.program) (ha : Cat.flatAddr r.program = flatAddrD wl r.program)

local notation "𝐁" => blocksW Cat r.program
local notation "𝐃" b:arg => flatten Cat r.program (Disc.term 𝐊 b)
local notation "𝐪" => (Cat.flatAddr r.program p, b)
local notation "𝐫𝐬" => refsCut Cat r.program (p + 1) p b cuts

include hσ hW hB hf ha

/-- The lift of a newly introduced block of the cut word, at its own start. -/
theorem Record.detCrossLift_new (s : Bool) (D : Disc Letter 𝐀) {o p : ℕ} (b : Bool) (cuts : List ℕ)
    (hp : p < r.program.length) {iT vbT : ℕ} {l : H}
    (hcup : PosAtL 𝐎 1 (Record.plusD Cat K r) (.cup 𝐪) o iT vbT l) :
    Record.DetCrossLift Cat K r T ((crossWraps Cat r.program s 𝐫𝐬 D).term 𝐊)
      (crossWrapsE Cat r o p b cuts) l := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have hj' := List.mem_range.mp hj
  simp only [bandKeyStart_wrapBlockKey Cat K r wl hf ha hB hp o b cuts hj',
    crossOwn_prefix Cat r T hσ hW s D _ _ hj'.le]
  have hpre := crossOwn_blocks_length Cat r (𝐫𝐬.take j)
    (fun q hq => refsCut_lt Cat r.program hB _ _ _ _ hp q (List.mem_of_mem_take hq))
  have hport : 𝐁 𝐫𝐬 = portWordAt 𝐖 𝐪 := pws_refsCut hB _ _ _ _ hp
  have hword := (crossOwn_blocks_split Cat r 𝐫𝐬 j).trans hport
  refine ⟨_, _, _, _, hcup, ?_⟩
  rw [← hword, ← hpre, bandRow_cupDrop hσ]

local notation "𝐘d" => (Cat.flatAddr r.program p, !b)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort r.program s false)) (.cup 𝐪)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight r.program s false [𝐪]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity 𝐪) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)

set_option maxHeartbeats 1200000 in
/-- A crossing creates the rows of its cut string and keeps those of its subtree. -/
theorem Record.detPartLift_crossing (s : Bool) {o p : ℕ} (b : Bool) (cuts : List ℕ)
    (hp : p < r.program.length)
    {cj : CExpr P.R.signature} {D : Disc Letter 𝐀} {es : List GeomEntry}
    (hc : Record.DetPartLift Cat K r T cj D (o + 16) es) :
    Record.DetPartLift Cat K r T 𝐭𝐦 (crossWraps Cat r.program s 𝐫𝐬 D) o
      (crossWrapsE Cat r (o + 1) p b cuts ++ prefE (p36WrapSteps 𝐫𝐬.length) es) := by
  intro iT vbT l hT
  have hport : 𝐁 𝐫𝐬 = portWordAt 𝐖 𝐪 := pws_refsCut hB _ _ _ _ hp
  have hT3 := hT.compR.compR.tens_r.tens_l
  have eo : o + leafCount 𝐂₁ + leafCount 𝐂₂ + leafCount (CExpr.identity (S := P.R.signature) 𝐪) = o + 16 := by
    simp only [leafCount, leafCount_crossRight1]
  rw [eo] at hT3
  obtain ⟨hout,hsub⟩ := hc _ _ _ hT3
  constructor
  · change 𝐎 𝐭𝐦 = 𝐎 (𝐃 (crossWraps Cat r.program s 𝐫𝐬 D))
    rw [outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, out_dualPort (q := 𝐪) hσ,
      hout, crossOwn_out Cat r T hσ hW, hport, outPC_identity]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Record.detCrossLift_new Cat K r T hσ hW hB wl hf ha s D b cuts hp hT.compL.tens_r e he
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      change bandTLift Cat K r T _ _
        (tLift 𝐨 ((crossWraps Cat r.program s 𝐫𝐬 D).term 𝐊) (p36WrapSteps 𝐫𝐬.length ++ u.1) l)
      rw [crossOwn_inner Cat r T hσ hW, hport, ← lift_dualPort hσ]
      exact hsub u hu


end SymPlGH.Paper.Section14Record
