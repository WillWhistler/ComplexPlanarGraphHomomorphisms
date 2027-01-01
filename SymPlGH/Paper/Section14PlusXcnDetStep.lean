module

public import SymPlGH.Paper.Section14PlusXcnDetHelpers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)


local notation "𝐁" => blocksW Cat r.program
local notation "𝐘" rs:arg j:arg => Cat.pws r.program [blockPort Cat r.program (List.getD rs j (0,false))]

variable (hB : Backward r.program) (wl : ℕ → Word)
  (hf : Cat.flat r.program = flatD wl r.program) (ha : Cat.flatAddr r.program = flatAddrD wl r.program)

include hB hf ha

local notation "𝐪" => (Cat.flatAddr r.program p, b)
local notation "𝐫𝐬" => refsCut Cat r.program (p + 1) p b cuts
local notation "𝐘d" => (Cat.flatAddr r.program p, !b)
local notation "𝐂₁" => CExpr.tensor (S := P.R.signature) (.identity (Cat.colourPort r.program s false)) (.cup 𝐪)
local notation "𝐂₂" => CExpr.tensor (S := P.R.signature) (Cat.crossRight r.program s false [𝐪]) (.identity 𝐘d)
local notation "𝐂₃" => CExpr.tensor (S := P.R.signature) (.identity 𝐪) (.tensor cj (.identity 𝐘d))
local notation "𝐭𝐦" => CExpr.comp 𝐂₁ (.comp 𝐂₂ 𝐂₃)


set_option maxHeartbeats 1200000 in
/-- A crossing records each block of its cup at the corresponding wrap, preserving all child images. -/
theorem Record.detPartCup_crossing (s : Bool) {o p : ℕ} (b : Bool) (cuts : List ℕ)
    (hp : p < r.program.length)
    {cj : CExpr P.R.signature} {D : Disc Letter 𝐀} {es : List GeomEntry}
    {ic : List Step → ℕ × ℕ → Option DImg}
    (hc : Record.DetPartCup Cat K r cj D (o + 16) ic es) :
    Record.DetPartCup Cat K r 𝐭𝐦 (crossWraps Cat r.program s 𝐫𝐬 D) o
      (fun pre => detCrossImg Cat r.program s 𝐪 𝐫𝐬 pre o (leafCount cj) (ic (pre ++ p36WrapSteps 𝐫𝐬.length)))
      (crossWrapsE Cat r (o + 1) p b cuts ++ prefE (p36WrapSteps 𝐫𝐬.length) es) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    have hk' := List.mem_range.mp hk
    have hpre := crossOwn_blocks_length Cat r (𝐫𝐬.take k)
      (fun q hq => refsCut_lt Cat r.program hB _ _ _ _ hp q (List.mem_of_mem_take hq))
    have hport : 𝐁 𝐫𝐬 = portWordAt 𝐖 𝐪 := pws_refsCut hB _ _ _ _ hp
    simp only [Record.DetCupImg, bandKeyStart_wrapBlockKey Cat K r wl hf ha hB hp (o+1) b cuts hk', ← hpre]
    refine ⟨𝐪, ?_, Cat.flatAddr_lt _ _ hp, crossWraps_sub_cup Cat r.program s D _ k hk', ?_⟩
    · rw [leavesFrom, leavesFrom]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · intro j hj
      obtain ⟨hlt,hw,hlens⟩ := detCup_block Cat r 𝐫𝐬 k j hk' hj
      refine ⟨by rw [← hport]; exact hw, fun pre => ?_⟩
      simp only [detCrossImg, ← hport, hlt, ite_true, crossBlockImg, hlens, hk', Bool.false_eq_true, ite_false]
  · refine Record.DetPartCup.under Cat K r hc (p36WrapSteps 𝐫𝐬.length) ?_
      (fun q => crossWraps_sub_inner Cat r.program s D q _) ?_ e he
    · intro z hz
      simp only [leavesFrom, List.mem_append, leafCount, leafCount_crossRight1]
      exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
    · intro pre x h₁ h₂
      exact detCrossImg_inner_eq h₁ h₂


end SymPlGH.Paper.Section14Record
