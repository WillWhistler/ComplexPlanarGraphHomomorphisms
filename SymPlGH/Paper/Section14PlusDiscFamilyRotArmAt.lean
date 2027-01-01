module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14PlusDiscFamilyWireChiEnds
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTop
public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocks

/-!
# The second port band at one wrap (Lemma 14.47)

Split the dual ports before and after the port of the wrap. The text
move at the corresponding global position is the move from the cup to
the left identity of this wrap. The reflected position of its right
identity is reached from the same cup letter without any move.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {q : ℕ × Bool}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {ρ : H} {c : CExpr P.R.signature} {yT yD : List (Fin d)} {o i vbT vbD j : ℕ} {l l' : H}
  {Δ : Disc Letter (Section14Composite.Piece P)} {J : CExpr P.R.signature}
  {oR oL : Option (RotSide P)} {c₁ : List Item} {pre suf : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) ρ c yD
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐐" => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐮" => (Cat.pws ws pre).map P.X.letterOf
local notation "𝐯" => (Cat.pws ws suf).map P.X.letterOf
local notation "𝐤" => (Cat.pws ws pre).length + j
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (𝐩))
local notation "𝐀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐘)
local notation "𝐃" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐘))
local notation "𝐁" => flatten Cat ws (Disc.term 𝐊 Δ)
local notation "𝐂" => CExpr.tensor 𝐢₀ (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐘))
local notation "𝐈" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) 𝐃
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (rotWrap Cat ws oR oL q Δ))
local notation "𝐚" => o + leafCount 𝐂 + leafCount 𝐈
local notation "𝐳" => vbD + nVars 𝐂 + nVars 𝐈
local notation "𝐜" => (o + leafCount 𝐢₀ + 2 * j,0)
local notation "𝐋" => ((𝐚) + j,0)
local notation "𝐑" => ((𝐚) + leafCount 𝐀 + leafCount 𝐁 + (𝐧 - 1 - j),0)

/-- The two images of the cup with the arm move read at the text position. -/
theorem rotArm_at
    (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) (hq : q.1 < Cat.n1 ws) (hW : Cat.WordsListed ws)
    (hpos : PosAtL 𝐨 ρ c 𝐄 o i vbD l') (hb : inLen 𝐖 𝐁 = (𝐩).length)
    (hB : 𝐨 𝐁 = (wordPerm T.σ 𝐯)⁻¹ * 𝐨 J * wordPerm T.σ 𝐯)
    (hl : l' = permLift ((wordPerm T.σ 𝐮)⁻¹) l)
    (htop : 𝐫 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      𝐫 𝐁 yD ((𝐳) + nVars 𝐀) (permLift (𝐨 𝐃) l')) (hj : j < 𝐧) :
    𝐰 𝐜 𝐋 (𝐦 𝐐 (.tensor J 𝐏) l yT vbT (𝐤)) ∧ 𝐰 𝐜 𝐑 1 := by
  obtain ⟨hQ,hP⟩ := rotArm_port_block Cat ws T hσ c₁ hs
  have hY : Cat.Listed 𝐘 := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
      using PlusCatalogue.portWordAt_listed hW q
  have hw : j < ((𝐘).map P.X.letterOf).length := by simpa [PlusCatalogue.pws] using hj
  have he := rotArm_eq T code act P.X 𝐖 hact hQ (bandIds_in Cat ws P.X _ hY) hP
    (rotOut_D T P.X hσ hY) hB hl (rotPos_idFree Cat ws _) (bandIds_free Cat ws _) hw htop
  rw [List.length_map] at he
  rw [he]
  exact rotWrap_wirePoints hact hq hW hpos hb hj

/-- The permutation of the entire second band reduces to the arm move on this interval. -/
theorem rotArm_at_band2 (Dd : CExpr P.R.signature)
    (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) (hq : q.1 < Cat.n1 ws) (hW : Cat.WordsListed ws)
    (hpos : PosAtL 𝐨 ρ c 𝐄 o i vbD l') (hb : inLen 𝐖 𝐁 = (𝐩).length)
    (hB : 𝐨 𝐁 = (wordPerm T.σ 𝐯)⁻¹ * 𝐨 J * wordPerm T.σ 𝐯)
    (hl : l' = permLift ((wordPerm T.σ 𝐮)⁻¹) l)
    (htop : 𝐫 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      𝐫 𝐁 yD ((𝐳) + nVars 𝐀) (permLift (𝐨 𝐃) l')) (hj : j < 𝐧) :
    𝐰 𝐜 𝐋 (movesPerm (𝐬 l (.comp (.tensor 𝐐 (.tensor J 𝐏)) Dd) vbT yT (𝐤))) ∧
    𝐰 𝐜 𝐑 1 := by
  have hQ := (rotArm_port_block Cat ws T hσ c₁ hs).1
  have hk : 𝐤 < inLen 𝐖 𝐐 := by
    rw [← length_inLettersC P.X, hQ]
    simp only [List.length_append, List.length_map, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    omega
  rw [srcMoves, movesPerm_srcMoves_tensor_occless hact _ (occless_idPorts Cat ws _) _ _ hk]
  exact rotArm_at hact hσ hs hq hW hpos hb hB hl htop hj

/-- Every active letter belongs to a nonempty port. This includes the convention that
an empty list of ports is replaced by a single wrap of width zero. -/
theorem rotArm_position (Cat : PlusCatalogue P) (ws : WordProgram) (c₁ : List Item) {k : ℕ}
    (hk : k < (portLens 𝐖 (Cat.ports ws c₁)).sum) :
    ∃ pre q suf j, rotPorts Cat ws c₁ = pre ++ q :: suf ∧ j < 𝐧 ∧ k = 𝐤 := by
  have hh : k < (Cat.pws ws (rotPorts Cat ws c₁)).length := by
    rw [rot_pws_rotPorts, PlusCatalogue.pws, List.length_flatMap]
    change k < (portLens 𝐖 (dualPorts (Cat.ports ws c₁))).sum
    rwa [portLens_dualPorts, List.sum_reverse]
  have hd := List.getElem?_eq_getElem hh
  obtain ⟨i, q, hq, j, hj, he⟩ :=
    getElem?_flatMap_some (portWordAt 𝐖) (rotPorts Cat ws c₁) k _ hd
  refine ⟨(rotPorts Cat ws c₁).take i, q, (rotPorts Cat ws c₁).drop (i+1), j, ?_,
    (List.getElem?_eq_some_iff.mp hj).1, he⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- The leading part of the second band for all letter positions, from the
placement and image data of one wrap per port. -/
theorem rotArm_hw (key left : ℕ → ℕ × ℕ)
    (hact : ∀ t, act t 1 = 1)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws)
    (h : ∀ pre q suf, rotPorts Cat ws c₁ = pre ++ q :: suf → q.1 < Cat.n1 ws ∧
      ∃ Δ o i vbD l', PosAtL 𝐨 ρ c (flatten Cat ws (Disc.term 𝐊 (rotWrap Cat ws oR oL q Δ))) o i vbD l' ∧
        inLen 𝐖 𝐁 = (𝐩).length ∧
        𝐨 𝐁 = (wordPerm T.σ 𝐯)⁻¹ * 𝐨 J * wordPerm T.σ 𝐯 ∧
        l' = permLift ((wordPerm T.σ 𝐮)⁻¹) l ∧
        𝐫 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
          𝐫 𝐁 yD ((𝐳) + nVars 𝐀) (permLift (𝐨 𝐃) l') ∧
        ∀ j < 𝐧, key (𝐤) = 𝐜 ∧ left (𝐤) = 𝐋) :
    ∀ k < (portLens 𝐖 (Cat.ports ws c₁)).sum,
      𝐰 (key k) (left k) (𝐦 𝐐 (.tensor J 𝐏) l yT vbT k) := by
  intro k hk
  obtain ⟨pre,q,suf,j,hs,hj,rfl⟩ := rotArm_position Cat ws c₁ hk
  obtain ⟨hq,Δ,o,i,vbD,l',hpos,hb,hB,hl,htop,hm⟩ := h pre q suf hs
  rw [(hm j hj).1, (hm j hj).2]
  exact (rotArm_at hact hσ hs hq hW hpos hb hB hl htop hj).1


end SymPlGH.Paper.Section14Record
