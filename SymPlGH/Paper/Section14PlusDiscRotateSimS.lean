module

public import SymPlGH.Paper.Section14PlusDiscRotateSim
public import SymPlGH.Paper.Section14PlusDiscFamilyRotThirdS

/-!
# A rotation simulated by its disc up to the cups placed later (Section 14.10, Lemma 14.47)

Cups placed later in the disc of a rotation go into the disc of its node (through the wraps) and widen the identities
after the pairing. Written out, the pairing is `F ; (1 ⊗ cap ⊗ 1_R')` with `F` the wraps of the disc of the node with its
cups and `R'` the widened identities. With the node simulated by its disc up to its places `σa`, agreeing with the places
`σ` of the target of the rotation (the letters of the ports stay, the rest moves as the target), the rotation is
simulated by its disc up to the places `σ` (`nodeSimS_rotate`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD iD vbD : ℕ} {l : H} {J : CExpr P.R.signature} {c₁ c₂ : List Item}
  {da : Disc Letter (Section14Composite.Piece P)} {rs : List (ℕ × Bool)} {σ σa : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐰'" => WireMove T code act 𝐢 𝐨 P.X 𝐖 passes 1 cD yD
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐫𝐬" => Cat.ports ws c₂
local notation "𝐔" => Cat.cupPorts ws (dualPorts 𝐩𝐬)
local notation "𝐐" => Cat.idPorts ws (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts ws 𝐩𝐬
local notation "𝐋" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws 𝐩𝐬) (Cat.idPorts ws (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐄" => CExpr.comp 𝐔 (.comp 𝐋 𝐙)
local notation "𝐥𝐬" => rotateLens Cat ws c₁
local notation "𝐅𝐜" => flatten Cat ws (Disc.term 𝐊 (wrapItems Cat ws da c₁))
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐩𝐬)
local notation "𝐙'" => CExpr.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws rs))
local notation "𝐃" => CExpr.comp 𝐅𝐜 𝐙'
local notation "𝐨𝐌" => o + leafCount 𝐔
local notation "𝐯𝐌" => vb + nVars 𝐔
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐌 + leafCount 𝐐)).length
local notation "𝐦'" => (runTgt 𝐖 (𝐅 da) 0).length
local notation "𝐨'" => oD + leafCount 𝐅𝐜 + 1

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

include hσ in
/-- **The output of the wraps of a rotation is that of the pairing after them**, the widened identities having the
output of the rest and the ports. -/
theorem rotate_pair_outS (hW : Cat.WordsListed ws) (hJo : 𝐨 (𝐅 da) = 𝐨 J)
    (hj : 𝐨 J = 𝐰 (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬)) (hoR : 𝐨 (Cat.idPorts ws rs) = 𝐰 (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬)) :
    𝐨 𝐅𝐜 = 𝐨 𝐙' := by
  have h0 : 𝐨 (Cat.idPorts ws []) = 1 := rotOut_empty T P.X Cat ws
  rw [wrapItems_out hσ hW da, hJo, hj, wrapWord_eq_dual, rotOut_dual T P.X hσ, outPC_tensor, outPC_tensor,
    outPC_capPorts, h0, hoR, wordPerm_map_append, wordPerm_map_append]
  simp only [discLetters]
  group

include hσ in
/-- **A rotation simulated by its disc up to the cups placed later.** As `nodeSim_rotate`, with the disc of the node
`da` (after its cups) simulating the node up to its places `σa`, the identities after the pairing widened to `rs`, the
target of the rotation read at the places `σ`: the letters of the ports of the node stay (`hσa₁`), its other target
letters move as the target of the rotation (`hσa₂`), and the letters of the ports after the rest move past the letters
of the cups placed in the disc of the node (`hσR`). -/
theorem nodeSimS_rotate
    (ht : PosAt cT 𝐄 o i vb) (hp : PosAtL 𝐨 1 cD 𝐃 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hJ : NodeSimS T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD σa J (𝐅 da) (𝐨𝐌 + leafCount 𝐐)
      (compressedBase 𝐅𝐜 (p36WrapSteps c₁.length) oD) (𝐯𝐌 + nVars 𝐐) vbD (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hJin : inLen 𝐖 J = 0) (hda : inLen 𝐖 (𝐅 da) = 0)
    (hJo : 𝐨 (𝐅 da) = 𝐨 J) (hj : 𝐨 J = 𝐰 (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬))
    (hoR : 𝐨 (Cat.idPorts ws rs) = 𝐰 (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬))
    (hr2 : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hnm : 𝐧 ≤ 𝐦)
    (hσa₁ : ∀ j < 𝐧, σa j = j) (hσa₂ : ∀ j, 𝐧 ≤ j → j < 𝐦 → σa j = 𝐧 + σ (j - 𝐧))
    (hσR : ∀ j < 𝐧, σ (𝐦 - 𝐧 + j) = 𝐦' - 𝐧 + j) (hnm' : 𝐧 ≤ 𝐦')
    (hσr : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σ j < rs.length)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) o x = some j → U x →
      lm x = rotateKey 𝐅𝐜 𝐥𝐬 oD j)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), 𝐨𝐌 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐌) x.2 = some j → U x → lm x = rotateLeft 𝐅𝐜 𝐥𝐬 oD j)
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), 𝐨𝐌 + leafCount 𝐐 + leafCount J ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (𝐨𝐌 + leafCount 𝐐 + leafCount J)) x.2 = some i →
      U x → lm x = rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - i))
    (hc : ∀ x j, capGroupIndex (portLens 𝐖 𝐩𝐬) (𝐨𝐌 + leafCount 𝐋) x = some j → U x →
      lm x = (𝐨' + capSlotBase Cat ws 𝐪𝐬 j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐌 + leafCount 𝐋 + leafCount (Cat.capPorts ws 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (𝐨𝐌 + leafCount 𝐋 + leafCount (Cat.capPorts ws 𝐩𝐬))) x.2 = some j →
      U x → ((runTgt 𝐖 𝐃 oD)[σ j]?).map Prod.fst = some (lm x)) :
    NodeSimS T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD σ 𝐄 𝐃 o oD vb vbD l l := by
  have hls : 𝐧 = 𝐥𝐬.sum := portLens_sum_rotateLens
  have hF : PosAtL 𝐨 1 cD 𝐅𝐜 oD (iD + 1) vbD l := hp.compL
  have htopJ : 𝐫 J yT (𝐯𝐌 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 (𝐅 da) yD vbD (permLift (𝐨 𝐏) l) := hJ.top
  have hw := rotate_hw (passes := passes) (cD := cD) hσ hact hone hW hF hda hJo htopJ
  have hright0 := rotate_hright (passes := passes) (cD := cD) (code := code) (yD := yD) hσ hact hW hF hda
  have hleft : ∀ j < 𝐧, ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[j]? = some (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) :=
    fun j hj => wrapItems_tgt_left hW da c₁ oD j (hls ▸ hj)
  have hmid : ∀ j < 𝐦, ∀ z, ((runTgt 𝐖 (𝐅 da) (compressedBase 𝐅𝐜 (p36WrapSteps c₁.length) oD))[σa j]?).map
      Prod.fst = some z → ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + j)]? = some z := by
    intro j hj z h
    have h' := wrapItems_tgt_mid hW da c₁ oD (σa j) z h
    rw [← hls] at h'
    have he : tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + j) = 𝐧 + σa j := by
      unfold tensorσ
      split_ifs with hlt
      · rw [hσa₁ j (by omega)]; rfl
      · rw [hσa₂ j (by omega) hj, show 𝐧 + j - 2 * 𝐧 = j - 𝐧 by omega]; omega
    rw [he]; exact h'
  have hright : ∀ j < 𝐧, ∃ z, ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + 𝐦 + j)]? =
      some z ∧ 𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - j)) z 1 := by
    intro j hj
    have he : tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + 𝐦 + j) = 𝐧 + 𝐦' + j := by
      unfold tensorσ
      rw [if_neg (by omega), show 𝐧 + 𝐦 + j - 2 * 𝐧 = 𝐦 - 𝐧 + j by omega, hσR j hj]
      omega
    rw [he, hls]; exact hright0 j (hls ▸ hj)
  have hin := rotThird_inputS (o := 𝐨𝐌) hJ (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hQ hP hleft hmid hright
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐢) (X := P.X) (ws := 𝐖)
    (passes := passes) (y := yD)
  have hr1 := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩𝐬)
  have hn : 𝐪𝐬.length = 𝐧 := length_leafPorts_pws Cat ws 𝐩𝐬
  have hb3 := rotPorts_band3_groupedS (yT := yT) (vbT := 𝐯𝐌) (lT := l) hpair hact hr1 hr2 hn hσr hc hid hin
  have hb1 := rotate_band1 (l := l) (c₂ := c₂) hact hJin (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hcup hQ hP
    (fun j hj => hw j (hls ▸ hj))
  have hU := TSideSim.wireCups (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) (passes := passes)
    (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T) ht.compL hact
    (rotateKey 𝐅𝐜 𝐥𝐬 oD) hcup
  have hZt := TSideSim.wireCapTensor (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l)
    (passes := passes) (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T)
    ht.compR.compR hact (fun j => (𝐨' + capSlotBase Cat ws 𝐪𝐬 j, 0)) hc
  have hJT : TSideSim T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD J (𝐨𝐌 + leafCount 𝐐) (𝐯𝐌 + nVars 𝐐)
      (permLift (𝐨 𝐏) l) := ⟨hJ.bands, hJ.leaves⟩
  have hL := TSideSim.tensor (TSideSim.wireIds ht.compR.compL.tens_l)
    (TSideSim.tensor hJT (TSideSim.wireIds ht.compR.compL.tens_r.tens_r))
  refine NodeSimS.ofTSide (TSideSim.comp hU (TSideSim.comp hL hZt hb3) hb1) ?_ ?_ ?_
  · intro j x hx _
    rw [show runSrc 𝐖 𝐄 o = runSrc 𝐖 𝐔 o from rfl, runSrc_cupPorts] at hx
    simp at hx
  · intro k x hx hu
    simp only [runTgt, runTgt_capPorts Cat ws, List.nil_append] at hx
    exact rotThird_tgtS hid k x hx hu
  · change 𝐫 𝐄 yT vb l = 𝐫 𝐃 yD vbD l
    have hZ : Occless 𝐙 := ⟨occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hZ' : Occless 𝐙' := ⟨occless_idPorts Cat ws _, occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hoP : (𝐰 (wrapWord Cat ws c₁))⁻¹ = 𝐨 𝐏 := by
      rw [wrapWord_eq_dual, rotOut_dual T P.X hσ, inv_inv, outPC_idPorts]; rfl
    rw [rotTop_free hact (occless_cupPorts Cat ws _).occFree,
      rotTop_post hact hone hZ.occFree (rotTops_text_out Cat ws T hσ J 𝐩𝐬 𝐫𝐬 hj),
      rotTop_tensR hact hone (occless_idPorts Cat ws _).occFree (rotArm_idPorts_eq Cat ws T _),
      rotTop_tensL hact (occless_idPorts Cat ws _).occFree,
      rotTop_post hact hone hZ'.occFree (rotate_pair_outS hσ hW hJo hj hoR),
      wrapItems_top hσ code act hact hone hW da yD vbD c₁ l, hoP]
    exact htopJ

end SymPlGH.Paper.Section14Record
