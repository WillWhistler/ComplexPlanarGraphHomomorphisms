module

public import SymPlGH.Paper.Section14PlusDiscRotChildOut
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalfS
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalvesS

/-!
# The port half at the paired disc of a map of a rotated form with cups placed later (Section 14.10, Lemma 14.47)

After later insertions of cups, the disc of a map of a rotated form is its part `𝐌` before the final pairing followed
by the final pairing with the actual trailing identities `rs`; the child is read through its own index map `σJ` and
the trailing identities through `σ` (`RotPortsHalfS`). The arms of the wraps are read at the part `𝐌` as placed in the
disc text (`rotArms_splitM`, `rotArms_inputsM`), and the port half follows from `rotPortsHalf_of_groupedS`
(`rotPortsHalf_plusTS`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

set_option quotPrecheck false
set_option hygiene false

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)} {o i vb oD iD vbD : ℕ} {l : H}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {J G : CExpr P.R.signature} {Lw : List (ℕ × Bool)}


local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐰" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 1 cD yD
local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐫𝐬" => Cat.ports ws c₂
local notation "𝐒" => Cat.idPorts ws Lw
local notation "𝐔" => Cat.cupPorts ws (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts ws 𝐩𝐬
local notation "𝐐" => Cat.idPorts ws (dualPorts 𝐩𝐬)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws 𝐩𝐬) (Cat.idPorts ws (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE ws J G Lw 𝐩𝐬 𝐫𝐬
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐌" => flatten Cat ws (Disc.term 𝐊 (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ))
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))
local notation "𝐉" => flatten Cat ws (Disc.term 𝐊 dJ)
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss (rotPorts Cat ws c₁)) vbD
local notation "𝐨𝐉" => rotMidChildBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ oD
local notation "𝐟" => rotCupImage Cat ws oR oL ss dJ c₁ c₂ oD
local notation "𝐠" => rotLeftImage Cat ws oR oL ss dJ c₁ c₂ oD
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐩𝐬)
local notation "𝐫𝐫" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬)
local notation "𝐑𝐄" => rotPortEntries Cat ws oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (𝐨𝐁 + leafCount G) 𝐨𝐂 (𝐨𝐂 + leafCount 𝐐 + leafCount J) 𝐨𝐙 (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬))

local notation "𝐦𝐯" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰ρ" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 1 cD yD
local notation "𝐍" => (portLens 𝐖 (Cat.ports ws c₁)).sum
local notation "𝐃'" rs:arg => CExpr.comp 𝐌 (.tensor (Cat.idPorts ws [])
  (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws rs)))

section Arms

variable {q : ℕ × Bool} {pre suf : List (ℕ × Bool)} {j : ℕ} {vbT : ℕ}

/-- The arm at a wrap and the two images of its cup, from the part before the final pairing as placed in the text. -/
theorem rotArms_splitM (hpM : PosAtL 𝐨 1 cD 𝐌 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hJo : 𝐨 𝐉 = 𝐨 J)
    (hl : RotTopLabels code (𝐌).varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (htJ : rotTop code act 𝐢 𝐨 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      rotTop code act 𝐢 𝐨 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l))
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) (hj : j < (portWordAt 𝐖 q).length) :
    𝐰ρ (𝐟 ((Cat.pws ws pre).length + j)) (𝐠 ((Cat.pws ws pre).length + j))
        (𝐦𝐯 𝐐 (.tensor J 𝐏) l yT vbT ((Cat.pws ws pre).length + j)) ∧
      𝐠 ((Cat.pws ws pre).length + j) =
        (rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD +
          leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
            (rotSideColours Cat oR ++ rotSideColours Cat oL)))
            (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q])))) +
          leafCount (CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q))
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q]))))) + j,
          0) ∧
      𝐰ρ (𝐟 ((Cat.pws ws pre).length + j))
        (rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD +
          leafCount (CExpr.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
            (rotSideColours Cat oR ++ rotSideColours Cat oL)))
            (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q])))) +
          leafCount (CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q))
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q]))))) +
          leafCount (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))) +
          leafCount (flatten Cat ws (Disc.term 𝐊 (rotEdgeInside Cat ws oR oL ss pre suf dJ))) +
          ((portWordAt 𝐖 q).length - 1 - j), 0) 1 := by
  obtain ⟨i', hw⟩ := hpM.rotLift_mid hσ hW hs
  have hq' := hq q (by rw [hs]; simp)
  have hlen := rotInLen_at hW hw hc
  have hB := rotLift_inside_out hσ hW oR oL ss pre suf hJo
  have htop := rotTops_arm Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ hs hl htJ
  obtain ⟨h₁, h₂⟩ := rotArm_at hact hσ hs hq' hW hw hlen hB rfl htop hj
  obtain ⟨e₁, e₂⟩ := rotImages_split Cat ws oR oL ss dJ c₁ c₂ oD hW hs j hj
  rw [e₁, e₂]
  exact ⟨h₁, rfl, h₂⟩

/-- The arm moves and the three target intervals of the part before the final pairing, as placed in the text. -/
theorem rotArms_inputsM (hpM : PosAtL 𝐨 1 cD 𝐌 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hJo : 𝐨 𝐉 = 𝐨 J)
    (hl : RotTopLabels code (𝐌).varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (htJ : rotTop code act 𝐢 𝐨 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      rotTop code act 𝐢 𝐨 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l))
    {m : ℕ} (hm : m = (runTgt 𝐖 𝐉 𝐨𝐉).length) :
    (∀ k < 𝐍, 𝐰ρ (𝐟 k) (𝐠 k) (𝐦𝐯 𝐐 (.tensor J 𝐏) l yT vbT k)) ∧
    (∀ j < 𝐍, ((runTgt 𝐖 𝐌 oD).map Prod.fst)[j]? = some (𝐠 j)) ∧
    (∀ j z, ((runTgt 𝐖 𝐉 𝐨𝐉)[j]?).map Prod.fst = some z →
      ((runTgt 𝐖 𝐌 oD).map Prod.fst)[𝐍 + j]? = some z) ∧
    (∀ j < 𝐍, ∃ z, ((runTgt 𝐖 𝐌 oD).map Prod.fst)[𝐍 + m + j]? = some z ∧ 𝐰ρ (𝐟 (𝐍 - 1 - j)) z 1) := by
  constructor
  · intro k hk
    obtain ⟨pre, q, suf, j, hs, hj, rfl⟩ := rotArm_position Cat ws c₁ hk
    exact (rotArms_splitM hpM hact hone hσ hW hc hq hJo hl htJ hs hj).1
  · exact rotEdge_inputs Cat ws oR oL ss dJ oD c₁ hW 𝐟 𝐠 (fun a b => 𝐰ρ a b 1) hm
      (fun _ _ _ hs _ hj => (rotArms_splitM hpM hact hone hσ hW hc hq hJo hl htJ hs hj).2)

end Arms

variable {σ σJ : ℕ → ℕ} {rs : List (ℕ × Bool)}

/-- **The port half at the paired disc of a map of a rotated form with cups placed later**: the disc in the text is the
part `𝐌` before the final pairing followed by the final pairing with the actual trailing identities `rs`; the disc of
the map of the form is simulated through its index map `σJ`, matching the disc of the map of the form inside the wraps at the places
of `σJ` as `σ` reads the target of the part before the pairing (`hσJ`, `hσR`); the final identities are read through
`σ` (`hid`, as the shifted reading of the final identities gives it). -/
theorem rotPortsHalf_plusTS
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD (𝐃' rs) oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hJ : NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD σJ
      J 𝐉 (𝐨𝐂 + leafCount 𝐐) 𝐨𝐉 (𝐯𝐂 + nVars 𝐐) 𝐕 (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hJo : 𝐨 𝐉 = 𝐨 J)
    (hJw : 𝐨 J = wordPerm T.σ ((Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬).map P.X.letterOf))
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (htopD : rotTop code act 𝐢 𝐨 𝐄 yD vbD l = rotTop code act 𝐢 𝐨 (𝐃' rs) yD vbD l)
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐧 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐧 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐧, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hread : ∀ e ∈ 𝐑𝐄, ∀ x y, letterAtEntry 𝐖 (𝐃' rs) extMapOne e x = some y → U x → lm x = (oD + y.1, y.2))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬))) x.2 = some j →
      U x → ((runTgt 𝐖 (𝐃' rs) oD)[σ j]?).map Prod.fst = some (lm x))
    (hσJ : ∀ j < (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length, tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + j) = 𝐧 + σJ j)
    (hσR : ∀ j < 𝐧, tensorσ (2 * 𝐧) (2 * 𝐧) id σ (𝐧 + (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length + j) =
      𝐧 + (runTgt 𝐖 𝐉 𝐨𝐉).length + j)
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hts : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σ j < rs.length) :
    RotPortsHalfS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 (𝐃' rs) o vb oD vbD l l σ := by
  have htJ : rotTop code act 𝐢 𝐨 J yT (𝐯𝐂 + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      rotTop code act 𝐢 𝐨 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l) := hJ.top
  have hpM : PosAtL 𝐨 1 cD 𝐌 oD (iD + 1) vbD l := hp.compL
  obtain ⟨hw, hleft, hmid, hright⟩ := rotArms_inputsM (c₂ := c₂) hpM hact hone hσ hW hc hq hJo hl htJ rfl
  have htop : rotTop code act 𝐢 𝐨 𝐓 yT vb l = rotTop code act 𝐢 𝐨 (𝐃' rs) yD vbD l := by
    rw [← htopD]
    exact rotTops_match Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ c₂ hocc hJo hJw hl htJ
  have hkey : ∀ j < 𝐧, 𝐟 j = (compressedBase (𝐃' rs)
      (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 oD +
      (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.1, 0) := fun _ _ => rfl
  have hlf : ∀ j < (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).sum, 𝐠 j = (compressedBase (𝐃' rs)
      (rotWrapPath oR oL ss (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 ++ [Step.compR, Step.compR, Step.tens_l])
      oD + (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2, 0) := fun _ _ => rfl
  have hr1 := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩𝐬)
  have hn : 𝐪𝐬.length = 𝐧 := length_leafPorts_pws Cat ws 𝐩𝐬
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐢) (X := P.X) (ws := 𝐖)
    (passes := plusPasses 𝐖) (y := yD)
  exact rotPortsHalf_of_groupedS (ht := ht) (hJ := hJ) (htop := htop) (hact := hact)
    (hocc := hocc) (hin := hin) (hout := hout) (key := 𝐟) (left := 𝐠)
    (hcup := rotRead_cup hread hkey) (hG₁ := hG₁) (hG₂ := hG₂) (hP₁ := rotRead_P₁ hread hkey)
    (hQ := rotRead_Q hread hlf) (hP := rotRead_P hread hkey) (hc := rotRead_cap hread)
    (hid := hid) (hw := hw) (hleft := hleft)
    (hmid := fun j hj z hz => by rw [hσJ j hj]; exact hmid _ z hz)
    (hright := fun j hj => by rw [hσR j hj]; exact hright j hj)
    (hpair := hpair) (hp := hr1) (hr := hr) (hn := hn) (hts := hts)

end SymPlGH.Paper.Section14Record
