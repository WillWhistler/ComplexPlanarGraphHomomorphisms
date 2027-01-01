module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalf
public import SymPlGH.Paper.Section14PlusDiscFamilyRotArms
public import SymPlGH.Paper.Section14PlusDiscFamilyRotReads
public import SymPlGH.Paper.Section14PlusDiscFamilyRotReadId

/-!
# The port half at the disc of the map of a rotated form (Section 14.10, Lemma 14.47)

At a map of a rotated form whose expansion `Cat.rotMapE` stands in the text and whose disc with the seams
`rotDisc'` stands in the disc text, the port half of the simulation (`RotPortsHalf`) follows from the simulation of the
map of the form, the facts on the sides, and the reading of the letter entries of the ports (`rotPortEntries`) in the
disc: the cup letters of the dual ports go to the cup letters of their wraps (`rotCupImage`), the letters of the
identities of the dual ports to the left identities of the wraps (`rotLeftImage`), the caps to the final cap and the
last identities to the target of the disc (`rotPortsHalf_plus`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

/-! ## The single-letter ports of the final pairing -/

section Flat

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The ports of the letters of a listed word are single letters. -/
theorem portWordAt_leafPorts_length {w : Word} (hw : Cat.Listed w) :
    ∀ p ∈ Section14Composite.leafPorts Cat ws w, (portWordAt (Cat.plusProgram ws) p).length = 1 := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  rw [portWordAt_leaf Cat ws a (hw a ha)]
  rfl

/-- The letters of a string of ports, one per letter. -/
theorem length_leafPorts_pws (ps : List (ℕ × Bool)) :
    (Section14Composite.leafPorts Cat ws (Cat.pws ws ps)).length = (portLens (Cat.plusProgram ws) ps).sum := by
  simp only [Section14Composite.leafPorts, List.length_map, PlusCatalogue.pws, portLens, List.length_flatMap]

/-- The words of the ports of a program whose words are listed are listed. -/
theorem pws_listedW (hW : Cat.WordsListed ws) (ps : List (ℕ × Bool)) : Cat.Listed (Cat.pws ws ps) := by
  intro a ha
  simp only [PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨p, -, hp⟩ := ha
  exact PlusCatalogue.portWordAt_listed hW p a hp

/-- The ports of the wraps of a map of a rotated form with ports are dual ports of its ports, so their addresses are
bounded as those of the ports. -/
theorem rotPorts_fst_lt {c₁ : List Item} {N : ℕ} (hne : Cat.ports ws c₁ ≠ [])
    (hlt : ∀ q ∈ Cat.ports ws c₁, q.1 < N) : ∀ q ∈ rotPorts Cat ws c₁, q.1 < N := by
  intro q hq
  have hd : dualPorts (Cat.ports ws c₁) ≠ [] := by
    simpa [dualPorts] using hne
  have hr : rotPorts Cat ws c₁ = dualPorts (Cat.ports ws c₁) := by
    unfold rotPorts
    split
    · exact absurd ‹_› hd
    · rfl
  rw [hr] at hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact hlt p hp

end Flat

/-! ## The port half -/

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)} {o i vb oD iD vbD : ℕ} {l : H}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ : Disc Letter (Section14Composite.Piece P)}
  {J G : CExpr P.R.signature} {Lw : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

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

/-- The disc with the seams of the map of a rotated form is its part before the final pairing, followed by the final
pairing. -/
theorem rotDisc'_flatten_pair :
    𝐄 = CExpr.comp 𝐌 (.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws 𝐫𝐫))) := by
  have h : Section14Composite.leafPorts Cat ws ([] : Word) = [] := rfl
  rw [← h]
  rfl

/-- **The port half of the simulation at the disc of the map of a rotated form.** The expansion `Cat.rotMapE` of the
node stands at the leaf `o` of the text `cT`; its disc with the seams stands at the leaf `oD` of the disc text `cD`,
read at the right lift `l` of the expansion. The inputs: the simulation of the map of the form `J` by the disc `dJ`
inside the wraps, the output of `J` and the agreement of the two outputs, the labels of the inserted prefix of the
disc, the facts on the sides `G` (no occurrences, widths, images of their two lists of port letters at the cup letters
of the wraps), the widths of the two child targets, and the reading of the letter entries of the ports in the disc. -/
theorem rotPortsHalf_plus
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD 𝐄 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hJ : NodeSim T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      J 𝐉 (𝐨𝐂 + leafCount 𝐐) 𝐨𝐉 (𝐯𝐂 + nVars 𝐐) 𝐕 (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hJo : 𝐨 𝐉 = 𝐨 J)
    (hJw : 𝐨 J = wordPerm T.σ ((Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬).map P.X.letterOf))
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐧 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐧 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐧, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hm : (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length = (runTgt 𝐖 𝐉 𝐨𝐉).length)
    (hread : ∀ e ∈ 𝐑𝐄, ∀ x y, letterAtEntry 𝐖 𝐄 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2)) :
    RotPortsHalf T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐄 o vb oD vbD l l := by
  have htJ : 𝐫 J yT (𝐯𝐂 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l) := hJ.top
  obtain ⟨hw, hleft, hmid, hright⟩ := rotArms_inputs (c₂ := c₂) hp hact hone hσ hW hc hq hJo hl htJ hm
  have htop : 𝐫 𝐓 yT vb l = 𝐫 𝐄 yD vbD l := by
    refine rotTops_match Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ c₂ hocc hJo hJw hl ?_
    exact htJ
  have hE := rotDisc'_flatten_pair (Cat := Cat) (ws := ws) (oR := oR) (oL := oL) (ss := ss) (c₁ := c₁) (c₂ := c₂)
    (dJ := dJ)
  have hread' : ∀ e ∈ 𝐑𝐄, ∀ x y, letterAtEntry 𝐖 (CExpr.comp 𝐌 (.tensor (Cat.idPorts ws [])
      (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws 𝐫𝐫)))) extMapOne e x = some y → U x →
      lm x = (oD + y.1, y.2) := by
    rw [← hE]; exact hread
  have hkey : ∀ j < 𝐧, 𝐟 j = (compressedBase 𝐄 (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 oD +
      (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.1, 0) := fun _ _ => rfl
  have hlf : ∀ j < (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).sum, 𝐠 j = (compressedBase 𝐄
      (rotWrapPath oR oL ss (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 ++ [Step.compR, Step.compR, Step.tens_l])
      oD + (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2, 0) := fun _ _ => rfl
  have hr1 := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩𝐬)
  have hr2 : ∀ r ∈ 𝐫𝐫, (portWordAt 𝐖 r).length = 1 := by
    refine portWordAt_leafPorts_length Cat ws ?_
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact pws_listedW Cat ws hW _ a h
    · exact pws_listedW Cat ws hW _ a h
  have hn : 𝐪𝐬.length = 𝐧 := length_leafPorts_pws Cat ws 𝐩𝐬
  have hts : 𝐫𝐫.length = (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum := by
    have h : Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬 = Cat.pws ws (𝐫𝐬 ++ 𝐩𝐬) := by
      simp only [PlusCatalogue.pws, List.flatMap_append]
    rw [h]; exact length_leafPorts_pws Cat ws _
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐢) (X := P.X) (ws := 𝐖)
    (passes := plusPasses 𝐖) (y := yD)
  rw [hE] at hpair ⊢
  exact rotPortsHalf_of_grouped (ht := ht) (hJ := hJ) (htop := by rw [← hE]; exact htop) (hact := hact)
    (hocc := hocc) (hin := hin) (hout := hout) (key := 𝐟) (left := 𝐠)
    (hcup := rotRead_cup hread hkey) (hG₁ := hG₁) (hG₂ := hG₂) (hP₁ := rotRead_P₁ hread hkey)
    (hQ := rotRead_Q hread hlf) (hP := rotRead_P hread hkey) (hc := rotRead_cap hread')
    (hid := rotRead_idR hread' hr2 hts) (hw := hw) (hleft := hleft) (hmid := hmid)
    (hright := hright) (hpair := hpair) (hp := hr1) (hr := hr2) (hn := hn) (hts := hts)

/-- **The port half at the disc of the map of a rotated form, from the letters of the outputs**: as
`rotPortsHalf_plus`, the output letters of the disc of the map of the form being those of the map of the form, and
those the letters of the ports and of the rest; the ports being nonempty with bounded addresses. -/
theorem rotPortsHalf_plusL
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD 𝐄 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hne : 𝐩𝐬 ≠ []) (hlt : ∀ q ∈ 𝐩𝐬, q.1 < Cat.n1 ws)
    (hJ : NodeSim T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      J 𝐉 (𝐨𝐂 + leafCount 𝐐) 𝐨𝐉 (𝐯𝐂 + nVars 𝐐) 𝐕 (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hLJ : outLettersC P.X 𝐖 𝐉 = outLettersC P.X 𝐖 J)
    (hJl : outLettersC P.X 𝐖 J = (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬).map P.X.letterOf)
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐧 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐧 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐧, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hread : ∀ e ∈ 𝐑𝐄, ∀ x y, letterAtEntry 𝐖 𝐄 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2)) :
    RotPortsHalf T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐄 o vb oD vbD l l := by
  refine rotPortsHalf_plus ht hp hact hone hσ hW hc (rotPorts_fst_lt Cat ws hne hlt) hJ
    (outPC_eq_of_letters hLJ) (by simp only [outPC, hJl]) hl hocc hin hout hG₁ hG₂ ?_ hread
  rw [length_runTgt_outL, length_runTgt_outL (X := P.X), hLJ]

end SymPlGH.Paper.Section14Record
