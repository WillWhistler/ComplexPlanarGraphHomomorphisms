module

public import SymPlGH.Paper.Section14PlusDiscRotateArms
public import SymPlGH.Paper.Section14PlusDiscFamilyRotThird
public import SymPlGH.Paper.Section14PlusDiscFamilyRotThirdIn
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSide
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTops

/-!
# A rotation simulated by its disc (Section 14.10, Lemma 14.47)

The expansion of a rotation `.rotate a k` in `D⁺` is `cup_{Y^∨} ; (1_{Y^∨} ⊗ x ⊗ 1_Y) ; (cap_Y ⊗ 1_{c₂ Y})`, its disc
the pairing of the wraps of the disc of the node by the duals of the items `c₁` (`Y` their ports), written out as
`F ; (1 ⊗ cap ⊗ 1)`. The band below the cups goes to the left identities of the wraps with the moves of the arms and to
the cups again through the identities of the ports (`rotate_band1`); the band into the caps goes through the simulation
of the node and the wraps (`rotThird_input`, `rotPorts_band3_grouped`); the top labels of both are that of the node at
the right lift moved by the ports (`rotate_pair_out`). Together: `nodeSim_rotate`.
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
  {da : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 P.X 𝐖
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
local notation "𝐫𝐫" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬)
local notation "𝐙'" => CExpr.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws 𝐫𝐫))
local notation "𝐃" => CExpr.comp 𝐅𝐜 𝐙'
local notation "𝐨𝐌" => o + leafCount 𝐔
local notation "𝐯𝐌" => vb + nVars 𝐔
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐨'" => oD + leafCount 𝐅𝐜 + 1

/-- The letters of the ports of the items are those of the wraps. -/
theorem portLens_sum_rotateLens : 𝐧 = 𝐥𝐬.sum := by
  have h1 : 𝐧 = (Cat.pws ws 𝐩𝐬).length := by simp [portLens, PlusCatalogue.pws, List.length_flatMap]
  have h2 : (Cat.pws ws (dualPorts 𝐩𝐬)).length = (Cat.pws ws 𝐩𝐬).length := by
    rw [pws_dualPorts]; simp [WordNode.dualWord]
  rw [h1, ← h2, pws_dualPorts_wrapWord]
  have := length_take_wrapLetters Cat ws c₁ c₁.length
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [rotateLens_length])] at this
  exact this

/-- **The band below the cups of a rotation**: into the identities of the dual ports with the arm moves, into the
identities of the ports back to the same cup letters. -/
theorem rotate_band1 (hact : ∀ t, act t 1 = 1) (hJin : inLen 𝐖 J = 0) (key left : ℕ → ℕ × ℕ)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) o x = some j → U x → lm x = key j)
    (hQ : ∀ (x : ℕ × ℕ) (j : ℕ), 𝐨𝐌 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐌) x.2 = some j → U x → lm x = left j)
    (hP : ∀ (x : ℕ × ℕ) (i : ℕ), 𝐨𝐌 + leafCount 𝐐 + leafCount J ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (𝐨𝐌 + leafCount 𝐐 + leafCount J)) x.2 = some i →
      U x → lm x = key (𝐧 - 1 - i))
    (hw : ∀ j < 𝐧, 𝐰' (key j) (left j) (𝐦 𝐐 (.tensor J 𝐏) l yT 𝐯𝐌 j)) :
    ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt 𝐖 𝐔 o).map Prod.fst)[k]? = some a →
      ((runSrc 𝐖 (.comp 𝐋 𝐙) 𝐨𝐌).map Prod.fst)[k]? = some b → U a → U b →
      𝐰' (lm a) (lm b) (movesPerm (𝐬 l (.comp 𝐋 𝐙) 𝐯𝐌 yT k)) := by
  intro k a b ha hb hua hub
  rw [List.getElem?_map] at ha
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨i, hi, hix, hki⟩ := cupGroup_tgt Cat ws (dualPorts 𝐩𝐬) o k x hx
  have hn : (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).sum = 𝐧 := by
    change (portLens 𝐖 (dualPorts 𝐩𝐬)).sum = _
    rw [portLens_dualPorts, List.sum_reverse]
  rw [hn] at hi hki
  rw [hcup _ _ hix hua]
  have hq : (runSrc 𝐖 𝐐 𝐨𝐌).length = 𝐧 := by rw [wireIdents_length, portLens_dualPorts, List.sum_reverse]
  have hJ0 : (runSrc 𝐖 J (𝐨𝐌 + leafCount 𝐐)).length = 0 := by rw [length_runSrc, hJin]
  rw [List.getElem?_map] at hb
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  change (runSrc 𝐖 𝐐 𝐨𝐌 ++ (runSrc 𝐖 J (𝐨𝐌 + leafCount 𝐐) ++ runSrc 𝐖 𝐏 (𝐨𝐌 + leafCount 𝐐 + leafCount J)))[k]? =
    some y at hy
  have hc : 𝐬 l (.comp 𝐋 𝐙) 𝐯𝐌 yT k = 𝐬 l 𝐋 𝐯𝐌 yT k := rfl
  rw [hc]
  rcases hki with rfl | hk2
  · rw [List.getElem?_append_left (by omega)] at hy
    obtain ⟨ho, hj⟩ := identsLetter_src Cat ws (dualPorts 𝐩𝐬) _ _ y hy
    rw [hQ y.1 _ ho hj hub]
    have hk : k < inLen 𝐖 𝐐 := by rw [← length_runSrc 𝐖 𝐐 𝐨𝐌, hq]; exact hi
    rw [movesPerm_srcMoves_tensor_occless hact l (occless_idPorts Cat ws _) _ yT hk]
    exact hw k hi
  · rw [List.getElem?_append_right (by omega), hq, List.getElem?_append_right (by omega), hJ0] at hy
    obtain ⟨ho, hj⟩ := identsLetter_src Cat ws 𝐩𝐬 _ _ y hy
    rw [hP y.1 _ ho hj hub]
    have hkQ : inLen 𝐖 𝐐 ≤ k := by rw [← length_runSrc 𝐖 𝐐 𝐨𝐌, hq]; omega
    have hkJ : inLen 𝐖 J ≤ k - inLen 𝐖 𝐐 := by rw [hJin]; omega
    rw [srcMoves_tensor_right _ _ _ _ _ hkQ, srcMoves_tensor_right _ _ _ _ _ hkJ,
      movesPerm_srcMoves_of_labelsOne hact _ 𝐏 _ _ _ (labelsOne_of_occless code 𝐏 _ (occless_idPorts Cat ws _))]
    exact WireMove.of_eq (by congr 1; omega)

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

omit hσ in
/-- The nested caps have no output. -/
theorem outPC_capPorts : ∀ ps : List (ℕ × Bool), 𝐨 (Cat.capPorts ws ps) = 1
  | [] => rotOut_empty T P.X Cat ws
  | [_] => rfl
  | _ :: q :: ps => outPC_capPorts (q :: ps)

omit hσ in
/-- The output of the identities of ports: the letters of the ports. -/
theorem outPC_idPorts (ps : List (ℕ × Bool)) : 𝐨 (Cat.idPorts ws ps) = 𝐰 (Cat.pws ws ps) := by
  rw [outPC, (rot_idPorts_letters Cat ws ps).2]

include hσ in
/-- **The output of the wraps of a rotation is that of the pairing after them**, when the output of the node is that
of its ports and the rest. -/
theorem rotate_pair_out (hW : Cat.WordsListed ws) (hJo : 𝐨 (𝐅 da) = 𝐨 J)
    (hj : 𝐨 J = 𝐰 (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬)) : 𝐨 𝐅𝐜 = 𝐨 𝐙' := by
  have hL : Cat.Listed (Cat.pws ws 𝐫𝐬 ++ Cat.pws ws 𝐩𝐬) :=
    PlusCatalogue.listed_append.mpr ⟨pws_listedW Cat ws hW _, pws_listedW Cat ws hW _⟩
  have h0 : 𝐨 (Cat.idPorts ws []) = 1 := rotOut_empty T P.X Cat ws
  rw [wrapItems_out hσ hW da, hJo, hj, wrapWord_eq_dual, rotOut_dual T P.X hσ, outPC_tensor, outPC_tensor,
    outPC_capPorts, h0, rotOut_id T P.X hL, wordPerm_map_append, wordPerm_map_append]
  simp only [discLetters]
  group

include hσ in
/-- **A rotation simulated by its disc.** The expansion `cup_{Y^∨} ; (1_{Y^∨} ⊗ x ⊗ 1_Y) ; (cap_Y ⊗ 1_{c₂ Y})` stands at
the leaf `o` of `cT`, the written-out pairing of the wraps of the disc of the node at the leaf `oD` of `cD`, both read at
the right lift `l`. The inputs: the simulation of the node `x` by the disc inside the wraps (at the right lift moved by
the ports), no source letters of either, the outputs of the node and its disc equal and that of the ports and the rest,
the target lengths of both equal, and the letters the entries of the rotation give: the cups go to the cup letters of
the wraps (`rotateKey`), the identities of the dual ports to the left identities of the wraps (`rotateLeft`), those of
the ports to the cup letters in the reverse order, the caps to the cap of the pairing, the last identities to the
target of the disc. -/
theorem nodeSim_rotate
    (ht : PosAt cT 𝐄 o i vb) (hp : PosAtL 𝐨 1 cD 𝐃 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hJ : NodeSim T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD J (𝐅 da) (𝐨𝐌 + leafCount 𝐐)
      (compressedBase 𝐅𝐜 (p36WrapSteps c₁.length) oD) (𝐯𝐌 + nVars 𝐐) vbD (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hJin : inLen 𝐖 J = 0) (hda : inLen 𝐖 (𝐅 da) = 0)
    (hJo : 𝐨 (𝐅 da) = 𝐨 J) (hj : 𝐨 J = 𝐰 (Cat.pws ws 𝐩𝐬 ++ Cat.pws ws 𝐫𝐬))
    (hm : (runTgt 𝐖 J (𝐨𝐌 + leafCount 𝐐)).length = (runTgt 𝐖 (𝐅 da) 0).length)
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
      U x → lm x = (𝐨' + leafCount (Cat.capPorts ws 𝐪𝐬) + j, 0)) :
    NodeSim T code act 𝐢 𝐨 P.X 𝐖 passes lm U cT cD yT yD 𝐄 𝐃 o oD vb vbD l l := by
  have hls : 𝐧 = 𝐥𝐬.sum := portLens_sum_rotateLens
  have hF : PosAtL 𝐨 1 cD 𝐅𝐜 oD (iD + 1) vbD l := hp.compL
  have htopJ : 𝐫 J yT (𝐯𝐌 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 (𝐅 da) yD vbD (permLift (𝐨 𝐏) l) := hJ.top
  have hw := rotate_hw (passes := passes) (cD := cD) hσ hact hone hW hF hda hJo htopJ
  have hright0 := rotate_hright (passes := passes) (cD := cD) (code := code) (yD := yD) hσ hact hW hF hda
  have hleft : ∀ j < 𝐧, ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[j]? = some (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) :=
    fun j hj => wrapItems_tgt_left hW da c₁ oD j (hls ▸ hj)
  have hmid : ∀ j z, ((runTgt 𝐖 (𝐅 da) (compressedBase 𝐅𝐜 (p36WrapSteps c₁.length) oD))[j]?).map Prod.fst =
      some z → ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[𝐧 + j]? = some z := fun j z h => by
    rw [hls]; exact wrapItems_tgt_mid hW da c₁ oD j z h
  have hright : ∀ j < 𝐧, ∃ z, ((runTgt 𝐖 𝐅𝐜 oD).map Prod.fst)[𝐧 + (runTgt 𝐖 J (𝐨𝐌 + leafCount 𝐐)).length + j]? =
      some z ∧ 𝐰' (rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - j)) z 1 := fun j hj => by
    rw [hm, hls]; exact hright0 j (hls ▸ hj)
  have hin := rotThird_input (o := 𝐨𝐌) hJ (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hQ hP hleft hmid hright
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐢) (X := P.X) (ws := 𝐖)
    (passes := passes) (y := yD)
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
  have hb3 := rotPorts_band3_grouped (yT := yT) (vbT := 𝐯𝐌) (lT := l) hpair hact hr1 hr2 hn hts hc hid hin
  have hb1 := rotate_band1 (l := l) (c₂ := c₂) hact hJin (rotateKey 𝐅𝐜 𝐥𝐬 oD) (rotateLeft 𝐅𝐜 𝐥𝐬 oD) hcup hQ hP
    (fun j hj => hw j (hls ▸ hj))
  have hU := TSideSim.wireCups (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) (passes := passes)
    (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T) ht.compL hact
    (rotateKey 𝐅𝐜 𝐥𝐬 oD) hcup
  have hZt := TSideSim.wireCapTensor (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l)
    (passes := passes) (code := code) (act := act) (inProgram := 𝐢) (outP := 𝐨) (X := P.X) (T := T)
    ht.compR.compR hact (fun j => (𝐨' + capSlotBase Cat ws 𝐪𝐬 j, 0)) hc
  have hL := TSideSim.tensor (TSideSim.wireIds ht.compR.compL.tens_l)
    (TSideSim.tensor hJ.toTSide (TSideSim.wireIds ht.compR.compL.tens_r.tens_r))
  refine NodeSim.ofTSide (TSideSim.comp hU (TSideSim.comp hL hZt hb3) hb1) ?_ ?_ ?_
  · intro j x hx _
    rw [show runSrc 𝐖 𝐄 o = runSrc 𝐖 𝐔 o from rfl, runSrc_cupPorts] at hx
    simp at hx
  · intro k x hx hu
    simp only [runTgt, runTgt_capPorts Cat ws, List.nil_append] at hx
    exact rotThird_tgt 𝐅𝐜 hr2 hts hid k x hx hu
  · change 𝐫 𝐄 yT vb l = 𝐫 𝐃 yD vbD l
    have hZ : Occless 𝐙 := ⟨occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hZ' : Occless 𝐙' := ⟨occless_idPorts Cat ws _, occless_capPorts Cat ws _, occless_idPorts Cat ws _⟩
    have hoP : (𝐰 (wrapWord Cat ws c₁))⁻¹ = 𝐨 𝐏 := by
      rw [wrapWord_eq_dual, rotOut_dual T P.X hσ, inv_inv, outPC_idPorts]; rfl
    rw [rotTop_free hact (occless_cupPorts Cat ws _).occFree,
      rotTop_post hact hone hZ.occFree (rotTops_text_out Cat ws T hσ J 𝐩𝐬 𝐫𝐬 hj),
      rotTop_tensR hact hone (occless_idPorts Cat ws _).occFree (rotArm_idPorts_eq Cat ws T _),
      rotTop_tensL hact (occless_idPorts Cat ws _).occFree,
      rotTop_post hact hone hZ'.occFree (rotate_pair_out hσ hW hJo hj),
      wrapItems_top hσ code act hact hone hW da yD vbD c₁ l, hoP]
    exact htopJ

end SymPlGH.Paper.Section14Record
