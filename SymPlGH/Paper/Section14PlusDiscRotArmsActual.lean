module

public import SymPlGH.Paper.Section14PlusDiscRotPortsPlusG
public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14PlusDiscFamilyInsOffset
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontMid
public import SymPlGH.Paper.Section14PlusDiscFamilyRotIdxAt

/-!
# The arms of the wraps at the actual part before the final pairing (Section 14.10, Lemma 14.47)

After later insertions of cups strictly to the right of the left block, every wrap of the disc of a map of a rotated
form is still a wrap by the same port, with an inside `b` obtained from the old inside by insertions
(`DiscAfterE.wrapAt`). It stands in the disc text at the old leaf, variable base and lift (`FrontSync.posAtL`), and
the inside keeps the input letters, the output permutation and the top label (`DiscIns.agree`). So the arm of the wrap
is read as before (`rotArm_at`), its left identity is at the old place of the target and its right identity at the
place that the insertions give (`rotArm_actual_split`, `rotArms_actual`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

/-! ## The lengths of the fronts -/

section Fronts

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (oR oL : Option (RotSide P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)

theorem front_adjLR (Δ : 𝔻) :
    ((adjL Cat oR oL (adjR Cat oR oL Δ)).front 𝐊).length = (Δ.front 𝐊).length := by
  cases oL <;> cases oR <;> simp [adjL, adjR, Disc.front, Body.front]

theorem front_seamDisc (s : Option (RotSide P) × Option (RotSide P)) (Δ : 𝔻) :
    ((seamDisc Cat oR oL s Δ).front 𝐊).length = (Δ.front 𝐊).length := by
  obtain ⟨sR, sL⟩ := s
  cases sL <;> cases sR <;> simp [seamDisc, adjL, inclL, seamAdjR, seamInclR, Disc.front, Body.front]

theorem front_rotWrap (q : ℕ × Bool) (Δ : 𝔻) :
    ((rotWrap Cat ws oR oL q Δ).front 𝐊).length = 2 * (Cat.pws ws [q]).length + (Δ.front 𝐊).length := by
  simp only [rotWrap, Disc.front, List.length_append, len_dualStr]
  omega

theorem front_rotWraps : ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : 𝔻),
    ((rotWraps' Cat ws oR oL ss D Δ).front 𝐊).length = 2 * (Cat.pws ws D).length + (Δ.front 𝐊).length
  | _, [], Δ => by simp [rotWraps', PlusCatalogue.pws]
  | _, [q], Δ => by simp only [rotWraps']; exact front_rotWrap Cat ws oR oL q Δ
  | ss, q :: q' :: rest, Δ => by
      simp only [rotWraps']
      rw [front_rotWrap, front_seamDisc, front_rotWraps ss.tail (q' :: rest) Δ]
      have hc : (Cat.pws ws (q :: q' :: rest)).length = (Cat.pws ws [q]).length + (Cat.pws ws (q' :: rest)).length := by
        simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      rw [hc]
      omega

theorem front_rotEdgeInside (ss : List (Option (RotSide P) × Option (RotSide P))) (pre suf : List (ℕ × Bool))
    (dJ : 𝔻) :
    ((rotEdgeInside Cat ws oR oL ss pre suf dJ).front 𝐊).length = 2 * (Cat.pws ws suf).length + (dJ.front 𝐊).length := by
  unfold rotEdgeInside rotEdgeTail
  cases suf with
  | nil => simp only [front_adjLR]; simp [PlusCatalogue.pws]
  | cons a as => rw [front_seamDisc, front_rotWraps, front_adjLR]

end Fronts

/-! ## The arms at the actual part -/

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {cD : CExpr P.R.signature} {yT yD : List (Fin d)} {oD iD vbD vbT : ℕ} {l : H}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ : Disc Letter (Section14Composite.Piece P)} {J : CExpr P.R.signature}
  {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  {u : ℕ} {E0 E : List (List Step × List Letter × (List Step × ℕ × π))} {σM : ℕ → ℕ}
  {Gf : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦𝐯" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) 1 cD yD
local notation "𝐐" => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐌₀" => rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐉" => 𝐅 dJ
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss (rotPorts Cat ws c₁)) vbD
local notation "𝐍" => (portLens 𝐖 (Cat.ports ws c₁)).sum
local notation "𝐟" => rotCupImage Cat ws oR oL ss dJ c₁ c₂ oD
local notation "𝐠" => rotLeftImage Cat ws oR oL ss dJ c₁ c₂ oD

/-- The number of letters of the ports of the wraps. -/
theorem rot_pws_length (c₁ : List Item) : (Cat.pws ws (rotPorts Cat ws c₁)).length = 𝐍 := by
  rw [rot_pws_rotPorts, pws_dualPorts, portLens_sum]
  simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]

section Arms

variable (hD : DiscAfterE 𝐊 isDisc splitAt cutAt u 𝐌₀ E0 Gf E σM) (hv : 𝐌₀.Valid 𝐊) (hu : 𝐍 ≤ u)
  (hvG : Gf.Valid 𝐊) (hdG : PartsDen Cat ws (Gf.term 𝐊)) (hbl : BendsListed Cat (Gf.term 𝐊))
  (hpG : PosAtL 𝐨 1 cD (𝐅 Gf) oD iD vbD l)
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
  (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
  (hJo : 𝐨 𝐉 = 𝐨 J)
  (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
  (htJ : 𝐫 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l))

include hD hv hu hvG hdG hbl hpG hact hone hσ hW hc hq hJo hl htJ

/-- **The arm of a wrap at the actual part before the final pairing**: the arm move from the cup letter to the left
identity, the left identity at its old place of the target, and the right identity at the place the insertions give,
reached from the cup letter with move `1`. -/
theorem rotArm_actual_split {pre suf : List (ℕ × Bool)} {q : ℕ × Bool} {j : ℕ}
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) (hj : j < (portWordAt 𝐖 q).length) :
    𝐰 (𝐟 ((Cat.pws ws pre).length + j)) (𝐠 ((Cat.pws ws pre).length + j))
        (𝐦𝐯 𝐐 (.tensor J 𝐏) l yT vbT ((Cat.pws ws pre).length + j)) ∧
      ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[(Cat.pws ws pre).length + j]? = some (𝐠 ((Cat.pws ws pre).length + j)) ∧
      ∃ z, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[σM ((Cat.pws ws pre).length +
          ((Cat.pws ws [q]).length + ((rotEdgeInside Cat ws oR oL ss pre suf dJ).front 𝐊).length +
            ((Cat.pws ws [q]).length - 1 - j)))]? = some z ∧
        𝐰 (𝐟 ((Cat.pws ws pre).length + j)) z 1 := by
  have hnq : (Cat.pws ws [q]).length = (portWordAt 𝐖 q).length := by
    simp [PlusCatalogue.pws]
  have hpre : (Cat.pws ws pre).length ≤ u := by
    have h := rot_pws_length (Cat := Cat) (ws := ws) c₁
    rw [hs] at h
    simp only [PlusCatalogue.pws, List.flatMap_append, List.length_append] at h ⊢
    omega
  obtain ⟨Pw, b, υ, hsync, hb, hedges, -⟩ :=
    hD.wrapAt hv (frontEdge_layout Cat ws oR oL ss dJ hs) hpre
  replace hsync : FrontSync 𝐊 𝐌₀ (rotEdgePath oR oL ss pre)
      (rotWrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ)) (Cat.pws ws pre).length Gf Pw
      (rotWrap Cat ws oR oL q b) := hsync
  have hblb : BendsListed Cat (b.term 𝐊) := by
    have h1 : BendsListed Cat ((rotWrap Cat ws oR oL q b).term 𝐊) := hbl.sub (hsync.seg.fam.sub)
    exact h1.sub (p := [Step.compR, Step.compR, Step.tens_r, Step.tens_l])
      ((FamDiscAt.wrap (FamDiscAt.self (d := b))).sub)
  have hag := DiscIns.agree (code := code) hact hone hσ hb.forget hblb
  obtain ⟨t', hw⟩ := hsync.posAtL code hact hone hσ hdG hpG
  rw [rotLift_edge (T := T) (Cat := Cat) (ws := ws) (oR := oR) (oL := oL) (hσ := hσ) (hW := hW) ss dJ hs l] at hw
  have hq' := hq q (by rw [hs]; simp)
  have hlen := rotInLen_at hW hw hc
  have hB : 𝐨 (𝐅 b) = (wordPerm T.σ ((Cat.pws ws suf).map P.X.letterOf))⁻¹ * 𝐨 J *
      wordPerm T.σ ((Cat.pws ws suf).map P.X.letterOf) :=
    hag.output.symm.trans (rotLift_inside_out hσ hW oR oL ss pre suf hJo)
  have htop0 := rotTops_arm Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ hs hl htJ
  have htop := htop0.trans (hag.top _ _)
  obtain ⟨h₁, h₂⟩ := rotArm_at (Δ := b) hact hσ hs hq' hW hw hlen hB rfl htop hj
  obtain ⟨e₁, e₂⟩ := rotImages_split Cat ws oR oL ss dJ c₁ c₂ oD hW hs j hj
  have hbase : compressedBase (𝐅 Gf) Pw oD = rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD :=
    hsync.base oD
  obtain ⟨w₁, w₂⟩ := rotEdge_wrap Cat ws oR oL q b (rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD) j hW hj
  have hflen : (runTgt 𝐖 (𝐅 (rotWrap Cat ws oR oL q b))
      (rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD)).length =
      2 * (Cat.pws ws [q]).length + (b.front 𝐊).length := by
    rw [hsync.seg.fam.front_length hvG hdG, front_rotWrap]
  refine ⟨by rw [e₁, e₂]; exact h₁, ?_, ?_⟩
  · have hget := hsync.seg.get hvG hdG oD j (by rw [front_rotWrap]; omega)
    rw [hbase] at hget
    rw [List.getElem?_map, hget, ← List.getElem?_map, w₁, e₂]
  · obtain ⟨hL, hR⟩ := hedges ((Cat.pws ws [q]).length - 1 - j) (by omega)
    refine ⟨_, ?_, by rw [e₁]; exact h₂⟩
    have hidx : (Cat.pws ws [q]).length + (b.front 𝐊).length + ((Cat.pws ws [q]).length - 1 - j) =
        (runTgt 𝐖 (𝐅 (rotWrap Cat ws oR oL q b))
          (rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre oD)).length - 1 - j := by
      rw [hflen]; omega
    have hget := hsync.seg.get hvG hdG oD ((Cat.pws ws [q]).length + (b.front 𝐊).length +
      ((Cat.pws ws [q]).length - 1 - j)) (by rw [front_rotWrap]; omega)
    rw [hbase] at hget
    rw [show (rotEdgeInside Cat ws oR oL ss pre suf dJ) = _ from rfl, hR, List.getElem?_map, hget,
      ← List.getElem?_map, hidx, w₂]

/-- **The arms of all wraps at the actual part before the final pairing**: the arm moves, the left block of the target
and the right block read through the places `σM` of the insertions. -/
theorem rotArms_actual :
    (∀ k < 𝐍, 𝐰 (𝐟 k) (𝐠 k) (𝐦𝐯 𝐐 (.tensor J 𝐏) l yT vbT k)) ∧
    (∀ k < 𝐍, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[k]? = some (𝐠 k)) ∧
    (∀ j < 𝐍, ∃ z, ((runTgt 𝐖 (𝐅 Gf) oD).map Prod.fst)[σM (𝐍 + (dJ.front 𝐊).length + j)]? = some z ∧
      𝐰 (𝐟 (𝐍 - 1 - j)) z 1) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun j0 hj0 => ?_⟩
  · obtain ⟨pre, q, suf, j, hs, hj, rfl⟩ := rotArm_position Cat ws c₁ hk
    exact (rotArm_actual_split hD hv hu hvG hdG hbl hpG hact hone hσ hW hc hq hJo hl htJ hs hj).1
  · obtain ⟨pre, q, suf, j, hs, hj, rfl⟩ := rotArm_position Cat ws c₁ hk
    exact (rotArm_actual_split hD hv hu hvG hdG hbl hpG hact hone hσ hW hc hq hJo hl htJ hs hj).2.1
  · obtain ⟨pre, q, suf, j, hs, hj, hk⟩ := rotArm_position Cat ws c₁ (k := 𝐍 - 1 - j0) (by omega)
    obtain ⟨z, hz, hw⟩ := (rotArm_actual_split hD hv hu hvG hdG hbl hpG hact hone hσ hW hc hq hJo hl htJ hs hj).2.2
    have hN := rot_pws_length (Cat := Cat) (ws := ws) c₁
    rw [hs] at hN
    have hnq : (Cat.pws ws [q]).length = (portWordAt 𝐖 q).length := by simp [PlusCatalogue.pws]
    have hsplit : (Cat.pws ws (pre ++ q :: suf)).length =
        (Cat.pws ws pre).length + (Cat.pws ws [q]).length + (Cat.pws ws suf).length := by
      simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
      omega
    have hidx : (Cat.pws ws pre).length + ((Cat.pws ws [q]).length +
        ((rotEdgeInside Cat ws oR oL ss pre suf dJ).front 𝐊).length + ((Cat.pws ws [q]).length - 1 - j)) =
        𝐍 + (dJ.front 𝐊).length + j0 := by
      rw [front_rotEdgeInside]; omega
    rw [hidx] at hz
    refine ⟨z, hz, ?_⟩
    rw [hk]; exact hw

end Arms

/-! ## The port half at the actual part -/

section Half

variable {cT : CExpr P.R.signature} {o i vb vbJ : ℕ} {lJ : H} {G : CExpr P.R.signature} {Lw rs : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {σ τ : ℕ → ℕ} {FJ : Disc Letter (Section14Composite.Piece P)}
  {pJ : List Step} {iJ : ℕ}

local notation "𝐩𝐬" => Cat.ports ws c₁
local notation "𝐫𝐬" => Cat.ports ws c₂
local notation "𝐒" => Cat.idPorts ws Lw
local notation "𝐔" => Cat.cupPorts ws (dualPorts 𝐩𝐬)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws 𝐩𝐬) (Cat.idPorts ws (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE ws J G Lw 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat ws (Cat.pws ws 𝐩𝐬)
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length
local notation "𝐆" => 𝐅 Gf
local notation "𝐃" => CExpr.comp 𝐆 (.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws rs)))
local notation "𝐨𝐃" => oD + leafCount 𝐆 + 1
local notation "𝐬𝐢" => tensorσ (2 * 𝐍) (2 * 𝐍) id σ
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐄₀" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)

/-- **The port half at the actual paired disc of a map of a rotated form, with the arms of its wraps**: as
`rotPortsHalf_plusTG` with the cup and left images `rotCupImage`, `rotLeftImage`, the arms and both outer blocks of the
target of the actual part `Gf` coming from its insertion history from `rotMidDisc` (`rotArms_actual`), whose places
are those of `σ` (`hσM`). -/
theorem rotPortsHalf_plusTA
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD 𝐃 oD iD vbD l)
    (hD : DiscAfterE 𝐊 isDisc splitAt cutAt u 𝐌₀ E0 Gf E σM) (hv : 𝐌₀.Valid 𝐊) (hu : 𝐍 ≤ u)
    (hσM : ∀ k, σM k = 𝐬𝐢 k) (hmT : 𝐦 = (dJ.front 𝐊).length)
    (hvG : Gf.Valid 𝐊) (hdG : PartsDen Cat ws (Gf.term 𝐊)) (hbl : BendsListed Cat (Gf.term 𝐊))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hJo : 𝐨 𝐉 = 𝐨 J)
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (htJ : 𝐫 J yT (𝐯𝐂 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l))
    (hseg : FrontSeg 𝐊 Gf pJ FJ iJ) (heq : ∀ j < 𝐦, 𝐬𝐢 (𝐍 + j) = iJ + τ j)
    (hJ : NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      τ J (𝐅 FJ) (𝐨𝐂 + leafCount 𝐐) (compressedBase 𝐆 pJ oD) (𝐯𝐂 + nVars 𝐐) vbJ (permLift (𝐨 𝐏) l) lJ)
    (htop : 𝐭 𝐓 ((yT.drop vb).take (nVars 𝐓)) l = 𝐭 𝐃 ((yD.drop vbD).take (nVars 𝐃)) l)
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐍)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐍 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐍 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐍, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) (o + leafCount 𝐒) x = some j →
      U x → lm x = 𝐟 j)
    (hP₁ : ∀ (x : ℕ × ℕ) j, 𝐨𝐁 + leafCount G ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (𝐨𝐁 + leafCount G)) x.2 = some j →
      U x → lm x = 𝐟 (𝐍 - 1 - j))
    (hQ : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐂) x.2 = some j → U x → lm x = 𝐠 j)
    (hP : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 + leafCount 𝐐 + leafCount J ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (𝐨𝐂 + leafCount 𝐐 + leafCount J)) x.2 = some j →
      U x → lm x = 𝐟 (𝐍 - 1 - j))
    (hcap : ∀ x j, capGroupIndex (portLens 𝐖 𝐩𝐬) 𝐨𝐙 x = some j → U x →
      lm x = (𝐨𝐃 + capSlotBase Cat ws 𝐪𝐬 j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬))) x.2 = some j →
      U x → ((runTgt 𝐖 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hts : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σ j < rs.length) :
    RotPortsHalfS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐃 o vb oD vbD l l σ := by
  have hpG : PosAtL 𝐨 1 cD 𝐆 oD (iD + 1) vbD l := hp.compL
  obtain ⟨hw, hleft, hright⟩ :=
    rotArms_actual (c₂ := c₂) hD hv hu hvG hdG hbl hpG hact hone hσ hW hc hq hJo hl htJ
  refine rotPortsHalf_plusTG ht hp hvG hdG hseg heq hJ htop hact hocc hW hin hout 𝐟 𝐠 hcup hG₁ hG₂ hP₁ hQ hP
    hcap hid hw hleft (fun j hj => ?_) hr hts
  obtain ⟨z, hz, hwz⟩ := hright j hj
  refine ⟨z, ?_, hwz⟩
  rw [hmT, ← hσM]
  exact hz

/-- **The port half at the actual paired disc of a map of a rotated form, from the reads of its entries and the history
of the disc of the map of the form**: as `rotPortsHalf_plusTA`, the disc of the map of the form being the segment `FJ`
of the actual part, in sync with the old disc `dJ` at the old path (`hsC`) and obtained from it by insertions (`hhC`),
whose places are those of `σM` (`hτ`); the top label and the output of the old disc are those of `FJ`. The letters of
the ports are read at their entries (`hreadK` at the cups of the wraps, `hreadQ` at the left identities, `hreadC` at the
final cap), at the old places of the disc with the seams for the wraps and at the actual part for the cap. -/
theorem rotPortsHalf_plusTB {Ea0 Ea : List (List Step × List Letter × (List Step × ℕ × π))}
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD 𝐃 oD iD vbD l)
    (hD : DiscAfterE 𝐊 isDisc splitAt cutAt u 𝐌₀ E0 Gf E σM) (hv : 𝐌₀.Valid 𝐊) (hu : 𝐍 ≤ u)
    (hσM : ∀ k, σM k = 𝐬𝐢 k) (hmT : 𝐦 = (dJ.front 𝐊).length)
    (hvG : Gf.Valid 𝐊) (hdG : PartsDen Cat ws (Gf.term 𝐊)) (hbl : BendsListed Cat (Gf.term 𝐊))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 cD)
    (hq : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws)
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (hsC : FrontSync 𝐊 𝐌₀ (rotMidPath oR oL ss (rotPorts Cat ws c₁)) dJ 𝐍 Gf pJ FJ)
    (hhC : DiscAfterE 𝐊 isDisc splitAt cutAt (u - 𝐍) dJ Ea0 FJ Ea τ)
    (hτ : ∀ j < (dJ.front 𝐊).length, σM (𝐍 + j) = 𝐍 + τ j)
    (hJ : NodeSimS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      τ J (𝐅 FJ) (𝐨𝐂 + leafCount 𝐐) (compressedBase 𝐆 pJ oD) (𝐯𝐂 + nVars 𝐐) 𝐕 (permLift (𝐨 𝐏) l)
      (permLift (𝐨 𝐏) l))
    (hJoF : 𝐨 (𝐅 FJ) = 𝐨 J)
    (htop : 𝐭 𝐓 ((yT.drop vb).take (nVars 𝐓)) l = 𝐭 𝐃 ((yD.drop vbD).take (nVars 𝐃)) l)
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐍)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐍 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐍 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐍, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hreadK : ∀ j < (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).sum, ∀ (x : ℕ × ℕ),
      partL (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 x.1
        (.ext rotOneTag [x.2, (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.1,
          (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.2]) ∈
        rotPortEntries Cat ws oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒) (𝐨𝐁 + leafCount G) 𝐨𝐂
          (𝐨𝐂 + leafCount 𝐐 + leafCount J) 𝐨𝐙 (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬)) → U x →
      lm x = (compressedBase 𝐄₀ (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 oD +
        (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.1, 0))
    (hreadQ : ∀ t < (dualPorts 𝐩𝐬).length, ∀ (x : ℕ × ℕ) (j : ℕ), 𝐨𝐂 ≤ x.1 →
      identsLetter (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐂) x.2 = some j →
      winOK ((cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).take t).sum
        (some (((cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).take t).sum + (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).getD t 0)) j = true →
      U x →
      lm x = (compressedBase 𝐄₀ (rotWrapPath oR oL ss t ++ [Step.compR, Step.compR, Step.tens_l]) oD +
        (j - ((cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).take t).sum), 0))
    (hreadC : ∀ j < 𝐍, ∀ x : ℕ × ℕ,
      partL [Step.compR, Step.tens_r, Step.tens_l] x.1 (.ext rotOneTag [x.2, capSlotBase Cat ws 𝐪𝐬 j, 0]) ∈
        rotPortEntries Cat ws oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒) (𝐨𝐁 + leafCount G) 𝐨𝐂
          (𝐨𝐂 + leafCount 𝐐 + leafCount J) 𝐨𝐙 (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬)) →
      U x → lm x = (𝐨𝐃 + capSlotBase Cat ws 𝐪𝐬 j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (𝐨𝐙 + leafCount (Cat.capPorts ws 𝐩𝐬))) x.2 = some j →
      U x → ((runTgt 𝐖 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hts : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σ j < rs.length) :
    RotPortsHalfS T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐃 o vb oD vbD l l σ := by
  have hblFJ : BendsListed Cat (FJ.term 𝐊) := hbl.sub hsC.seg.fam.sub
  have hagC := DiscIns.agree (code := code) hact hone hσ hhC.toInner.toE.toAt.forget hblFJ
  have hJo : 𝐨 𝐉 = 𝐨 J := hagC.output.trans hJoF
  have htJ : 𝐫 J yT (𝐯𝐂 + nVars 𝐐) (permLift (𝐨 𝐏) l) = 𝐫 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l) :=
    hJ.top.trans (hagC.top _ _).symm
  have hkey : ∀ j < 𝐍, 𝐟 j = (compressedBase 𝐄₀ (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 oD +
      (rotCupKey oR oL ss (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2.1, 0) := fun _ _ => rfl
  have hQ : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - 𝐨𝐂) x.2 = some j → U x → lm x = 𝐠 j := by
    intro x j ho hj hu
    have hlt : j < (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).sum := (identsLetter_bounds hj).2
    obtain ⟨hi', ha, hb, hv'⟩ := lensSplit_active hlt
    have ht' : (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 < (dualPorts 𝐩𝐬).length := by
      simpa only [cupGroupLens, List.length_map] using hi'
    have hw : winOK ((cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).take (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1).sum
        (some (((cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).take (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1).sum +
          (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).getD (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).1 0)) j = true := by
      simp only [winOK, Option.all_some, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha, hb⟩
    rw [hreadQ _ ht' x j ho hj hw hu]
    change _ = (compressedBase 𝐄₀ _ oD + (lensSplit (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) j).2, 0)
    rw [hv']
  have hseg : FrontSeg 𝐊 Gf pJ FJ 𝐍 := hsC.seg
  have heq : ∀ j < 𝐦, 𝐬𝐢 (𝐍 + j) = 𝐍 + τ j := fun j hj => by
    rw [← hσM]; exact hτ j (hmT ▸ hj)
  exact rotPortsHalf_plusTA ht hp hD hv hu hσM hmT hvG hdG hbl hact hone hσ hW hc hq hJo hl htJ hseg heq hJ
    htop hocc hin hout hG₁ hG₂ (rotRead_cupAt hreadK hkey) (rotRead_P₁At hreadK hkey) hQ
    (rotRead_PAt hreadK hkey) (rotRead_capAt hreadC) hid hr hts

end Half

end SymPlGH.Paper.Section14Record
