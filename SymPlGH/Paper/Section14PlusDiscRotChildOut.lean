module

public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintShare
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The output letters of the map of the form inside a map of a rotated form (Section 14.10, Lemma 14.47)

In a text typed by letters, the map of the form `J` of the expansion `Cat.rotMapE` of a map of a rotated form has at its
output the letters of the ports followed by those of the rest (`rotMapE_child_out`): the output of `1_Q ⊗ (J ⊗ 1_P)` is
the input of the cap of the ports beside the identity of the rest and the ports.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐥" => P.X.letterOf

/-- **The input letters of the cap of a list of ports**: the letters of the dual string, then those of the string. -/
theorem inLettersC_capPorts_plus : ∀ ps : List (ℕ × Bool),
    inLettersC P.X 𝐖 (Cat.capPorts ws ps) = (WordNode.dualWord (Cat.pws ws ps) ++ Cat.pws ws ps).map 𝐥
  | [] => by
      simp only [PlusCatalogue.capPorts, inLettersC, portWordAt_emptyLeaf, PlusCatalogue.pws, List.flatMap_nil,
        List.map_nil, List.append_nil]
      rfl
  | [p] => by
      simp only [PlusCatalogue.capPorts, inLettersC, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
  | p :: q :: ps => by
      have ih := inLettersC_capPorts_plus (q :: ps)
      have hd := (rot_idPorts_letters Cat ws (dualPorts (q :: ps))).1
      have hi := (rot_idPorts_letters Cat ws (q :: ps)).1
      simp only [PlusCatalogue.capPorts, inLettersC, hd, hi, pws_dualPorts]
      have hc : Cat.pws ws (p :: q :: ps) = portWordAt 𝐖 p ++ Cat.pws ws (q :: ps) := by
        simp only [PlusCatalogue.pws, List.flatMap_cons]
      rw [hc]
      simp [WordNode.dualWord, List.map_append, List.reverse_append, List.append_assoc]

variable {Cat ws}

/-- **The output letters of the map of the form inside the expansion of a map of a rotated form**, in a text typed by
letters: the letters of the ports, then those of the rest. -/
theorem rotMapE_child_out {J G : CExpr P.R.signature} {Lw Pp Rs : List (ℕ × Bool)}
    (h : LetTyped P.X 𝐖 (Cat.rotMapE ws J G Lw Pp Rs)) :
    outLettersC P.X 𝐖 J = (Cat.pws ws Pp ++ Cat.pws ws Rs).map 𝐥 := by
  obtain ⟨-, ⟨-, ⟨-, -, hC⟩, -⟩, -⟩ := h
  have hQ := (rot_idPorts_letters Cat ws (dualPorts Pp)).2
  have hP := (rot_idPorts_letters Cat ws Pp).2
  have hR := (rot_idPorts_letters Cat ws (Rs ++ Pp)).1
  simp only [outLettersC, inLettersC, hQ, hP, hR, inLettersC_capPorts_plus, pws_dualPorts] at hC
  have hw : Cat.pws ws (Rs ++ Pp) = Cat.pws ws Rs ++ Cat.pws ws Pp := by
    simp only [PlusCatalogue.pws, List.flatMap_append]
  rw [hw] at hC
  simp only [List.map_append, List.append_assoc, List.append_cancel_left_eq] at hC
  have hC' : outLettersC P.X 𝐖 J ++ (Cat.pws ws Pp).map 𝐥 =
      ((Cat.pws ws Pp).map 𝐥 ++ (Cat.pws ws Rs).map 𝐥) ++ (Cat.pws ws Pp).map 𝐥 := by
    rw [hC, List.append_assoc]
  rw [List.map_append]
  exact List.append_cancel_right hC'

/-! ## The output letters of the disc of the map of a rotated form -/

section Disc

variable (Cat ws) (oR oL : Option (RotSide P))

local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐋" w:arg => List.map P.X.letterOf w

/-- A local tensor in front of a disc keeps the output letters of the disc. -/
theorem outLettersC_local (v : Word) (e : Term Letter (Section14Composite.Piece P)) (Δ : 𝔻) :
    outLettersC P.X 𝐖 (𝐅 (.local v (some e) (.disc Δ .nil))) = outLettersC P.X 𝐖 (𝐅 Δ) := by
  change outLettersC P.X 𝐖 (.comp (flatten Cat ws e)
    (.tensor (𝐅 Δ) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws [])))) = _
  have h := (rot_idPorts_letters Cat ws (Section14Composite.leafPorts Cat ws [])).2
  simp only [outLettersC, h]
  simp [Section14Composite.leafPorts, PlusCatalogue.pws]

theorem outLettersC_incl (Δ : 𝔻) :
    outLettersC P.X 𝐖 (𝐅 (inclR oR oL (inclL Cat oR oL Δ))) = outLettersC P.X 𝐖 (𝐅 Δ) := by
  cases oR <;> cases oL <;> simp only [inclR, inclL, outLettersC_local]

theorem outLettersC_adj (Δ : 𝔻) :
    outLettersC P.X 𝐖 (𝐅 (adjL Cat oR oL (adjR Cat oR oL Δ))) = outLettersC P.X 𝐖 (𝐅 Δ) := by
  cases oL <;> cases oR <;> simp only [adjL, adjR, outLettersC_local]

theorem outLettersC_seam (s : Option (RotSide P) × Option (RotSide P)) (Δ : 𝔻) :
    outLettersC P.X 𝐖 (𝐅 (seamDisc Cat oR oL s Δ)) = outLettersC P.X 𝐖 (𝐅 Δ) := by
  obtain ⟨sR, sL⟩ := s
  cases sL <;> cases sR <;> simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, outLettersC_local]

/-- **A wrap by a port** puts the letters of the port before the output letters of the disc and those of the dual
string after them. -/
theorem outLettersC_rotWrap (hW : Cat.WordsListed ws) (q : ℕ × Bool) (Δ : 𝔻) :
    outLettersC P.X 𝐖 (𝐅 (rotWrap Cat ws oR oL q Δ)) =
      𝐋 (Cat.pws ws [q]) ++ outLettersC P.X 𝐖 (𝐅 Δ) ++ 𝐋 (WordNode.dualWord (Cat.pws ws [q])) := by
  let w := Cat.pws ws [q]
  let z := dualStr (𝐊) w
  have hw : Cat.Listed w := pws_listedW Cat ws hW [q]
  have hz : Cat.Listed z := by
    rw [show z = WordNode.dualWord w from dualStr_eq Cat ws w]
    rw [← pws_dualPorts]; exact pws_listedW Cat ws hW _
  change outLettersC P.X 𝐖 (.comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws
      (rotSideColours Cat oR ++ rotSideColours Cat oL))) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)))
    (.comp (.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws z)))
      (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w))
        (.tensor (𝐅 Δ) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws z)))))) = _
  have ha := (rot_idPorts_letters Cat ws (Section14Composite.leafPorts Cat ws w)).2
  have hd := (rot_idPorts_letters Cat ws (Section14Composite.leafPorts Cat ws z)).2
  simp only [outLettersC, ha, hd, pws_leafPorts w hw, pws_leafPorts z hz, List.append_assoc]
  rw [show z = WordNode.dualWord w from dualStr_eq Cat ws w]

/-- **The wraps by a list of ports with the seams**: the letters of the ports, the output letters of the disc inside,
the letters of the dual string. -/
theorem outLettersC_rotWraps (hW : Cat.WordsListed ws) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)) (Δ : 𝔻),
    outLettersC P.X 𝐖 (𝐅 (rotWraps' Cat ws oR oL ss D Δ)) =
      𝐋 (Cat.pws ws D) ++ outLettersC P.X 𝐖 (𝐅 Δ) ++ 𝐋 (WordNode.dualWord (Cat.pws ws D))
  | _, [], Δ => by simp [rotWraps', PlusCatalogue.pws, WordNode.dualWord]
  | _, [q], Δ => by simp only [rotWraps']; exact outLettersC_rotWrap Cat ws oR oL hW q Δ
  | ss, q :: q' :: rest, Δ => by
      simp only [rotWraps']
      rw [outLettersC_rotWrap Cat ws oR oL hW, outLettersC_seam,
        outLettersC_rotWraps hW ss.tail (q' :: rest) Δ]
      have hc : Cat.pws ws (q :: q' :: rest) = Cat.pws ws [q] ++ Cat.pws ws (q' :: rest) := by
        simp only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hc]
      simp [WordNode.dualWord, List.map_append, List.reverse_append, List.append_assoc]

/-- **The output letters of the map of the form inside the disc with the seams of a map of a rotated form**, in a text
typed by letters, the ports being nonempty: the letters of the ports, then those of the rest. -/
theorem rotDisc'_child_out (hW : Cat.WordsListed ws) (ss : List (Option (RotSide P) × Option (RotSide P)))
    {c₁ c₂ : List Item} (dJ : 𝔻) (hne : Cat.ports ws c₁ ≠ [])
    (h : LetTyped P.X 𝐖 (𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))) :
    outLettersC P.X 𝐖 (𝐅 dJ) = 𝐋 (Cat.pws ws (Cat.ports ws c₁) ++ Cat.pws ws (Cat.ports ws c₂)) := by
  rw [rotDisc'_flatten_pair] at h
  obtain ⟨-, -, hC⟩ := h
  have hr : rotPorts Cat ws c₁ = dualPorts (Cat.ports ws c₁) := by
    have hd : dualPorts (Cat.ports ws c₁) ≠ [] := by simpa [dualPorts] using hne
    unfold rotPorts
    split
    · exact absurd ‹_› hd
    · rfl
  have hY : Cat.Listed (Cat.pws ws (Cat.ports ws c₁)) := pws_listedW Cat ws hW _
  have hYZ : Cat.Listed (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁)) := fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact pws_listedW Cat ws hW _ a h
    · exact hY a h
  have h0 := (rot_idPorts_letters Cat ws []).1
  have h2 := (rot_idPorts_letters Cat ws (Section14Composite.leafPorts Cat ws
    (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁)))).1
  have hM : outLettersC P.X 𝐖 (𝐅 (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ)) =
      𝐋 (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) ++ outLettersC P.X 𝐖 (𝐅 dJ) ++
        𝐋 (Cat.pws ws (Cat.ports ws c₁)) := by
    rw [rotMidDisc, outLettersC_incl, outLettersC_rotWraps Cat ws oR oL hW, outLettersC_adj, hr, pws_dualPorts,
      dualWord_dualWord]
  rw [hM] at hC
  simp only [inLettersC] at hC
  rw [h0, h2, inLettersC_capPorts_plus, pws_leafPorts _ hY, pws_leafPorts _ hYZ] at hC
  simp only [PlusCatalogue.pws, List.flatMap_nil, List.map_nil, List.nil_append, List.map_append,
    List.append_assoc, List.append_cancel_left_eq] at hC
  have hC' : outLettersC P.X 𝐖 (𝐅 dJ) ++ 𝐋 (Cat.pws ws (Cat.ports ws c₁)) =
      (𝐋 (Cat.pws ws (Cat.ports ws c₁)) ++ 𝐋 (Cat.pws ws (Cat.ports ws c₂))) ++ 𝐋 (Cat.pws ws (Cat.ports ws c₁)) := by
    simpa only [PlusCatalogue.pws, List.append_assoc] using hC
  rw [List.map_append]
  exact List.append_cancel_right hC'

end Disc

/-! ## The unit labels of the inserted prefix -/

section Labels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RT : RecordDatum L} {n d : ℕ}
  {code : RT.Perms ↪ Fin d}

/-- **The occurrences of the inserted prefix read the unit label** where their entries of the tuple are the code of
`1`. -/
theorem rotTopLabels_of_codes {ks : List (Option (Fin n))} {y : List (Fin d)} {v m : ℕ}
    (h : ∀ j < m, ks[j]? = some none → y[v + j]? = some (code 1)) : RotTopLabels code ks y v m := by
  intro j hj hk
  rw [h j hj hk]
  simp [Expr.decodePerm_code]

/-- **The occurrences of the inserted prefix read the unit label, through keys**: every occurrence of the prefix has a
key of a local tensor of the disc of a map of a rotated form (`.rot i j none`), and the entry of the tuple at every such
key is the code of `1`. -/
theorem rotTopLabels_of_keys {ks : List (Option (Fin n))} {y : List (Fin d)} {v m : ℕ} (keys : List PlusVarKey)
    (hk : ∀ j < m, ks[j]? = some none → ∃ i' j', keys[v + j]? = some (.rot i' j' none))
    (hone : ∀ (p i' j' : ℕ), keys[p]? = some (PlusVarKey.rot i' j' none) → y[p]? = some (code 1)) :
    RotTopLabels code ks y v m :=
  rotTopLabels_of_codes fun j hj hn => by
    obtain ⟨i', j', h⟩ := hk j hj hn
    exact hone _ i' j' h

end Labels

/-! ## The port half in typed texts -/

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- **The port half at the disc of the map of a rotated form in texts typed by letters**: as `rotPortsHalf_plusL`,
the output letters of the map of the form and of its disc read off the typing of the two texts. -/
theorem rotPortsHalf_plusT
    (ht : PosAt cT 𝐓 o i vb)
    (hp : PosAtL 𝐨 1 cD 𝐄 oD iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hcT : LetTyped P.X 𝐖 cT) (hc : LetTyped P.X 𝐖 cD)
    (hne : 𝐩𝐬 ≠ []) (hlt : ∀ q ∈ 𝐩𝐬, q.1 < Cat.n1 ws)
    (hJ : NodeSim T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      J 𝐉 (𝐨𝐂 + leafCount 𝐐) 𝐨𝐉 (𝐯𝐂 + nVars 𝐐) 𝐕 (permLift (𝐨 𝐏) l) (permLift (𝐨 𝐏) l))
    (hl : RotTopLabels code 𝐌.varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐧 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (hG₁ : ∀ j x, j < 𝐧 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = 𝐟 j)
    (hG₂ : ∀ j < 𝐧, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = 𝐟 j)
    (hread : ∀ e ∈ 𝐑𝐄, ∀ x y, letterAtEntry 𝐖 𝐄 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2)) :
    RotPortsHalf T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐄 o vb oD vbD l l := by
  obtain ⟨ρd, hL⟩ := ht.exists_posAtL (outP := 𝐨) (1 : H)
  have hJl := rotMapE_child_out (letTyped_of_posAtL hL hcT)
  have hLJ := (rotDisc'_child_out Cat ws oR oL hW ss dJ hne (letTyped_of_posAtL hp hc)).trans hJl.symm
  exact rotPortsHalf_plusL ht hp hact hone hσ hW hc hne hlt hJ hLJ hJl hl hocc hin hout hG₁ hG₂ hread

end SymPlGH.Paper.Section14Record
