module

public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSide
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTop

/-!
# A closing simulated by its disc (Section 14.10, Lemma 14.47)

The expansion of a closing in `D⁺` is `x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`, its disc the pairing of the disc of the node at
the string of `p`, written out as `t ; (1_L ⊗ cap_p ⊗ 1_R)` with one identity per letter. Given the simulation of the
node by its disc and the letters the entries of the closing give (the identities at the target of the disc, the cap at
the cap), the closing is simulated by its disc (`nodeSim_close`): the band below the node goes through the simulation of
the node and the band of the disc, the target through the identities, the top label is that of the node.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Letters

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Ports of one letter each: the letters of their identities are the ports. -/
theorem portLens_sum_of_one {qs : List (ℕ × Bool)} (hq : ∀ q ∈ qs, (portWordAt (Cat.plusProgram ws) q).length = 1) :
    (portLens (Cat.plusProgram ws) qs).sum = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [portLens, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [hq q (by simp), ih fun q' h => hq q' (by simp [h])]
    omega

/-- The letters of the source of a cap at two leaves: the same places at the two leaves. -/
theorem runSrc_cap_at (w : ℕ × Bool) (o o' k : ℕ) (y : (ℕ × ℕ) × Bool)
    (hy : (runSrc (Cat.plusProgram ws) (CExpr.cap w : CExpr P.R.signature) o)[k]? = some y) :
    y.1.1 = o ∧ y.1.2 < (portWordAt (Cat.plusProgram ws) w).length ∧
      (runSrc (Cat.plusProgram ws) (CExpr.cap w : CExpr P.R.signature) o')[k]? = some ((o', y.1.2), y.2) := by
  have h0 := runSrc_shift (Cat.plusProgram ws) (CExpr.cap w : CExpr P.R.signature) 0 o
  have h0' := runSrc_shift (Cat.plusProgram ws) (CExpr.cap w : CExpr P.R.signature) 0 o'
  rw [Nat.zero_add] at h0 h0'
  rw [h0, List.getElem?_map] at hy
  obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hm : y0 ∈ runSrc (Cat.plusProgram ws) (CExpr.cap w : CExpr P.R.signature) 0 := List.mem_of_getElem? hy0
  simp only [runSrc, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at hm
  rw [h0', List.getElem?_map, hy0]
  rcases hm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    simp [shiftLB, shiftL, hq]

end Letters

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD iD vbD : ℕ} {l lD : H} {J dJ : CExpr P.R.signature}
  {ps₁ ps₂ qs₁ qs₂ : List (ℕ × Bool)} {pc : ℕ × Bool}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐙" => CExpr.tensor (Cat.idPorts ws ps₁) (.tensor (.cap pc) (Cat.idPorts ws ps₂))
local notation "𝐙'" => CExpr.tensor (Cat.idPorts ws qs₁) (.tensor (.cap pc) (Cat.idPorts ws qs₂))
local notation "𝐄" => CExpr.comp J 𝐙
local notation "𝐃" => CExpr.comp dJ 𝐙'
local notation "𝐨𝐋" => o + leafCount J
local notation "𝐨𝐂" => o + leafCount J + leafCount (Cat.idPorts ws ps₁)
local notation "𝐧" => (portLens 𝐖 ps₁).sum
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes 1 cD yD

theorem occless_closeZ : Occless (CExpr.tensor (Cat.idPorts ws ps₁) (.tensor (.cap pc) (Cat.idPorts ws ps₂))) :=
  ⟨occless_idPorts Cat ws _, trivial, occless_idPorts Cat ws _⟩

/-- The source letters of the part below a closing and of the part below its pairing agree through the letters that
the entries of the closing give. -/
theorem closeZ_src
    (hq₁ : ∀ q ∈ qs₁, (portWordAt 𝐖 q).length = 1) (hn₁ : qs₁.length = 𝐧)
    (hL : ∀ (x : ℕ × ℕ) j, 𝐨𝐋 ≤ x.1 → identsLetter (portLens 𝐖 ps₁) (x.1 - 𝐨𝐋) x.2 = some j → U x →
      ((runTgt 𝐖 𝐃 oD).map Prod.fst)[j]? = some (lm x))
    (hC : ∀ x : ℕ × ℕ, x.1 = 𝐨𝐂 → x.2 < (portWordAt 𝐖 pc).length → U x →
      lm x = (oD + leafCount dJ + leafCount (Cat.idPorts ws qs₁), x.2))
    (hR : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 + 1 ≤ x.1 → identsLetter (portLens 𝐖 ps₂) (x.1 - (𝐨𝐂 + 1)) x.2 = some j → U x →
      ((runTgt 𝐖 𝐃 oD).map Prod.fst)[qs₁.length + j]? = some (lm x))
    {k : ℕ} {b : ℕ × ℕ} (hb : ((runSrc 𝐖 𝐙 𝐨𝐋).map Prod.fst)[k]? = some b) (hu : U b) :
    ((runSrc 𝐖 𝐙' (oD + leafCount dJ)).map Prod.fst)[k]? = some (lm b) := by
  have hlc : leafCount (CExpr.cap pc : CExpr P.R.signature) = 1 := rfl
  have hs₁ : (runSrc 𝐖 (Cat.idPorts ws ps₁) 𝐨𝐋).length = 𝐧 := wireIdents_length Cat ws ps₁ _
  have hs₁' : ∀ o', (runSrc 𝐖 (Cat.idPorts ws qs₁) o').length = 𝐧 := fun o' => by
    rw [wireIdents_length, portLens_sum_of_one Cat ws hq₁, hn₁]
  have hcap : ∀ o', (runSrc 𝐖 (CExpr.cap pc : CExpr P.R.signature) o').length = 2 * (portWordAt 𝐖 pc).length := by
    intro o'; simp only [runSrc, lettersAt, List.length_append, List.length_reverse, List.length_map,
      List.length_range]; omega
  have hZs : ∀ o', runSrc 𝐖 𝐙 o' = runSrc 𝐖 (Cat.idPorts ws ps₁) o' ++
      (runSrc 𝐖 (CExpr.cap pc : CExpr P.R.signature) (o' + leafCount (Cat.idPorts ws ps₁)) ++
        runSrc 𝐖 (Cat.idPorts ws ps₂) (o' + leafCount (Cat.idPorts ws ps₁) + 1)) := fun o' => rfl
  have hZs' : ∀ o', runSrc 𝐖 𝐙' o' = runSrc 𝐖 (Cat.idPorts ws qs₁) o' ++
      (runSrc 𝐖 (CExpr.cap pc : CExpr P.R.signature) (o' + leafCount (Cat.idPorts ws qs₁)) ++
        runSrc 𝐖 (Cat.idPorts ws qs₂) (o' + leafCount (Cat.idPorts ws qs₁) + 1)) := fun o' => rfl
  have hDt : runTgt 𝐖 𝐃 oD = runTgt 𝐖 (Cat.idPorts ws qs₁) (oD + leafCount dJ) ++
      ([] ++ runTgt 𝐖 (Cat.idPorts ws qs₂) (oD + leafCount dJ + leafCount (Cat.idPorts ws qs₁) + 1)) := rfl
  rw [List.getElem?_map] at hb
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [List.getElem?_map]
  rw [hZs] at hy
  rw [hZs']
  rw [hDt] at hL hR
  by_cases hk : k < 𝐧
  · rw [List.getElem?_append_left (by omega)] at hy
    rw [List.getElem?_append_left (by rw [hs₁']; omega), runSrc_idPortsR]
    obtain ⟨ho, hi⟩ := identsLetter_src Cat ws ps₁ _ _ _ hy
    have h := hL y.1 k ho hi hu
    rw [List.getElem?_map, List.getElem?_append_left (by rw [← runSrc_idPortsR, hs₁']; omega)] at h
    exact h
  rw [List.getElem?_append_right (by omega), hs₁] at hy
  rw [List.getElem?_append_right (by rw [hs₁']; omega), hs₁']
  by_cases hk' : k - 𝐧 < 2 * (portWordAt 𝐖 pc).length
  · rw [List.getElem?_append_left (by rw [hcap]; omega)] at hy
    rw [List.getElem?_append_left (by rw [hcap]; omega)]
    obtain ⟨h1, h2, h3⟩ := runSrc_cap_at Cat ws pc _ (oD + leafCount dJ + leafCount (Cat.idPorts ws qs₁)) _ y hy
    rw [h3, hC y.1 h1 h2 hu]
    rfl
  rw [List.getElem?_append_right (by rw [hcap]; omega), hcap] at hy
  rw [List.getElem?_append_right (by rw [hcap]; omega), hcap]
  obtain ⟨ho, hi⟩ := identsLetter_src Cat ws ps₂ _ _ _ hy
  have h := hR y.1 _ ho hi hu
  have hl1 : (runTgt 𝐖 (Cat.idPorts ws qs₁) (oD + leafCount dJ)).length = 𝐧 := by
    rw [← runSrc_idPortsR, hs₁']
  rw [List.getElem?_map, List.getElem?_append_right (by rw [hl1]; omega), hl1, List.nil_append,
    ← runSrc_idPortsR, hn₁] at h
  simpa only [show 𝐧 + (k - 𝐧 - 2 * (portWordAt 𝐖 pc).length) - 𝐧 = k - 𝐧 - 2 * (portWordAt 𝐖 pc).length by omega]
    using h

/-- **A closing simulated by its disc.** The expansion `x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})` of the closing stands at the
leaf `o` of the text `cT`, its disc `t ; (1_L ⊗ cap_p ⊗ 1_R)` at the leaf `oD` of the disc text `cD`, read at the right
lift `lD`. The inputs: the simulation of the node `x` by its disc `t`, the identities `L`, `R` of one letter each and
as many as the letters of `c₁`, `d₂`, the outputs of the two sides equal to those of the parts below them, and the
letters the entries of the closing give: the identities go to the target of the disc, the cap to the cap. -/
theorem nodeSim_close
    (ht : PosAt cT 𝐄 o i vb) (hp : PosAtL outP 1 cD 𝐃 oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hJ : NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD J dJ o oD vb vbD l lD)
    (hq₁ : ∀ q ∈ qs₁, (portWordAt 𝐖 q).length = 1) (hq₂ : ∀ q ∈ qs₂, (portWordAt 𝐖 q).length = 1)
    (hn₁ : qs₁.length = 𝐧) (hn₂ : qs₂.length = (portLens 𝐖 ps₂).sum)
    (hoT : outP J = outP 𝐙) (hoD : outP dJ = outP 𝐙')
    (hL : ∀ (x : ℕ × ℕ) j, 𝐨𝐋 ≤ x.1 → identsLetter (portLens 𝐖 ps₁) (x.1 - 𝐨𝐋) x.2 = some j → U x →
      ((runTgt 𝐖 𝐃 oD).map Prod.fst)[j]? = some (lm x))
    (hC : ∀ x : ℕ × ℕ, x.1 = 𝐨𝐂 → x.2 < (portWordAt 𝐖 pc).length → U x →
      lm x = (oD + leafCount dJ + leafCount (Cat.idPorts ws qs₁), x.2))
    (hR : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 + 1 ≤ x.1 → identsLetter (portLens 𝐖 ps₂) (x.1 - (𝐨𝐂 + 1)) x.2 = some j → U x →
      ((runTgt 𝐖 𝐃 oD).map Prod.fst)[qs₁.length + j]? = some (lm x)) :
    NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD 𝐄 𝐃 o oD vb vbD l lD := by
  have hlc : leafCount (CExpr.cap pc : CExpr P.R.signature) = 1 := rfl
  have hZ : TSideSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD 𝐙 𝐨𝐋 (vb + nVars J) l :=
    .tensor (.wireIds ht.compR.tens_l)
      (.tensor (.leaf ht.compR.tens_r.tens_l rfl (by simp [leavesFrom])) (.wireIds ht.compR.tens_r.tens_r))
  have hfZ' : OccFree 𝐙' = true := Occless.occFree (occless_closeZ (Cat := Cat))
  have hfZ : OccFree 𝐙 = true := Occless.occFree (occless_closeZ (Cat := Cat))
  have hW := hp.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram) (X := X) (ws := 𝐖)
    (passes := passes) (y := yD)
  refine NodeSim.ofTSide (TSideSim.comp hJ.toTSide hZ ?_) ?_ ?_ ?_
  · intro k a b ha hb hua hub
    rw [movesPerm_srcMoves_of_labelsOne hact l 𝐙 _ yT k (labelsOne_of_occless code 𝐙 _ occless_closeZ)]
    rw [List.getElem?_map] at ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨z, hz, hwz⟩ := hJ.tgt k x hx hua
    have hb' := closeZ_src hq₁ hn₁ hL hC hR hb hub
    have hzb := hW.free hact hfZ' (by rwa [List.getElem?_map]) hb'
    simpa using hwz.trans hzb
  · intro j x hx hu
    obtain ⟨z, h1, h2, h3⟩ := hJ.src j x hx hu
    exact ⟨z, h1, h2, h3⟩
  · intro k x hx hu
    have hs₁ : (runTgt 𝐖 (Cat.idPorts ws ps₁) 𝐨𝐋).length = 𝐧 := by
      rw [← runSrc_idPortsR, wireIdents_length]
    have hEt : runTgt 𝐖 𝐄 o = runTgt 𝐖 (Cat.idPorts ws ps₁) 𝐨𝐋 ++
        ([] ++ runTgt 𝐖 (Cat.idPorts ws ps₂) (𝐨𝐂 + 1)) := rfl
    rw [hEt, List.nil_append] at hx
    refine ⟨lm x.1, ?_, WireMove.refl _⟩
    rw [← List.getElem?_map]
    by_cases hk : k < 𝐧
    · rw [List.getElem?_append_left (by omega)] at hx
      obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws ps₁ _ _ _ hx
      exact hL x.1 k ho hi hu
    · rw [List.getElem?_append_right (by omega), hs₁] at hx
      obtain ⟨ho, hi⟩ := identsLetter_tgt Cat ws ps₂ _ _ _ hx
      have h := hR x.1 _ ho hi hu
      rwa [hn₁, show 𝐧 + (k - 𝐧) = k by omega] at h
  · have hvZ : nVars 𝐙 = 0 := by simp [nVars, CExpr.varKinds]
    have hvZ' : nVars 𝐙' = 0 := by simp [nVars, CExpr.varKinds]
    have hE : (CExpr.varKinds 𝐄).length = nVars J := by
      simp only [nVars, CExpr.varKinds, List.length_append] at hvZ ⊢; omega
    have hD : (CExpr.varKinds 𝐃).length = nVars dJ := by
      simp only [nVars, CExpr.varKinds, List.length_append] at hvZ' ⊢; omega
    rw [topCL_comp_free_right code act inProgram outP hone hact J 𝐙 hfZ hoT,
      topCL_comp_free_right code act inProgram outP hone hact dJ 𝐙' hfZ' hoD, hE, hD, List.take_take,
      List.take_take, min_self, min_self]
    exact hJ.top

end SymPlGH.Paper.Section14Record
