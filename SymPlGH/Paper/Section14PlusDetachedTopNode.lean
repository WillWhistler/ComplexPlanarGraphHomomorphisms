module

public import SymPlGH.Paper.Section14PlusDetachedTopLabel

/-!
# A detached tree simulated by its written-out disc (Section 14.10, Lemma 14.47)

The expansion `incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)` of a detached tree is simulated by
the written-out disc `T_top ; (D_φ ⊗ 1)` up to the cups placed later in `D_φ` (`nodeSimS_detTop`): its steps by
`tside_detTop`, its source (the legs of `incl`, with no move) by the copy of `incl`, its target (`1_Y`) through the
letters of the target of `φ` and the simulation of `φ` by `D_φ`, and its top label by `topCL_detachedE` and
`topCL_detTop`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) 1 cD yD
local notation "𝐭𝐜" => topCL code act inProgram outP

theorem detSlice {α : Type} (L : List α) (a N b c : ℕ) (h : b + c ≤ N) :
    (((L.drop a).take N).drop b).take c = (L.drop (a + b)).take c := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem detSlice0 {α : Type} (L : List α) (a N c : ℕ) (h : c ≤ N) :
    ((L.drop a).take N).take c = (L.drop a).take c := by
  rw [List.take_take, Nat.min_eq_left h]

variable {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two dF E0 : CExpr P.R.signature}

local notation "𝐢𝐀" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)
local notation "𝐢𝐁" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s false)
local notation "𝐂𝐋" => Cat.crossLeft ws s false Y
local notation "𝐈𝐘" => Cat.idPorts ws Y
local notation "𝐋𝐢" => leafCount incl
local notation "𝐋𝐨" => leafCount one
local notation "𝐨𝐓" => o + leafCount incl + 1 + leafCount one
local notation "𝐨𝐂" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2
local notation "𝐨𝟐" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2 + leafCount (Cat.crossLeft ws s false Y)
local notation "𝐨𝐘" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
  leafCount (Cat.crossLeft ws s false Y) + leafCount two
local notation "𝐅" => fun g : ℕ => lm ((((runTgt 𝐖 tm 𝐨𝐓)[g]?).map fun a => a.1).getD (0, 0))
local notation "𝐓𝐏" => detTopE Cat ws s incl one two
local notation "𝐌𝟏" => CExpr.tensor 𝐢𝐀 (.tensor (.comp one tm) 𝐢𝐁)
local notation "𝐌𝟐𝟑" => CExpr.comp (.tensor 𝐢𝐀 (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))
local notation "𝐍𝟏" => CExpr.tensor 𝐢𝐀 (.tensor one 𝐢𝐁)
local notation "𝐍𝟐𝟑" => CExpr.tensor (.comp (.tensor 𝐢𝐀 (.cup (Cat.colourPort ws s false))) (.tensor two 𝐢𝐀))
  (.tensor 𝐢𝐁 𝐢𝐁)

set_option maxHeartbeats 8000000 in
/-- **A detached tree simulated by its written-out disc**, up to the cups placed later in the disc of the tree. -/
theorem nodeSimS_detTop (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hactMul : ∀ t a b, act t (a * b) = act t a * act t b) {o i vb oD iD vbD : ℕ} {l : H} {σ : ℕ → ℕ}
    (hcolT : Cat.colourLetter s true ∈ Cat.letters) (hcolF : Cat.colourLetter s false ∈ Cat.letters)
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 ws)
    (ht : PosAt cT (detachedE Cat ws s Y incl one tm two) o i vb)
    (hd : PosAtL outP 1 cD (.comp 𝐓𝐏 (.tensor dF E0)) oD iD vbD l)
    (hJ : NodeSimS T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD σ tm dF 𝐨𝐓
      (oD + leafCount 𝐓𝐏) (vb + nVars incl + nVars one) (vbD + nVars 𝐓𝐏) l l)
    (honeS : ∀ o', runSrc 𝐖 one o' = []) (htwoS : ∀ o', (runSrc 𝐖 two o').length = 2)
    (htwoT0 : ∀ o', runTgt 𝐖 two o' = []) (hE0t : ∀ o', runTgt 𝐖 E0 o' = [])
    (hbI : BandsOne T code act inProgram outP X 𝐖 incl) (hbO : BandsOne T code act inProgram outP X 𝐖 one)
    (hb2 : BandsOne T code act inProgram outP X 𝐖 two)
    (hsI : ∀ f, selAfterOcc f incl = false) (hsO : ∀ f, selAfterOcc f one = false)
    (hs2 : ∀ f, selAfterOcc f two = false)
    (hinclS : ∀ ρ v y j, movesPerm (srcMoves T code act inProgram outP X 𝐖 ρ incl v y j) = 1)
    (hlmC : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < 𝐨𝐓 → lm x = (oD + (x.1 - o), x.2))
    (hlm2 : ∀ x : ℕ × ℕ, U x → 𝐨𝟐 ≤ x.1 → x.1 < 𝐨𝐘 → lm x = (oD + 𝐋𝐢 + 𝐋𝐨 + 4 + (x.1 - 𝐨𝟐), x.2))
    (hlmCL : ∀ x : ℕ × ℕ, U x → 𝐨𝐂 ≤ x.1 → x.1 < 𝐨𝟐 →
      ∃ g, crossLeftIdx Cat ws s false Y.reverse 𝐨𝐂 x = some g ∧ lm x = 𝐅 g)
    (hlmIY : ∀ x : ℕ × ℕ, U x → 𝐨𝐘 ≤ x.1 → x.1 < 𝐨𝐘 + leafCount 𝐈𝐘 →
      ∃ g, identsLetter (portLens 𝐖 Y) (x.1 - 𝐨𝐘) x.2 = some g ∧ lm x = 𝐅 g)
    (htm : ∀ k (a : ℕ × ℕ), ((runTgt 𝐖 tm 𝐨𝐓).map Prod.fst)[k]? = some a → lm a = 𝐅 k)
    (hUa : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 𝐈𝐘 𝐨𝐘)[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm 𝐨𝐓)[k]? = some a ∧ U a.1)
    (hnoA : ¬ U (o + 𝐋𝐢, 0)) (hnoB : ¬ U (𝐨𝐓 + leafCount tm, 0)) (hnoA2 : ¬ U (𝐨𝐓 + leafCount tm + 1, 0))
    (hnoO : ∀ x ∈ (runTgt 𝐖 one (o + 𝐋𝐢 + 1)).map Prod.fst, ¬ U x)
    (hiA : inProgram 𝐢𝐀 = outP 𝐢𝐀) (hoB : outP 𝐢𝐁 = 1) (hfE : OccFree E0 = true) (hoE : outP E0 = 1)
    (hNE : nVars E0 = 0) (hM : outP 𝐌𝟏 = outP 𝐌𝟐𝟑) (hIQ : outP incl = outP (.comp 𝐍𝟏 𝐍𝟐𝟑)) (hN : outP 𝐍𝟏 = outP 𝐍𝟐𝟑)
    (hτ1 : permTwist (outP one) (outP tm) l = permTwist (outP 𝐓𝐏) (outP (.tensor dF E0)) l)
    (hτ2 : permTwist (outP incl) (outP (.comp 𝐌𝟏 𝐌𝟐𝟑)) l = permTwist (outP 𝐓𝐏) (outP (.tensor dF E0)) l)
    (hsl : (yT.drop vb).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
      (yT.drop (vb + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one))
    (htwoT : ∀ ρ, 𝐭𝐜 two ((yT.drop (vb + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1)
    (htwoD : ∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1) :
    NodeSimS T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD σ
      (detachedE Cat ws s Y incl one tm two) (.comp 𝐓𝐏 (.tensor dF E0)) o oD vb vbD l l := by
  have hJT : TSideSim T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD tm 𝐨𝐓
      (vb + nVars incl + nVars one) (permLift (outP 𝐢𝐁) l) := by
    rw [hoB, show permLift (1 : H) l = l by simp [permLift]]
    exact hJ.toTSide
  have hTS := tside_detTop hact hcolT hcolF hps ht hd.compL hJT honeS htwoS hbI hbO hb2 hsI hsO hs2 hlmC hlm2 hlmCL
    hlmIY htm hnoA hnoB hnoA2 hnoO
  refine NodeSimS.ofTSide hTS ?_ ?_ ?_
  · -- the source: the legs of `incl`
    intro j x hx hu
    have hx' : (runSrc 𝐖 incl o)[j]? = some x := hx
    rw [runSrc_offset, List.getElem?_map, Option.map_eq_some_iff] at hx'
    obtain ⟨y0, hy0, rfl⟩ := hx'
    have hb := runSrc_bound 𝐖 incl 0 y0 (List.mem_of_getElem? hy0)
    refine ⟨(y0.1.1 + oD, y0.1.2), ?_, ?_, ?_⟩
    · show ((runSrc 𝐖 incl oD)[j]?).map Prod.fst = _
      rw [runSrc_offset, List.getElem?_map, hy0]
      rfl
    · rw [hlmC _ hu (by simp [shiftLB, shiftL]) (by simp only [shiftLB, shiftL]; omega)]
      simp only [shiftLB, shiftL, Nat.add_sub_cancel]
      rw [Nat.add_comm]
      exact WireMove.refl _
    · unfold detachedE detTopE
      simp only [detSrcMoves_comp, hinclS]
  · -- the target: `1_Y`
    intro k x hx hu
    have hx' : (runTgt 𝐖 two _ ++ runTgt 𝐖 𝐈𝐘 _)[k]? = some x := hx
    rw [htwoT0, List.nil_append, detRunTgt_congr (o' := 𝐨𝐘) (by simp only [leafCount]; try omega)] at hx'
    obtain ⟨a, ha, hua⟩ := hUa k x hx' hu
    obtain ⟨h1, h2, hid⟩ := idPorts_tgt_idx Y 𝐨𝐘 k x hx'
    obtain ⟨g, hg, hlx⟩ := hlmIY x.1 hu h1 h2
    rw [hid, Option.some.injEq] at hg
    subst hg
    obtain ⟨z, hz, hw⟩ := hJ.tgt k a ha hua
    refine ⟨z, ?_, ?_⟩
    · have hlt : σ k < (runTgt 𝐖 dF (oD + leafCount 𝐓𝐏)).length := by
        rcases hq : (runTgt 𝐖 dF (oD + leafCount 𝐓𝐏))[σ k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      show ((runTgt 𝐖 dF (oD + leafCount 𝐓𝐏) ++ runTgt 𝐖 E0 _)[σ k]?).map Prod.fst = _
      rw [List.getElem?_append_left hlt]
      exact hz
    · rw [hlx]
      simp only [ha, Option.map_some, Option.getD_some]
      exact hw
  · -- the top label
    have hNCL : nVars 𝐂𝐋 = 0 := nVars_of_cexprNoVars _ (cexprNoVars_crossLeft Cat ws s false Y)
    have hNIY : nVars 𝐈𝐘 = 0 := nVars_of_cexprNoVars _ (cexprNoVars_idPorts Cat ws Y)
    have hNT : (CExpr.varKinds (detachedE Cat ws s Y incl one tm two)).length =
        nVars incl + nVars one + nVars tm + nVars two := by
      show nVars (detachedE Cat ws s Y incl one tm two) = _
      unfold detachedE
      simp only [detNVars_comp, detNVars_tensor, detNVars_identity, hNCL, hNIY]; omega
    have hNTP : nVars 𝐓𝐏 = nVars incl + nVars one + nVars two := by
      unfold detTopE
      simp only [detNVars_comp, detNVars_tensor, detNVars_identity, detNVars_cup]; omega
    have hND : (CExpr.varKinds (CExpr.comp 𝐓𝐏 (.tensor dF E0))).length = nVars 𝐓𝐏 + nVars dF := by
      show nVars (CExpr.comp 𝐓𝐏 (.tensor dF E0)) = _
      simp only [detNVars_comp, detNVars_tensor, hNE]; omega
    rw [hNT, hND]
    rw [topCL_detachedE hact hone hiA hoB hM _ l (fun ρ => by
        rw [detSlice _ _ _ _ _ (by omega)]; simpa only [Nat.add_assoc] using htwoT ρ),
      topCL_detTop hact hone hiA hoB hfE hoE hIQ hN _ l (fun ρ => by
        rw [detSlice _ _ _ _ _ (by rw [hNTP]; omega)]; simpa only [Nat.add_assoc] using htwoD ρ)]
    rw [detSlice _ _ _ _ _ (by omega), detSlice _ _ _ _ _ (by omega), detSlice0 _ _ _ _ (by omega),
      detSlice _ _ _ _ _ (by omega), detSlice _ _ _ _ _ (by rw [hNTP]; omega), detSlice0 _ _ _ _ (by rw [hNTP]; omega)]
    have htop := hJ.top
    simp only [nVars] at htop ⊢
    rw [← Nat.add_assoc, htop, hτ1, hτ2, hactMul, hsl.1, hsl.2, mul_assoc]

end SymPlGH.Paper.Section14Record
