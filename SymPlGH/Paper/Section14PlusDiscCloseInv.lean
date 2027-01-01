module

public import SymPlGH.Paper.Section14PlusDiscCloseSim
public import SymPlGH.Paper.Section14PlusDiscNodeStepApply
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalvesS
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The step of a closing (Section 14.10, Lemma 14.47)

The disc of a closing is the pairing of the disc of its node; after cups placed later it is the pairing of the disc of
the node with cups placed in it, with the identities beside the pairing widened, and around it cups placed at the ends
of its front (`EndWrap`). Written out, the pairing is `t ; Z'` with `t` the written-out disc of the node and `Z'` the
identities and the cap. The expansion `x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})` is simulated by `t ; Z'` when `x` is simulated by
`t` up to its own places and the letters of the part below the node are read at the places of the part below its disc
(`nodeSimS_close`); with the end cups, the invariant of the closing follows from that of its node
(`Record.nodeInvDisc_close`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Sim

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD iD vbD : ℕ} {l lD : H} {J dJ Z' : CExpr P.R.signature}
  {ps₁ ps₂ : List (ℕ × Bool)} {pc : ℕ × Bool} {σ σa : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐙" => CExpr.tensor (Cat.idPorts ws ps₁) (.tensor (.cap pc) (Cat.idPorts ws ps₂))
local notation "𝐒" => NodeSimS T code act inProgram outP X 𝐖 passes lm U cT cD yT yD

/-- **A closing simulated by its disc up to the cups placed later.** The expansion `x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`
stands at the leaf `o` of `cT`, the written-out pairing `t ; Z'` at the leaf `oD` of `cD`, read at the right lift `lD`;
`x` is simulated by `t` up to the places `σa`; the source letters of the part below `x` are read at the places `σa` of
the source of `Z'`, its target letters at the places `σ` of the target of `Z'`. -/
theorem nodeSimS_close
    (ht : PosAt cT (.comp J 𝐙) o i vb) (hp : PosAtL outP 1 cD (.comp dJ Z') oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hJ : 𝐒 σa J dJ o oD vb vbD l lD) (hfZ' : OccFree Z' = true) (hvZ' : nVars Z' = 0)
    (hoT : outP J = outP 𝐙) (hoD : outP dJ = outP Z')
    (hsrc : ∀ k (b : ℕ × ℕ), ((runSrc 𝐖 𝐙 (o + leafCount J)).map Prod.fst)[k]? = some b → U b →
      ((runSrc 𝐖 Z' (oD + leafCount dJ)).map Prod.fst)[σa k]? = some (lm b))
    (htgt : ∀ k (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 𝐙 (o + leafCount J))[k]? = some x → U x.1 →
      ((runTgt 𝐖 Z' (oD + leafCount dJ)).map Prod.fst)[σ k]? = some (lm x.1)) :
    𝐒 σ (.comp J 𝐙) (.comp dJ Z') o oD vb vbD l lD := by
  have hZ : TSideSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD 𝐙 (o + leafCount J) (vb + nVars J) l :=
    .tensor (.wireIds ht.compR.tens_l)
      (.tensor (.leaf ht.compR.tens_r.tens_l rfl (by simp [leavesFrom])) (.wireIds ht.compR.tens_r.tens_r))
  have hfZ : OccFree 𝐙 = true := Occless.occFree (occless_closeZ (Cat := Cat))
  have hW := hp.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram) (X := X) (ws := 𝐖)
    (passes := passes) (y := yD)
  have hJT : TSideSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD J o vb l := ⟨hJ.bands, hJ.leaves⟩
  refine NodeSimS.ofTSide (TSideSim.comp hJT hZ ?_) ?_ ?_ ?_
  · intro k a b ha hb hua hub
    rw [movesPerm_srcMoves_of_labelsOne hact l 𝐙 _ yT k (labelsOne_of_occless code 𝐙 _ occless_closeZ)]
    rw [List.getElem?_map] at ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨z, hz, hwz⟩ := hJ.tgt k x hx hua
    have hzb := hW.free hact hfZ' (by rwa [List.getElem?_map]) (hsrc k b hb hub)
    simpa using hwz.trans hzb
  · intro j x hx hu
    obtain ⟨z, h1, h2, h3⟩ := hJ.src j x hx hu
    exact ⟨z, h1, h2, h3⟩
  · intro k x hx hu
    exact ⟨lm x.1, by rw [← List.getElem?_map]; exact htgt k x hx hu, WireMove.refl _⟩
  · have hvZ : nVars 𝐙 = 0 := by simp [nVars, CExpr.varKinds]
    have hE : (CExpr.varKinds (CExpr.comp J 𝐙)).length = nVars J := by
      simp only [nVars, CExpr.varKinds, List.length_append] at hvZ ⊢; omega
    have hD : (CExpr.varKinds (CExpr.comp dJ Z')).length = nVars dJ := by
      simp only [nVars, CExpr.varKinds, List.length_append] at hvZ' ⊢; omega
    rw [topCL_comp_free_right code act inProgram outP hone hact J 𝐙 hfZ hoT,
      topCL_comp_free_right code act inProgram outP hone hact dJ Z' hfZ' hoD, hE, hD, List.take_take,
      List.take_take, min_self, min_self]
    exact hJ.top

end Sim

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

/-- **The step of a closing**: from the invariant of its node `a` at the disc of the node inside the pairing (after the
cups placed later), where the letters of the part below the node are read at the places of the part below the disc of
the node (`hdec`), the invariant of the closing. The expansion of the closing is `x_a ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`. -/
theorem Record.nodeInvDisc_close {i o a : ℕ} {ps₁ ps₂ : List (ℕ × Bool)} {pc : ℕ × Bool}
    (hxc : a < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a)
      (.tensor (Cat.idPorts r.program ps₁) (.tensor (.cap pc) (Cat.idPorts r.program ps₂))))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hoT : 𝐎 (Record.xAt Cat K r a) =
      𝐎 (.tensor (Cat.idPorts r.program ps₁) (.tensor (.cap pc) (Cat.idPorts r.program ps₂))))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G da : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG σa : ℕ → ℕ)
        (L Y R : List Letter) (pp : Section14Composite.Piece P) (Ea : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .pairing da L Y R pp ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a o (Pth ++ Wp ++ [Step.compL]) da σa Ea ∧
        𝐎 (Record.xAt Cat K r a) = 𝐎 (flatten Cat r.program
          (.tensor (.ident L) (.tensor (.atom pp) (.ident R)) : Term Letter (Section14Composite.Piece P))) ∧
        (∀ k (b : ℕ × ℕ), ((runSrc (𝐖) (.tensor (Cat.idPorts r.program ps₁) (.tensor (.cap pc)
            (Cat.idPorts r.program ps₂))) (o + leafCount (Record.xAt Cat K r a))).map Prod.fst)[k]? = some b → U b →
          ((runSrc (𝐖) (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R))))
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 da))).map Prod.fst)[σa k]? = some (𝐌 b)) ∧
        (∀ k (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) (.tensor (Cat.idPorts r.program ps₁) (.tensor (.cap pc)
            (Cat.idPorts r.program ps₂))) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x → U x.1 →
          ((runTgt (𝐖) (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R))))
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 da))).map Prod.fst)[σG k]? = some (𝐌 x.1)) ∧
        OccFree (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R)) :
          Term Letter (Section14Composite.Piece P))) = true ∧
        nVars (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R)) :
          Term Letter (Section14Composite.Piece P))) = 0)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hx⟩ := hxc
  obtain ⟨G, da, Wp, s, σG, σa, L, Y, R, pp, Ea, hwr, rfl, hag, hla, hoD, hsrc, htgt, hfZ', hvZ'⟩ :=
    hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbF : BendsListed Cat (F.term 𝐊) := FamDiscAt.bendsListed hfam hbr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.pairing da L Y R pp)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hwr hbF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.pairing da L Y R pp) = .comp (𝐅 da)
      (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  rw [hx] at hT
  have hA := hIa _ _ _ hT.compL _ _ _ _ hla _ _ _ (hbL ▸ hG.compL) hl
  rw [hbL] at hA
  have hsim := nodeSimS_close hT.posAt hG hact hone hA.1 hfZ' hvZ' hoT (hA.2.2 ▸ hoD) hsrc htgt
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hwr hbF (compressedBase (𝐜𝐃) Pth 0)
    (by
      have hGt' : flatten Cat r.program (Disc.term 𝐊 (.pairing da L Y R pp)) = .comp (𝐅 da)
          (flatten Cat r.program (.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) := hGt
      rw [← hbaseG]; beta_reduce; rw [hGt']; exact hsim)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_L hcupB he0 hwr hbF
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · rw [hlI, hGt]; exact hA.2.1
  · rw [hlO, hGt]
    show 𝐎 _ = 𝐎 _
    rw [outPC_comp, outPC_comp, ← hoT, hoD]

end SymPlGH.Paper.Section14Record
