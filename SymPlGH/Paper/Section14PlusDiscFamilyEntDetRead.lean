module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDet
public import SymPlGH.Paper.Section14PlusDetachedReadoutBase
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt

/-! At a detached readout, every typed letter, including each output letter,
stands in the copied readout at offset one and at the same right lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Readout0

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)

/-- A typed leaf occurrence is in the range enumerated by the letter program. -/
theorem LeafEntry.toLeafLet {W : WordProgram} {ρ : H} {c : CExpr P.R.signature}
    {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters} (h : LeafEntry T inProgram outP X W ρ c o x a) :
    LeafLet W c o x := by
  obtain ⟨e, he, k, hk⟩ := h
  refine ⟨(e.1, e.2.1), ?_, ?_, ?_⟩
  · rw [leavesFrom_eq_leafInfo (outP := outP) ρ]
    exact List.mem_map_of_mem he
  · exact (leafEntry_offset (RT := RT) (a := a) (outP := outP) (ws := W) (k := k) he
      (hk.imp And.left And.left)).symm
  · rcases hk with ⟨hx, -⟩ | ⟨hx, -⟩
    · left; rw [← List.getElem?_map] at hx; exact List.mem_of_getElem? hx
    · right; rw [← List.getElem?_map] at hx; exact List.mem_of_getElem? hx

/-- Copying a part needs the letter map only below the bound used in the entries. -/
theorem Record.entSim_loc_bound {t : CExpr P.R.signature} {o oD iD vbD : ℕ} {l : H}
    (hD : PosAtL outP 1 𝐜𝐃 t oD iD vbD l)
    (hmap : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount t → x.2 < letterBound 𝐖 t →
      𝐌 x = (oD + (x.1 - o), x.2)) :
    Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr t o l := by
  intro x a _ ha
  have hb := LeafEntry.toLeafLet ha
  refine ⟨a, ?_, rfl⟩
  rw [hmap x hb.range.1 hb.range.2 hb.bound]
  exact LeafEntry.mono (leafInfo_sub_of_posAtL hD) (leafEntry_move ha)

/-- This case reads a copy of the expression, so the argument works for every address. -/
theorem Record.detSubEnt_readout0_all (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) (hX : X = P.X)
    (hinP : inProgram = inPC T X 𝐖) (houtP : outP = outPC T X 𝐖)
    {i : ℕ} (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    {s : Bool} {a k p j oT : ℕ} {G : List ℕ} :
    Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.readout a k p 0) j oT G := by
  subst hX hinP houtP
  intro tm jt D jd htm hD
  obtain ⟨-, -, -, rfl, hRM⟩ := readout0_parts hleg htm hD
  have hWl : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := fun a ha => Cat.wl_listed _ a ha
  have hocc : Cat.occAt r.program (rleg) i j (Cat.readout s k) [Cat.colourLetter s false]
      (Cat.wl (Cat.readoutWire s k)) = some tm := by
    simpa [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] using hRM
  have hout : outLettersC P.X 𝐖 tm = (Cat.wl (Cat.readoutWire s k)).map P.X.letterOf :=
    occAt_out (legLetters_stdLegS _ _ i) hWl hocc
  intro iT vbT lT _ Pth F σ E' hlink iD vbD lD hF hl
  obtain ⟨hfam, hins, hroot⟩ := hlink
  obtain ⟨G', EG, Wp, sW, τ, hw, hin, -, hund⟩ := DiscInsE.inner hins
  obtain ⟨B, rfl, hB, hent⟩ := DiscInnerE.local_atom (by exact hin)
  set rc := readCapPiece Cat r.program s k p tm
  set Wr := Cat.wl (Cat.readoutWire s k)
  -- the parts of the disc denote
  have hdF := hfam.partsDen hd
  have hdG : PartsDen Cat r.program ((Disc.local (detPort Cat s) (some (.atom rc)) B).term 𝐊) :=
    (EndWrap.famAt hw).partsDen hdF
  obtain ⟨-, hdB⟩ := partsDen_comp_iff.mp hdG
  have hBL : BendsListed Cat (B.term 𝐊) := BendsListed.of_targets Cat (fun a ha => (hdB.1 a ha).2.2)
  have hag := BodyIns.agree (code := code) hact hone hσ hB.forget hBL
  -- positions
  set oF := compressedBase 𝐜𝐃 Pth 0 with hoF
  set oG := compressedBase (𝐅 F) Wp oF with hoG
  obtain ⟨iG, hGpos⟩ := EndWrap.posAtL_at code hact hone hσ hw hdF oF iD vbD lD hF
  have hG' : PosAtL (outPC T P.X 𝐖) 1 𝐜𝐃 (.comp rc.expr (flatten Cat r.program (B.term 𝐊))) oG iG vbD lD :=
    hGpos
  have hEpos : PosAtL (outPC T P.X 𝐖) 1 𝐜𝐃 tm (oG + 1) _ vbD _ := hG'.compL.compL.tens_r.compL.tens_l
  -- the letter map at the letters of the readout
  have hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount tm → x.2 < letterBound 𝐖 tm →
      𝐌 x = (oG + 1 + (x.1 - oT), x.2) := by
    intro x hlo hhi hb
    have hsubD : ((readDisc0 Cat r.program s k p tm).term 𝐊).sub [Step.compL] = some (.atom rc) := rfl
    have him : detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] x =
        some ([Step.compL], 1 + (x.1 - oT), x.2) := by
      simp [detTreeImg, detReadImg, hRM, hlo, hhi]
    have hmem : partL [Step.compL] x.1 (.ext rotOneTag [x.2, 1 + (x.1 - oT), x.2]) ∈
        detSubEntries Cat r tm (readDisc0 Cat r.program s k p tm) oT
          (detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G []) := by
      have h := idxEntries_mem (o := oT) (nLeaves := leafCount tm) (bound := letterBound 𝐖 tm)
        (idx := fun x => ((detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] x).filter
          fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)).map fun _ => Nat.pair x.1 x.2)
        (tgt := fun j' => ((detTreeImg Cat r.program (rleg) i s (.readout a k p 0) j oT G [] (Nat.unpair j')).filter
          fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)).getD ([], 0, 0))
        (x := x) (j := Nat.pair x.1 x.2) (by simp [him, hsubD, isAtomB]) hlo hhi hb
      have hf : (some ([Step.compL], 1 + (x.1 - oT), x.2) : Option DImg).filter
          (fun dI => isAtomB (((readDisc0 Cat r.program s k p tm).term 𝐊).sub dI.1)) =
          some ([Step.compL], 1 + (x.1 - oT), x.2) := by
        simp [Option.filter, hsubD, isAtomB]
      simp only [Nat.unpair_pair, him, hf, Option.getD_some] at h
      exact h
    obtain ⟨e', he', hP', hk'⟩ := hent _ hmem rfl rfl
    obtain ⟨e0, he0', hP0, -, hk0⟩ := hund e' he'
    obtain ⟨er, her, hPr, -, hkr⟩ := hroot e0 he0'
    have hkind : er.2.2.2 = (x.1, LetterPart.ext rotOneTag [x.2, 1 + (x.1 - oT), x.2]) := by
      rw [hkr, hk0, hk']; rfl
    have hpath : er.1 ++ er.2.2.1 = Pth ++ (Wp ++ [Step.compL]) := by rw [hPr, hP0, hP']
    have hsubF : compressedSub 𝐜𝐃 Pth = some (𝐅 F) := compressedSub_flatten (FamDiscAt.sub hfam)
    have hbase : compressedBase 𝐜𝐃 (Pth ++ (Wp ++ [Step.compL])) 0 = oG := by
      rw [compressedBase_append_at _ hsubF, compressedBase_append_at _ (EndWrap.sub hw)]
      rfl
    have hval : letterAtEntry 𝐖 𝐜𝐃 extMap er x = some (oG + (1 + (x.1 - oT)), x.2) := by
      unfold letterAtEntry
      rw [hkind]
      simp only
      rw [hpath, hbase, hmap1]
      exact extMapOne_eq
    rw [letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext 𝐜𝐃 hap her hval, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [(readCap_colour_io (T := T) (ws := r.program) hσc s false).1, permLift, inv_one, one_mul] at hEpos
    rw [hl]
    exact Record.entSim_loc_bound hEpos hlm
  · rw [(EndWrap.letters_at code hact hone hσ hw hdF).2]
    show outPC T P.X 𝐖 tm = outPC T P.X 𝐖 (flatten Cat r.program (B.term 𝐊))
    rw [← hag.output]
    show outPC T P.X 𝐖 tm = outPC T P.X 𝐖 (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program Wr))
      (flatten Cat r.program (.ident [])))
    rw [outPC_tensor, (blank_emptyId Cat r.program T).2.1, one_mul, outPC, outPC, hout, (rot_idPorts_letters (Cat := Cat) (ws := r.program) _).2,
      pws_leafPorts Wr hWl]

/-- Signature parallel to the wire simulation of a readout. -/
theorem Record.detSubEnt_readout0 (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) (hX : X = P.X)
    (hinP : inProgram = inPC T X 𝐖) (houtP : outP = outPC T X 𝐖) (_hpass : passes = plusPasses 𝐖)
    (_hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    {i : ℕ} (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hd : PartsDen Cat r.program (Δr.term 𝐊))
    {s : Bool} {a k p j oT : ℕ} {G : List ℕ} (_hp : p < r.program.length) :
    Record.DetSubEnt Cat K r leg cands ext extMap T inProgram outP X U Δr i s
      (.readout a k p 0) j oT G := by
  exact Record.detSubEnt_readout0_all code hact hone hσ hσc hX hinP houtP hleg hext hap hmap1 hd


end Readout0
end SymPlGH.Paper.Section14Record
