module

public import SymPlGH.Paper.Section14PlusDiscRotateSimS
public import SymPlGH.Paper.Section14PlusDiscNodeStepApply

/-!
# The step of a rotation (Section 14.10, Lemma 14.47)

The disc of a rotation is the pairing of the wraps of the disc of its node; after cups placed later it is the pairing of
the wraps of the disc of the node with cups placed in it, the identities after the pairing widened, and around it cups
placed at the ends of its front (`EndWrap`). From the invariant of the node at its disc inside the wraps, the places of
the node and of the rotation agreeing and the letters of the rotation read in the pairing (`hdec`), the invariant of the
rotation follows (`Record.nodeInvDisc_rotate`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)} {c₁ c₂ : List Item}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐐" => Cat.idPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐥𝐬" => rotateLens Cat r.program c₁
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐱" => Record.xAt Cat K r

/-- **The step of a rotation** `.rotate a k` with the items `c₁` rotated and `c₂` the rest of the target: from the
invariant of the node `a` at its disc inside the wraps (after the cups placed later), where the written-out disc of the
rotation is the pairing of the wraps of that disc with the identities `rs` after it, the places `σa` of the node and `σG`
of the pairing agree as in `nodeSimS_rotate`, and the letters of the rotation are read in the pairing (`hdec`), the
invariant of the rotation. -/
theorem Record.nodeInvDisc_rotate {i o a : ℕ}
    (hxc : a < i ∧ 𝐱 i = .comp 𝐔 (.comp (.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) 𝐙))
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed r.program)
    (hcup : ∀ C, CupImg 𝐊 C → Blank T P.X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T P.X (𝐖) (flatten Cat r.program (.ident [])))
    (hJin : inLen 𝐖 (𝐱 a) = 0) (hj : 𝐎 (𝐱 a) = 𝐰 (Cat.pws r.program 𝐩𝐬 ++ Cat.pws r.program 𝐫𝐬))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G da : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG σa : ℕ → ℕ)
        (rs : List (ℕ × Bool)) (Ea : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧
        𝐅 G = .comp (𝐅 (wrapItems Cat r.program da c₁)) (.tensor (Cat.idPorts r.program [])
          (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program rs))) ∧
        (∀ k < (runTgt (𝐖) (𝐱 i) o).length, σ k = s (σG k)) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (o + leafCount 𝐔 + leafCount 𝐐)
          (Pth ++ Wp ++ [Step.compL] ++ p36WrapSteps c₁.length) da σa Ea ∧
        𝐎 (Cat.idPorts r.program rs) = 𝐰 (Cat.pws r.program 𝐫𝐬 ++ Cat.pws r.program 𝐩𝐬) ∧
        (∀ q ∈ rs, (portWordAt 𝐖 q).length = 1) ∧
        𝐧 ≤ (runTgt 𝐖 (𝐱 a) (o + leafCount 𝐔 + leafCount 𝐐)).length ∧
        (∀ j < 𝐧, σa j = j) ∧
        (∀ j, 𝐧 ≤ j → j < (runTgt 𝐖 (𝐱 a) (o + leafCount 𝐔 + leafCount 𝐐)).length → σa j = 𝐧 + σG (j - 𝐧)) ∧
        (∀ j < 𝐧, σG ((runTgt 𝐖 (𝐱 a) (o + leafCount 𝐔 + leafCount 𝐐)).length - 𝐧 + j) =
          (runTgt 𝐖 (𝐅 da) 0).length - 𝐧 + j) ∧
        𝐧 ≤ (runTgt 𝐖 (𝐅 da) 0).length ∧
        (∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, σG j < rs.length) ∧
        (∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) o x = some j → U x →
          𝐌 x = rotateKey (𝐅 (wrapItems Cat r.program da c₁)) 𝐥𝐬 (compressedBase 𝐜𝐃 (Pth ++ Wp) 0) j) ∧
        (∀ (x : ℕ × ℕ) (j : ℕ), o + leafCount 𝐔 ≤ x.1 →
          identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - (o + leafCount 𝐔)) x.2 = some j → U x →
          𝐌 x = rotateLeft (𝐅 (wrapItems Cat r.program da c₁)) 𝐥𝐬 (compressedBase 𝐜𝐃 (Pth ++ Wp) 0) j) ∧
        (∀ (x : ℕ × ℕ) (i' : ℕ), o + leafCount 𝐔 + leafCount 𝐐 + leafCount (𝐱 a) ≤ x.1 →
          identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (o + leafCount 𝐔 + leafCount 𝐐 + leafCount (𝐱 a))) x.2 = some i' →
          U x → 𝐌 x = rotateKey (𝐅 (wrapItems Cat r.program da c₁)) 𝐥𝐬 (compressedBase 𝐜𝐃 (Pth ++ Wp) 0)
            (𝐧 - 1 - i')) ∧
        (∀ x j, capGroupIndex (portLens 𝐖 𝐩𝐬)
            (o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏))) x = some j → U x →
          𝐌 x = (compressedBase 𝐜𝐃 (Pth ++ Wp) 0 + leafCount (𝐅 (wrapItems Cat r.program da c₁)) + 1 +
            capSlotBase Cat r.program 𝐪𝐬 j, 0)) ∧
        (∀ (x : ℕ × ℕ) j, o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) +
            leafCount (Cat.capPorts r.program 𝐩𝐬) ≤ x.1 →
          identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) +
            leafCount (Cat.capPorts r.program 𝐩𝐬))) x.2 = some j → U x →
          ((runTgt 𝐖 (.comp (𝐅 (wrapItems Cat r.program da c₁)) (.tensor (Cat.idPorts r.program [])
            (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program rs))))
            (compressedBase 𝐜𝐃 (Pth ++ Wp) 0))[σG j]?).map Prod.fst = some (𝐌 x)))
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a
      (o + leafCount 𝐔 + leafCount 𝐐)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  obtain ⟨ha, hx⟩ := hxc
  obtain ⟨G, da, Wp, s, σG, σa, rs, Ea, hwr, hGt, hag, hla, hoR, hr2, hnm, hσa₁, hσa₂, hσR, hnm', hσr,
    hcupR, hQ, hP, hc, hid⟩ := hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hcupB : ∀ C, CupImg 𝐊 C → Blank T P.X (𝐖) (𝐅 C) := fun C hC => (hcup C hC).1
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 G) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  obtain ⟨iG, hG⟩ := EndWrap.posAtL hcupB he0 hwr _ _ _ _ hD
  rw [← hbaseG] at hG
  change PosAtL 𝐎 1 𝐜𝐃 (𝐅 G) _ iG vbD lT at hG
  rw [hGt] at hG hsubG
  -- the disc of the node inside the wraps
  have hFc := hG.compL
  obtain ⟨ia, hpa⟩ := PosAtL.subAt _ hFc (wrapItems_sub_all Cat r.program da c₁)
  rw [wrapItems_base da c₁ _ le_rfl, wrapItems_lift hσ hW da c₁ _ le_rfl,
    List.take_of_length_le (by simp)] at hpa
  have hoP : (𝐰 (wrapWord Cat r.program c₁))⁻¹ = 𝐎 𝐏 := by
    rw [wrapWord_eq_dual, rotOut_dual T P.X hσ, inv_inv, outPC_idPorts]; rfl
  change PosAtL 𝐎 1 𝐜𝐃 (𝐅 da) _ ia vbD (permLift (𝐰 (wrapWord Cat r.program c₁))⁻¹ lT) at hpa
  rw [hoP] at hpa
  have hbA : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL] ++ p36WrapSteps c₁.length) 0 =
      compressedBase (𝐅 (wrapItems Cat r.program da c₁)) (p36WrapSteps c₁.length)
        (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) := by
    rw [List.append_assoc, compressedBase_append_of _ _ _ _ _ hsubG]
    simp [compressedBase]
  rw [hx] at hT
  have hTa := hT.compR.compL.tens_r.tens_l
  have hA := hIa _ _ _ hTa _ _ _ _ hla _ _ _ (hbA ▸ hpa) rfl
  rw [hbA] at hA
  have hda : inLen 𝐖 (𝐅 da) = 0 := by
    rw [← length_inLettersC P.X, ← hA.2.1, length_inLettersC, hJin]
  have hsim := nodeSimS_rotate (cD := 𝐜𝐃) (c₂ := c₂) (rs := rs) hσ hT.posAt hG hact hone hW hA.1 hJin hda
    hA.2.2.symm hj hoR hr2 hnm hσa₁ hσa₂ hσR hnm' hσr hcupR hQ hP hc hid
  have hwrap := EndWrap.nodeSimS hact hone hcup he0 hwr (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; beta_reduce; rw [hGt]; exact hsim)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters hcupB he0 hwr
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · change inLettersC P.X 𝐖 _ = inLettersC P.X 𝐖 (𝐅 F)
    rw [hlI]
    change _ = inLettersC P.X 𝐖 (𝐅 G)
    rw [hGt]
    have h1 : inLettersC P.X 𝐖 𝐔 = [] := by
      rw [← List.length_eq_zero_iff, length_inLettersC, ← length_runSrc 𝐖 _ 0, runSrc_cupPorts]; rfl
    have h2 : inLettersC P.X 𝐖 (𝐅 (wrapItems Cat r.program da c₁)) = [] := by
      rw [← List.length_eq_zero_iff, length_inLettersC, wrapItems_inLen Cat r.program da hda]
    simp only [inLettersC, h1, h2]
  · change 𝐎 _ = 𝐎 (𝐅 F)
    rw [hlO]
    change _ = 𝐎 (𝐅 G)
    have h0 : 𝐎 (Cat.idPorts r.program []) = 1 := rotOut_empty T P.X Cat r.program
    rw [hGt, outPC_comp, outPC_comp, outPC_comp, outPC_tensor, outPC_tensor, outPC_tensor, outPC_capPorts,
      outPC_capPorts, h0, hoR, outPC_idPorts]
    simp [PlusCatalogue.pws, List.flatMap_append]

end SymPlGH.Paper.Section14Record
