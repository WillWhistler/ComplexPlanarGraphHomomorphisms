module

public import SymPlGH.Paper.Section14PlusDiscNodeStepKinds
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14PlusDiscNodeStepPlacePort

/-!
# The steps at the actual disc of the root (Section 14.10, Lemma 14.47)

In a disc whose pieces denote their values (`PartsDen`), every cup placed at an end of the front is blank. So the
inner disc of a node after the cups sits at the leaf of its path with the same first variable and right lift
(`EndWrap.posAtL_at`), with the same input letters and output permutation (`EndWrap.letters_at`), and the simulation
carries over (`EndWrap.nodeSimS_at`). The steps of an application, a composite of maps and a bend then need only the
validity and the values of the disc of the root (`Record.nodeInvDisc_comp_at`, `Record.nodeInvDisc_lam_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Wrap

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐊" => plusKinds Cat ws₀
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat ws₀ (t.term 𝐊)

variable (code) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
include code hact hone hσ

theorem EndWrap.posAtL_at {ρ : H} {c : CExpr P.R.signature}
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    PartsDen Cat ws₀ (F.term 𝐊) → ∀ oF iF vbF lF, PosAtL (outPC T P.X 𝐖) ρ c (𝐅 F) oF iF vbF lF →
      ∃ iG, PosAtL (outPC T P.X 𝐖) ρ c (𝐅 G) (compressedBase (𝐅 F) Wp oF) iG vbF lF := by
  have he := blank_emptyId Cat ws₀ T
  induction hw with
  | refl => intro _ oF iF vbF lF h; exact ⟨iF, by simpa [compressedBase] using h⟩
  | @left F Wp s p C _ hC ih =>
      intro hd oF iF vbF lF h
      have hdC : PartsDen Cat ws₀ (C.term 𝐊) := partsDen_at_sub (path := [Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hdF : PartsDen Cat ws₀ (F.term 𝐊) :=
        partsDen_at_sub (path := [Step.tens_r, Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hb := cupImg_blank code hact hone hσ hC hdC
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_r.tens_l
      have hv : nVars (𝐅 C) = 0 := by simp [nVars, hb.2.2.1]
      have he1 : outPC T P.X 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      rw [he1, hv, Nat.add_zero] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih hdF _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩
  | @right F Wp s p C _ hC ih =>
      intro hd oF iF vbF lF h
      have hdC : PartsDen Cat ws₀ (C.term 𝐊) :=
        partsDen_at_sub (path := [Step.tens_r, Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hdF : PartsDen Cat ws₀ (F.term 𝐊) := partsDen_at_sub (path := [Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hb := cupImg_blank code hact hone hσ hC hdC
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_l
      have he1 : outPC T P.X 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
      have hc1 : outPC T P.X 𝐖 (𝐅 C) = 1 := hb.2.1
      rw [outPC_tensor, he1, hc1, one_mul] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih hdF _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩

theorem EndWrap.letters_at
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s) :
    PartsDen Cat ws₀ (F.term 𝐊) →
      inLettersC P.X 𝐖 (𝐅 F) = inLettersC P.X 𝐖 (𝐅 G) ∧ outPC T P.X 𝐖 (𝐅 F) = outPC T P.X 𝐖 (𝐅 G) := by
  have he := blank_emptyId Cat ws₀ T
  have hi1 : inLettersC P.X 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = [] := he.1
  have he1 : outPC T P.X 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 := he.2.1
  induction hw with
  | refl => intro _; exact ⟨rfl, rfl⟩
  | @left F Wp s p C _ hC ih =>
      intro hd
      have hdC : PartsDen Cat ws₀ (C.term 𝐊) := partsDen_at_sub (path := [Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hdF : PartsDen Cat ws₀ (F.term 𝐊) :=
        partsDen_at_sub (path := [Step.tens_r, Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hb := cupImg_blank code hact hone hσ hC hdC
      have hc1 : outPC T P.X 𝐖 (𝐅 C) = 1 := hb.2.1
      have hci : inLettersC P.X 𝐖 (𝐅 C) = [] := hb.1
      obtain ⟨ihI, ihO⟩ := ih hdF
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ihI]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ihO]; simp
  | @right F Wp s p C _ hC ih =>
      intro hd
      have hdC : PartsDen Cat ws₀ (C.term 𝐊) :=
        partsDen_at_sub (path := [Step.tens_r, Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hdF : PartsDen Cat ws₀ (F.term 𝐊) := partsDen_at_sub (path := [Step.tens_l]) hd (by simp [Disc.term, Body.term, Term.sub])
      have hb := cupImg_blank code hact hone hσ hC hdC
      have hc1 : outPC T P.X 𝐖 (𝐅 C) = 1 := hb.2.1
      have hci : inLettersC P.X 𝐖 (𝐅 C) = [] := hb.1
      obtain ⟨ihI, ihO⟩ := ih hdF
      simp only [Disc.term, Body.term, flatten]
      refine ⟨?_, ?_⟩
      · simp only [inLettersC] at hci ⊢; rw [hci, hi1, ihI]; simp
      · simp only [] at hc1; rw [outPC_tensor, outPC_tensor, hc1, he1, ihO]; simp

end Wrap


section Steps

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "X" => P.X
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐍" => NodeSim T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD

/-- **The step of a composite construction (C1) at the disc of the root**: `Record.nodeInvDisc_comp` with the cups
around given by the validity and the values of the disc of the root. -/
theorem Record.nodeInvDisc_comp_at {i o m a : ℕ}
    (hxc : a < i ∧ m < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hIa : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.compL] o))
    (hIm : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr m
      (Record.childOff Cat K r i [Step.compR] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hm, hx⟩ := hxc
  obtain ⟨G, Wp, s, σG, l, B, Eb, hwr, rfl, hag, hpa, hbm⟩ := hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.local (l.src 𝐊) (some l) B)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (l.src 𝐊) (some l) B) = .comp (flatten Cat r.program l) (flatten Cat r.program (B.term 𝐊)) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program l) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  rw [hx] at hT
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  -- the argument at its local tensor
  have hA := hIa _ _ _ (hoL ▸ hT.compL) _ _ hpa _ _ _ (hbL ▸ hG.compL) hl
  -- the map at its construction
  have hnil : B.append .nil = B := Body.append_nil' B
  have hpost : 𝐎 (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P)))) = 1 :=
    he0.2.1
  have hM := hIm _ _ _ (hoR ▸ hT.compR) _ _ _ _ _ hbm _ _ _ (by rw [hnil, hbR]; exact hG.compR)
    (by rw [hpost]; simp [permLift, hl])
  rw [hpost] at hM
  simp only [permLift, inv_one, one_mul] at hM
  rw [hoR, hbR] at hM
  rw [hoL, hbL] at hA
  have hcomp := NodeSimS.wireComp hA.1 hM.1 hG.wireBands (by rw [hA.2.2, hM.2.2, hl])
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_at code hact hone hσ hwr hdF
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · rw [hlI]; exact hA.2.1
  · rw [hlO]; exact hM.2.2

/-- **The step of a construction (C1) with a local tensor in its port at the disc of the root**: `Record.nodeInvDisc_lam`
with the cups around given by the validity and the values of the disc of the root. -/
theorem Record.nodeInvDisc_lam_at {i o : ℕ} {f g : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = .comp f g)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ) (q : Word)
        (lam : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P)),
        EndWrap 𝐊 G F Wp s ∧ G = .local q (some lam) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) f o iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program lam) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) iD vbD lD →
          lT = lD → 𝐍 f (flatten Cat r.program lam) o (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbT vbD lT lD ∧
            inLettersC X (𝐖) f = inLettersC X (𝐖) (flatten Cat r.program lam) ∧
            𝐎 f = 𝐎 (flatten Cat r.program lam)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) g (o + leafCount f) iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program (B.term 𝐊))
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) iD vbD lD →
          lT = lD → 𝐒 σG g (flatten Cat r.program (B.term 𝐊)) (o + leafCount f)
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) vbT vbD lT lD ∧
            𝐎 g = 𝐎 (flatten Cat r.program (B.term 𝐊)))) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨G, Wp, s, σG, q, lam, B, hwr, rfl, hag, hf, hg⟩ := hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hfam hvR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local q (some lam) B) = .comp (flatten Cat r.program lam) (flatten Cat r.program (B.term 𝐊)) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG
  rw [hx] at hT
  have hA := hf _ _ _ hT.compL _ _ _ hG.compL hl
  have hM := hg _ _ _ hT.compR _ _ _ hG.compR hl
  have hcomp := NodeSimS.wireComp hA.1 hM.1 hG.wireBands (by rw [hA.2.2, hM.2, hl])
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_at code hact hone hσ hwr hdF
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · rw [hlI]; exact hA.2.1
  · rw [hlO]; exact hM.2

local notation "𝐰" => WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr

/-- **At the disc of the root, the step of an application**: from the invariants of the earlier nodes standing in `D⁺`, the places of the parts
in the disc of the application (`hdec`, `hconv`). -/
theorem Record.nodeInv_apply_at {i o m a : ℕ} (he : r.exprs[i]? = some (.apply m a)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.applyL
  obtain ⟨hm, hwm⟩ := Record.childAt Cat K r hw he WrapChild.applyR
  have hP := Record.partsAt'_apply (Cat := Cat) (leg := leg) (cands := cands) (K := K) he
  rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
    (Record.envParts' Cat leg cands K r i m) with h0 | ⟨l, b, -, -, hd⟩
  · exact Record.nodeInv_of_none (hP.trans h0)
  · refine Record.nodeInv_of_discParts (hP.trans hd) hact (blank_emptyId Cat r.program T) hconv ?_
    exact Record.nodeInvDisc_comp_at (code := code) (Record.xAt_apply hw he) hact hone hσ hvR hdR hdec
      (ih a ha _ hwa).2.2 (ih m hm _ hwm).2.1


/-- **At the disc of the root, the step of a composite of maps**: kept as the disc of its first node (`hkeep`, the letters of the identities of
the second read at the target of the disc) or as a composite (`hdec`, as for an application). -/
theorem Record.nodeInv_mcomp_at {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hout : 𝐎 (Record.xAt Cat K r a) = 𝐎 (Record.xAt Cat K r b))
    (hkeep : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
          (runSrc (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
          (runTgt (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he WrapChild.mcompL
  obtain ⟨hb, hwb⟩ := Record.childAt Cat K r hw he WrapChild.mcompR
  have hxc := Record.xAt_mcomp hw he
  rcases Record.partsAt'_mcomp (Cat := Cat) (leg := leg) (cands := cands) (K := K) he with
    ⟨Δ, t, -, hB, hz, hP⟩ | hP
  · have hg : IsIdTree (Record.xAt Cat K r b) := envParts'_port_isIdTree Cat leg cands K r hB hz
    have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
      simp [Record.childOff, hxc.2.2, compressedBase]
    refine Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T) hconv ?_
    exact Record.nodeInvDisc_absorb ⟨hxc.1, hxc.2.2⟩ hact hone hout hg.occFree (hg.compPairs_nil _ _)
      (hg.leaves _) hkeep (hoL ▸ (ih a ha _ hwa).1)
  · rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b) with h0 | ⟨l, bb, -, -, hd⟩
    · exact Record.nodeInv_of_none (hP.trans h0)
    · refine Record.nodeInv_of_discParts (hP.trans hd) hact (blank_emptyId Cat r.program T) hconv ?_
      exact Record.nodeInvDisc_comp_at (code := code) hxc hact hone hσ hvR hdR hdec (ih a ha _ hwa).2.2 (ih b hb _ hwb).2.1


/-- **At the disc of the root, the step of a cup placed in a front, at its disc and its construction (C1)**: from the invariant of its node at
the same disc, the letters of the identities beside the cup and of the cup read at the target of the disc (`hchild`),
and the invariant at its local tensor in its port (`hport`). -/
theorem Record.nodeInv_placeCup_at {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' → 𝐈𝐧𝐯 a' o')
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hchild : ∀ (g : CExpr P.R.signature), Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) g →
      𝐎 (Record.xAt Cat K r a) = 𝐎 g ∧
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hport : Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o) :
    𝐈𝐧𝐯 i o := by
  obtain ⟨ha, c, -, hx⟩ := Record.xAt_placeCup hw he
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  obtain ⟨-, hwa⟩ := Record.childAt Cat K r hw he WrapChild.placeCup
  obtain ⟨hout, hch⟩ := hchild _ hx
  have hi₁ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.1)
  have hi₂ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.2)
  have hdisc := Record.nodeInvDisc_absorb ⟨ha, hx⟩ hact hone hout
    (by simp [OccFree, occFree_idPorts]) (by simp [compPairs, hi₁.compPairs_nil, hi₂.compPairs_nil])
    (fun e he => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he | he
      · exact hi₁.leaves _ e he
      · subst he; simp
      · exact hi₂.leaves _ e he) hch (hoL ▸ (ih a ha _ hwa).1)
  exact ⟨hdisc, Record.nodeInvBody_of_disc hact (blank_emptyId Cat r.program T) hconv hdisc, hport⟩


/-- **At the disc of the root, the step of a bend**: its parts are a disc alone (a construction (C1) with the cups of the dual ports beside the
identities of the rest in its port, and the legs of the dual ports beside the disc of its node); from the simulations
of the two arms of its expansion at the two parts of that construction after the cups placed later (`hdec`). -/
theorem Record.nodeInv_bend_at {i o a n : ℕ} (he : r.exprs[i]? = some (.bend a n)) (hw : WrapNodeAt Cat K r i o)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ (f g : CExpr P.R.signature), Record.xAt Cat K r i = .comp f g →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ) (q : Word)
        (lam : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P)),
        EndWrap 𝐊 G F Wp s ∧ G = .local q (some lam) B ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length, σ k = s (σG k)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) f o iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program lam) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) iD vbD lD →
          lT = lD → 𝐍 f (flatten Cat r.program lam) o (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbT vbD lT lD ∧
            inLettersC X (𝐖) f = inLettersC X (𝐖) (flatten Cat r.program lam) ∧
            𝐎 f = 𝐎 (flatten Cat r.program lam)) ∧
        (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) g (o + leafCount f) iT vbT lT →
          ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (flatten Cat r.program (B.term 𝐊))
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) iD vbD lD →
          lT = lD → 𝐒 σG g (flatten Cat r.program (B.term 𝐊)) (o + leafCount f)
            (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program lam)) vbT vbD lT lD ∧
            𝐎 g = 𝐎 (flatten Cat r.program (B.term 𝐊))))
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'') :
    𝐈𝐧𝐯 i o := by
  obtain ⟨-, c, -, hx⟩ := Record.xAt_bend hw he
  have hinv := Record.nodeInvDisc_lam_at (code := code) hx hact hone hσ hvR hdR (hdec _ _ hx)
  rcases hd : (Record.partsAt' Cat leg cands K r i).disc with _ | Δ
  · refine ⟨hinv, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ hl
      obtain ⟨F, E'', -, Δ', hΔ', -⟩ := hconv _ _ _ _ _ hl
      rw [hd] at hΔ'; cases hΔ'
    · intro _ _ _ _ _ _ hl
      obtain ⟨ht, -⟩ := hl
      have : (Record.partsAt' Cat leg cands K r i).port = none := by
        obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
        rw [partsAt'_eq_env Cat leg cands K r i hi, he',
          nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
        simp only [nodeParts]
        split <;> rfl
      rw [this] at ht; cases ht
  · exact Record.nodeInv_of_discParts (Record.partsAt'_bend he hd) hact (blank_emptyId Cat r.program T) hconv hinv


end Steps

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Port

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋𝐩" => fun (w : Word) => Section14Composite.leafPorts Cat r.program w

/-- **The parts of a cup placed in a front**: where its node has items to place the cup, the local tensor in its port
is that of its node with the cup placed. -/
theorem Record.partsAt'_placeCup_port {i p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    {t : Term Letter (Section14Composite.Piece P)} (ht : (Record.partsAt' Cat leg cands K r i).port = some t) :
    ∃ c w, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c ∧
      (Record.envParts' Cat leg cands K r i a).port = some (.ident w) ∧
      t = .tensor (.ident (w.take (discLetters Cat r.program c.1).length))
        (.tensor (.atom ((𝐊).cup (Cat.flatW (r.program.word p))))
          (.ident (w.drop (discLetters Cat r.program c.1).length))) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at ht
  simp only [nodeParts] at ht
  rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
    simp only [hC, reduceCtorEq] at ht
  rcases hA : (Record.envParts' Cat leg cands K r i a).port with _ | ta <;>
    simp only [hA, Option.bind_none, Option.bind_some, reduceCtorEq] at ht
  cases ta with
  | ident w =>
      simp only [portCup, Option.some.injEq] at ht
      exact ⟨c, w, rfl, rfl, ht.symm⟩
  | _ => simp [portCup] at ht

end Port

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Port2

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs}

/-- **The letter entries of the local tensor in the port of a cup placed in an identity**: the two windows of the first
identity, the identities beside the cup and the cup. -/
theorem Record.letterEs'_placeCup_port {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    {c : List Item × List Item} {w : Word}
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    (hw' : (Record.envParts' Cat leg cands K r i a).port = some (.ident w)) :
    (Record.letterEs' Cat K r leg cands ext i o).2.2 =
      [partL [Step.tens_l] (Record.childOff Cat K r i [Step.compL] o)
          (.idents [w.length] 0 (some (discLetters Cat r.program c.1).length)),
        partL [Step.tens_r, Step.tens_r] (Record.childOff Cat K r i [Step.compL] o)
          (.idents [w.length] (discLetters Cat r.program c.1).length none),
        partL [Step.tens_l] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
          (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 none),
        partL [Step.tens_r, Step.tens_l] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
          (.cup (Cat.flatW (r.program.word p)).length 0),
        partL [Step.tens_r, Step.tens_r] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
          (.idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2)) 0 none)] := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']
  rw [hc, hw']

end Port2

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Port3

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋𝐩" => Section14Composite.leafPorts Cat r.program
local notation "𝐭𝐏" => fun (c : List Item × List Item) (w : Word) => (Term.tensor (.ident (w.take (discLetters Cat r.program c.1).length))
  (.tensor (.atom ((𝐊).cup (Cat.flatW (r.program.word p)))) (.ident (w.drop (discLetters Cat r.program c.1).length))) :
    Term Letter (Section14Composite.Piece P))

/-- A root entry with the normalized path of an entry of a part at the path `Pth`. -/
private theorem port_entry {Pth q : List Step} {oT : ℕ} {k : LetterPart} {E : List LetterEntry}
    (hent : ∀ e ∈ E, ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2)
    (he : partL q oT k ∈ E) :
    ∃ pos w q', (pos, w, (q', oT, k)) ∈ 𝐄 ∧ pos ++ q' = Pth ++ q := by
  obtain ⟨⟨pos, w, q', lk⟩, he0, hp, -, hk⟩ := hent _ he
  simp only [partL] at hp hk
  subst hk
  exact ⟨pos, w, q', he0, by simpa using hp⟩

/-- **The step of a cup placed in an identity, at its local tensor in its port**: from the five root entries of the
port (through the place of the port), the expansion `1_pA ; (1 ⊗ (cup ⊗ 1))` is simulated by the identities of the
single letters beside the cups of the letters of the string of the cup. The counting facts of the words and the
expansion of the node as an identity (`htyp`) are taken as given. -/
theorem Record.nodeInvPort_placeCup {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    (hw : WrapNodeAt Cat K r i o)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (h0 : (portWordAt (𝐖) (Cat.emptyAddr r.program, false)).length = 0)
    (htyp : ∀ c w, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.envParts' Cat leg cands K r i a).port = some (.ident w) →
      ∃ pA, Record.xAt Cat K r a = .identity pA ∧
        (∀ q ∈ 𝐋𝐩 (w.take (discLetters Cat r.program c.1).length), (portWordAt (𝐖) q).length = 1) ∧
        (∀ q ∈ 𝐋𝐩 (Cat.flatW (r.program.word p)), (portWordAt (𝐖) q).length = 1) ∧
        (∀ q ∈ 𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length), (portWordAt (𝐖) q).length = 1) ∧
        (portLens (𝐖) (Cat.ports r.program c.1)).sum = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length ∧
        (portLens (𝐖) (Cat.ports r.program c.2)).sum = (𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length)).length ∧
        (𝐋𝐩 (Cat.flatW (r.program.word p))).length ≤ (Cat.flatW (r.program.word p)).length ∧
        (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length = (𝐋𝐩 (Cat.flatW (r.program.word p))).length ∧
        (discLetters Cat r.program c.1).length = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length ∧
        w.length = (𝐋𝐩 (w.take (discLetters Cat r.program c.1).length)).length +
          (𝐋𝐩 (w.drop (discLetters Cat r.program c.1).length)).length ∧
        (portWordAt (𝐖) pA).length = w.length ∧
        inLettersC P.X (𝐖) (Record.xAt Cat K r i) = inLettersC P.X (𝐖) (flatten Cat r.program (𝐭𝐏 c w)) ∧
        𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (𝐭𝐏 c w))) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth t hlink iD vbD lD hD hl
  obtain ⟨hport, hkept, hent⟩ := hlink
  obtain ⟨c, w, hc, hw', rfl⟩ := Record.partsAt'_placeCup_port he hport
  obtain ⟨-, c', hc', hx⟩ := Record.xAt_placeCup hw he
  rw [hc] at hc'; cases hc'
  obtain ⟨pA, hxa, hone₁, hone, hone₂, hl₁, hl₂, hlen, hC, hk, hn, hpA, hin, hout⟩ := htyp c w hc hw'
  have hL := Record.letterEs'_placeCup_port (o := o) (ext := ext) he hc hw'
  have hsub : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (𝐭𝐏 c w)) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (Section14Composite.KeptAt.sub hkept)
  have hbase : ∀ q, compressedBase (𝐜𝐃) (Pth ++ q) 0 =
      compressedBase (flatten Cat r.program (𝐭𝐏 c w)) q (compressedBase (𝐜𝐃) Pth 0) :=
    fun q => compressedBase_append_of _ _ _ _ _ hsub
  have hx' : Record.xAt Cat K r i = .comp (.identity pA) (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
      (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))) := by
    rw [hx, hxa]
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx', compressedBase]
  have hoR1 : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + 1 := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  have hoR2 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
      o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  have hoR3 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o =
      o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) + 1 := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  rw [hL] at hent
  obtain ⟨pos₁, w₁, q₁, he₁, hp₁⟩ := port_entry (q := [Step.tens_l]) (oT := Record.childOff Cat K r i [Step.compL] o)
    (k := .idents [w.length] 0 (some (discLetters Cat r.program c.1).length)) hent (by simp)
  obtain ⟨pos₂, w₂, q₂, he₂, hp₂⟩ := port_entry (q := [Step.tens_r, Step.tens_r])
    (oT := Record.childOff Cat K r i [Step.compL] o)
    (k := .idents [w.length] (discLetters Cat r.program c.1).length none) hent (by simp)
  obtain ⟨pos₃, w₃, q₃, he₃, hp₃⟩ := port_entry (q := [Step.tens_l])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
    (k := .idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 none) hent (by simp)
  obtain ⟨pos₄, w₄, q₄, he₄, hp₄⟩ := port_entry (q := [Step.tens_r, Step.tens_l])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
    (k := .cup (Cat.flatW (r.program.word p)).length 0) hent (by simp)
  obtain ⟨pos₅, w₅, q₅, he₅, hp₅⟩ := port_entry (q := [Step.tens_r, Step.tens_r])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
    (k := .idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2)) 0 none) hent (by simp)
  rw [hoL] at he₁ he₂
  rw [hoR1] at he₃
  rw [hoR2] at he₄
  rw [hoR3] at he₅
  rw [hx'] at hT
  refine ⟨?_, hin, hout⟩
  rw [hx']
  exact NodeSim.placeCupPort hext hap hact hT.posAt hD he₁ he₂ he₃ he₄ he₅
    (by rw [hp₁, hbase]; simp [compressedBase, flatten])
    (by rw [hp₂, hbase]; simp [compressedBase, flatten, Nat.add_assoc]; rfl)
    (by rw [hp₃, hbase]; simp [compressedBase, flatten])
    (by rw [hp₄, hbase]; simp [compressedBase, flatten])
    (by rw [hp₅, hbase]; simp [compressedBase, flatten, Nat.add_assoc]; rfl)
    hone₁ hone hone₂ hl₁ hl₂ hlen hC hk hn hpA h0

end Port3

end SymPlGH.Paper.Section14Record
