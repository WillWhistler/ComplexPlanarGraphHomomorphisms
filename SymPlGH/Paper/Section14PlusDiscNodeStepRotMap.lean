module

public import SymPlGH.Paper.Section14PlusDiscNodeStepApply
public import SymPlGH.Paper.Section14PlusDiscFamilyRotHalvesS
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapAt
public import SymPlGH.Paper.Section14PlusDiscFamilyInnerE

/-!
# The step of a map of a rotated form (Section 14.10, Lemma 14.47)

The disc of a map of a rotated form `.rotMap tR tL j k` is the pairing of the wraps around the disc of the map of the
form. After the cups placed later it is a disc `G` with cups placed strictly inside its front (`DiscInnerE`), inside
cups placed at the ends (`EndWrap`, `DiscInsE.inner`). The expansion of the node is
`(1_L ⊗ ∪_Q) ; (G_s ⊗ 1_P) ; (1_Q ⊗ (x_J ⊗ 1_P)) ; (∩_P ⊗ 1_{R P})`; the invariant of the node `j` of the map of the
form at its place gives the simulation of `x_J` by its disc, and the half of the sides and the seams and the half of
the ports at `G` give the simulation of the expansion by `G` (`NodeSimS.rotHalves`), which carries over to the disc
with the cups at the ends (`EndWrap.nodeSimS_at`): `Record.nodeInvDisc_rotMap`.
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
  {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws₀
local notation "𝐅" δ:arg => flatten Cat ws₀ (Disc.term 𝐊 δ)
local notation "𝐎" => outPC T P.X (Cat.plusProgram ws₀)

/-- **The place of the disc inside the cups placed at the ends of its front**, in a valid disc whose pieces denote
their values: the leaf at the path, the same first variable and right lift. -/
theorem EndWrap.posAtL_atV (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {ρ : H} {c : CExpr P.R.signature}
    {G F : Disc Letter (Section14Composite.Piece P)} {Wp : List Step} {s : ℕ → ℕ} (hw : EndWrap 𝐊 G F Wp s)
    (hv : F.Valid 𝐊) (hd : PartsDen Cat ws₀ (F.term 𝐊)) :
    ∀ oF iF vbF lF, PosAtL 𝐎 ρ c (𝐅 F) oF iF vbF lF →
      ∃ iG, PosAtL 𝐎 ρ c (𝐅 G) (compressedBase (𝐅 F) Wp oF) iG vbF lF := by
  have he := blank_emptyId Cat ws₀ T
  induction hw with
  | refl => intro oF iF vbF lF h; exact ⟨iF, by simpa [compressedBase] using h⟩
  | @left F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      have hc : FamDiscAt (.local p none (.disc C (.disc F .nil))) [.tens_l] C := .body (.disc .self)
      have hf : FamDiscAt (.local p none (.disc C (.disc F .nil))) [.tens_r, .tens_l] F :=
        .body (.discR (.disc .self))
      have hu := cupImg_blank (act := act) code hact hone hσ hC (hc.partsDen hd)
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_r.tens_l
      have hv0 : nVars (𝐅 C) = 0 := by simp [nVars, hu.2.2.1]
      have he1 : outPC T P.X (Cat.plusProgram ws₀) (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 :=
        he.2.1
      rw [he1, hv0, Nat.add_zero] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih (hf.valid hv) (hf.partsDen hd) _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩
  | @right F Wp s p C _ hC ih =>
      intro oF iF vbF lF h
      have hf : FamDiscAt (.local p none (.disc F (.disc C .nil))) [.tens_l] F := .body (.disc .self)
      have hc : FamDiscAt (.local p none (.disc F (.disc C .nil))) [.tens_r, .tens_l] C :=
        .body (.discR (.disc .self))
      have hu := cupImg_blank (act := act) code hact hone hσ hC (hc.partsDen hd)
      simp only [Disc.term, Body.term, flatten] at h
      have h2 := h.tens_l
      have he1 : outPC T P.X (Cat.plusProgram ws₀) (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [])) = 1 :=
        he.2.1
      have hc1 : outPC T P.X (Cat.plusProgram ws₀) (𝐅 C) = 1 := hu.2.1
      rw [outPC_tensor, he1, hc1, one_mul] at h2
      simp only [permLift, inv_one, one_mul] at h2
      obtain ⟨iG, hG⟩ := ih (hf.valid hv) (hf.partsDen hd) _ _ _ _ h2
      exact ⟨iG, by simpa [Disc.term, Body.term, flatten, compressedBase] using hG⟩

end Wrap

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐋𝐰" => Cat.idPorts r.program Lw
local notation "𝐔𝐜" => Cat.cupPorts r.program (dualPorts Pp)
local notation "𝐏𝐢" => Cat.idPorts r.program Pp
local notation "𝐐𝐢" => Cat.idPorts r.program (dualPorts Pp)
local notation "𝐙𝐜" => CExpr.tensor (Cat.capPorts r.program Pp) (Cat.idPorts r.program (Rest ++ Pp))
local notation "𝐩𝐉" => [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
local notation "𝐨𝐉" => o + leafCount (CExpr.tensor 𝐋𝐰 𝐔𝐜) + leafCount (CExpr.tensor Gs 𝐏𝐢) + leafCount 𝐐𝐢
local notation "𝐯𝐉" => vbT + nVars (CExpr.tensor 𝐋𝐰 𝐔𝐜) + nVars (CExpr.tensor Gs 𝐏𝐢) + nVars 𝐐𝐢

/-- **The step of a map of a rotated form** `.rotMap tR tL j k`, whose expansion is the rotation
`Cat.rotMapE (x_J) G_s L P R` of the expansion of the map `j` of the form: from the invariant of `j` at its place in
the expansion, the agreement of the node with its disc before any cup (the number of target letters, the input letters
and the output permutation, `hnode`), and, at each place of the node's disc after the cups placed later, reduced to the
disc `G` with cups placed strictly inside its front (`hdec`): a place of the disc of `j` in the disc of the root
(`Record.DLinkDisc`) with its written-out part at the lift of the ports, and the two halves of the simulation at `G`
given the simulation of `x_J` by that part. -/
theorem Record.nodeInvDisc_rotMap {i o j : ℕ} {Gs : CExpr P.R.signature} {Lw Pp Rest : List (ℕ × Bool)}
    (hx : 𝐱 i = Cat.rotMapE r.program (𝐱 j) Gs Lw Pp Rest)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hnode : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
      inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ (Δ G : Disc Letter (Section14Composite.Piece P)) (EG : List LetterEntry) (Wp : List Step) (s τ : ℕ → ℕ),
        (Record.partsAt' Cat leg cands K r i).disc = some Δ → EndWrap 𝐊 G F Wp s →
        DiscInnerE 𝐊 isDiscL splitAtL cutAtL Δ (Record.letterEs' Cat K r leg cands ext i o).1 G EG τ →
        (∀ e ∈ EG, UnderE Wp e E') →
        ∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (𝐱 i) o iT vbT lT →
        ∀ iD vbD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 G) (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) iD vbD lT →
        ∃ (PJ : List Step) (FJ : Disc Letter (Section14Composite.Piece P)) (σJ : ℕ → ℕ) (EJ : List LetterEntry)
          (iJ vbJ : ℕ),
          Record.DLinkDisc Cat K r leg cands ext Δr j (Record.childOff Cat K r i 𝐩𝐉 o) PJ FJ σJ EJ ∧
          PosAtL 𝐎 1 (𝐜𝐃) (𝐅 FJ) (compressedBase (𝐜𝐃) PJ 0) iJ vbJ (permLift (𝐎 𝐏𝐢) lT) ∧
          (NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD σJ
              (𝐱 j) (𝐅 FJ) 𝐨𝐉 (compressedBase (𝐜𝐃) PJ 0) 𝐯𝐉 vbJ (permLift (𝐎 𝐏𝐢) lT) (permLift (𝐎 𝐏𝐢) lT) →
            RotSidesHalf T code act 𝐈 𝐎 P.X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD
              𝐋𝐰 𝐔𝐜 Gs 𝐏𝐢 𝐐𝐢 (𝐱 j) 𝐏𝐢 𝐙𝐜 (𝐅 G) o vbT (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbD lT lT ∧
            RotPortsHalfS T code act 𝐈 𝐎 P.X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD
              𝐋𝐰 𝐔𝐜 Gs 𝐏𝐢 𝐐𝐢 (𝐱 j) 𝐏𝐢 𝐙𝐜 (𝐅 G) o vbT (compressedBase (𝐜𝐃) (Pth ++ Wp) 0) vbD lT lT τ))
    (hIJ : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr j
      (Record.childOff Cat K r i 𝐩𝐉 o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  have hlink' := hlink
  obtain ⟨Δ, hΔ, hfam, hins, -⟩ := hlink'
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, hστ, hunder⟩ := DiscInsE.inner hins
  have hvF := hfam.valid hvr
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_atV code hact hone hσ hwr hvF hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  obtain ⟨PJ, FJ, σJ, EJ, iJ, vbJ, hlinkJ, hposJ, hhalf⟩ :=
    hdec Pth F σ E' hlink Δ G EG Wp s τ hΔ hwr hinner hunder iT vbT lT hT iG vbD hG
  have hoJ : Record.childOff Cat K r i 𝐩𝐉 o = 𝐨𝐉 := by
    simp [Record.childOff, hx, PlusCatalogue.rotMapE, compressedBase]
  have hT' := hT
  rw [hx] at hT'
  unfold PlusCatalogue.rotMapE at hT'
  have hTJ := hT'.compR.compR.compL.tens_r.tens_l
  rw [← hoJ] at hTJ
  have hJ := (hIJ _ _ _ hTJ PJ FJ σJ EJ hlinkJ iJ vbJ _ hposJ rfl).1
  rw [hoJ] at hJ
  obtain ⟨hS, hP⟩ := hhalf hJ
  have hrot := NodeSimS.rotHalves hJ hS hP
  have hwrap := EndWrap.nodeSimS_at hact hone hσ hwr hvF hdF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hrot)
  obtain ⟨hlen, hin, hout⟩ := hnode Δ hΔ
  have hbF := BendsListed.of_targets Cat (t := F.term 𝐊) (fun x hx => (hdF.1 x hx).2.2)
  have hag := hins.toAt.forget.agree (code := code) hact hone hσ hbF
  refine ⟨?_, hin.trans hag.input, hout.trans hag.output⟩
  rw [hx]
  refine hwrap.congr_σ_lt fun k hk => ?_
  have hk' : k < (runTgt (𝐖) (𝐱 i) o).length := by rw [hx]; exact hk
  exact (hστ k (by omega)).symm

end SymPlGH.Paper.Section14Record
