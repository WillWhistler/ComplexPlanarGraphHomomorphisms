module

public import SymPlGH.Paper.Section14PlusDiscNodeStepParts
public import SymPlGH.Paper.Section14PlusDiscNodeWrap
public import SymPlGH.Paper.Section14PlusDiscPathLeaves
public import SymPlGH.Paper.Section14PlusDiscNodeWrapListed

/-!
# The step of an application (Section 14.10, Lemma 14.47)

The disc of an application `m a` is the construction (C1) of the local tensor of `a` in its port followed by the
construction of `m`; after the cups placed later it is that construction, with cups in the construction of `m`, inside
cups placed around it (`EndWrap`). Its expansion is `x_a ; x_m`. The invariants of `a` (at its local tensor) and of `m`
(at its construction) give the simulation of the composite (`NodeSimS.wireComp`), which carries over to the disc with
the cups around it (`EndWrap.nodeSimS`): `Record.nodeInvDisc_apply`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

theorem Body.append_nil' : ∀ b : Body W A, b.append .nil = b
  | .nil => rfl
  | .disc d r => by simp only [Body.append, Body.append_nil' r]
  | .leg w r => by simp only [Body.append, Body.append_nil' r]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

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

/-- The written-out part at a path of the disc of the root, for a disc of the family there. -/
theorem famDiscAt_compressedSub {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)}
    (h : FamDiscAt Δr Pth F) : compressedSub (𝐜𝐃) Pth = some (𝐅 F) :=
  compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub h)

/-- **The step of a composite construction (C1)** (an application, a composite of maps not kept as a disc): from the
invariants of the first node at its local tensor in its port and of the second at its construction (C1), and the places
of the two in the disc of the node after the cups placed later (`hdec`), the invariant of its disc. -/
theorem Record.nodeInvDisc_comp {i o m a : ℕ}
    (hxc : a < i ∧ m < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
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
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbF : BendsListed Cat (F.term 𝐊) := FamDiscAt.bendsListed hfam hbr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.local (l.src 𝐊) (some l) B)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hwr hbF _ _ _ _ hD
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
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hwr hbF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_L hcupB he0 hwr hbF
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · rw [hlI]; exact hA.2.1
  · rw [hlO]; exact hM.2.2

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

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
local notation "𝐍" => NodeSim T code act 𝐈 𝐎 X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 X (𝐖) passes 𝐌 U (Record.plusD Cat K r) (𝐜𝐃) yT yD

/-- **The step of a node whose disc is a construction (C1) with a local tensor in its port and whose expansion is a
composite `f ; g`**: from the simulation of `f` by the written-out local tensor and of `g` by the written-out
construction, at their places in the disc of the node after the cups placed later (`hdec`), the invariant of its disc. -/
theorem Record.nodeInvDisc_lam {i o : ℕ} {f g : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = .comp f g)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (hbr : BendsListed Cat (Δr.term 𝐊))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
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
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbF : BendsListed Cat (F.term 𝐊) := FamDiscAt.bendsListed hfam hbr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hwr hbF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local q (some lam) B) = .comp (flatten Cat r.program lam) (flatten Cat r.program (B.term 𝐊)) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG
  rw [hx] at hT
  have hA := hf _ _ _ hT.compL _ _ _ hG.compL hl
  have hM := hg _ _ _ hT.compR _ _ _ hG.compR hl
  have hcomp := NodeSimS.wireComp hA.1 hM.1 hG.wireBands (by rw [hA.2.2, hM.2, hl])
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hwr hbF (compressedBase (𝐜𝐃) Pth 0)
    (by rw [← hbaseG]; exact hcomp)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_L hcupB he0 hwr hbF
  rw [hx] at hag ⊢
  refine ⟨hwrap.congr_σ_lt fun k hk => (hag k hk).symm, ?_, ?_⟩
  · rw [hlI]; exact hA.2.1
  · rw [hlO]; exact hM.2

end SymPlGH.Paper.Section14Record
