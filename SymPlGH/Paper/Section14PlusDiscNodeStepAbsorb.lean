module

public import SymPlGH.Paper.Section14PlusDiscNodeStepBody
public import SymPlGH.Paper.Section14PlusDiscNodeAbsorb

/-!
# The step of a node whose disc is the disc of its first node (Section 14.10, Lemma 14.47)

A cup placed in a front and a composite of maps kept as the disc of its first node have the disc of their first node `a`
(with the cups pushed into it, for a placed cup), and the expansion `x_a ; g` with `g` a tensor product of identities and
cups. The invariant of `a` at the same disc, with the letters of `g` read at the places of the target of the disc, gives
the invariant of the node (`Record.nodeInvDisc_absorb`, from `NodeSimS.absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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
local notation "𝐰" => WireMove T code act 𝐈 𝐎 X (𝐖) passes 1 (𝐜𝐃) yD

/-- **The step of a node whose disc is the disc of its first node `a`, its expansion `x_a ; g`**: from the invariant of
`a` at the same disc (with its own map `σa` of the places), where the source letters of `g` are read at the places
`σa` and its target letters at the places `σ` of the target of the disc, the invariant of the node. -/
theorem Record.nodeInvDisc_absorb {i o a : ℕ} {g : CExpr P.R.signature}
    (hxc : a < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) g)
    (hact : ∀ t, act t 1 = 1) (hact1 : ∀ a, act 1 a = a)
    (hout : 𝐎 (Record.xAt Cat K r a) = 𝐎 g) (hfree : OccFree g = true)
    (hp : compPairs (𝐖) g (o + leafCount (Record.xAt Cat K r a)) = [])
    (hno : ∀ e ∈ leavesFrom g (o + leafCount (Record.xAt Cat K r a)), (∀ a s t, e.2 ≠ .table a s t) ∧
      (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a]))
    (hchild : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1))
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨-, hx⟩ := hxc
  obtain ⟨σa, Ea, hla, hgs, hgt⟩ := hchild Pth F σ E' hlink
  rw [hx] at hT ⊢
  have hA := hIa _ _ _ hT.compL _ _ _ _ hla _ _ _ hD hl
  refine ⟨NodeSimS.absorb hA.1 hT.posAt hact hact1 hout hfree hp hno hgs hgt, hA.2.1, ?_⟩
  show 𝐎 g = _
  rw [← hout]; exact hA.2.2

end SymPlGH.Paper.Section14Record
