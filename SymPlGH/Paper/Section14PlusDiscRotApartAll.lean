module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotApart
public import SymPlGH.Paper.Section14PlusDiscRotExt

/-!
# The letter entries of the map of a rotated form are apart (Section 14.10, Lemma 14.47)

Two lists of entries apart in one interval whose covered letters never meet are apart together (`InvL.appendCov`). The
entries of the ports of the map of a rotated form cover letters in the leaves of the cups, the identities of the ports
and of the dual ports, the caps and the last identities (`RotPortInv.covers`); those of the sides in the leaves of the
identities of the sources of the sides and of the sides; those of the disc of the map of the form in its leaves. These
blocks of leaves follow each other in the expansion, so all the entries are apart in the leaves of the expansion
(`rotMapEntries_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- **Two lists apart in one interval whose covered letters never meet are apart together.** -/
theorem InvL.appendCov {L₁ L₂ : List LetterEntry} {lo len : ℕ} (h₁ : InvL extCov L₁ lo len)
    (h₂ : InvL extCov L₂ lo len)
    (hd : ∀ a ∈ L₁, ∀ b ∈ L₂, ∀ x, entryCovers extCov a x → entryCovers extCov b x → False) :
    InvL extCov (L₁ ++ L₂) lo len := by
  refine ⟨List.pairwise_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb x hx => hd a ha b hb x hx.1 hx.2⟩, fun e he x hx => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact h₁.2 e he x hx
  · exact h₂.2 e he x hx

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {oR oL : Option (RotSide P)}
  {ss : List (Option (RotSide P) × Option (RotSide P))} {Qp Pp Rest : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => leafCount (Cat.cupPorts ws Qp)
local notation "𝐏" => leafCount (Cat.idPorts ws Pp)
local notation "𝐐" => leafCount (Cat.idPorts ws Qp)
local notation "𝐃" => leafCount (Cat.capPorts ws Pp)
local notation "𝐑" => leafCount (Cat.idPorts ws (Rest ++ Pp))

/-- **The entries of the map of a rotated form are apart in the leaves of its expansion**: the entries of its ports,
of its sides (covering the leaves `o, …, o + lS - 1` of the identities of the sources of the sides and the leaves of
the sides after the cups) and of the disc of the map of the form (covering its leaves), the blocks of leaves following
each other as in the expansion. -/
theorem rotMapEntries_inv (hext : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    {sides child : List LetterEntry} {o lS lG lJ : ℕ}
    (hS : InvL extCov sides o (lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃 + 𝐑))
    (hScov : ∀ e ∈ sides, ∀ x, entryCovers extCov e x →
      (o ≤ x.1 ∧ x.1 < o + lS) ∨ (o + lS + 𝐂 ≤ x.1 ∧ x.1 < o + lS + 𝐂 + lG))
    (hJ : InvL extCov child (o + lS + 𝐂 + lG + 𝐏 + 𝐐) lJ) :
    InvL extCov (rotPortEntries Cat ws oR oL ss Qp Pp Rest (o + lS) (o + lS + 𝐂 + lG) (o + lS + 𝐂 + lG + 𝐏)
        (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ) (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏)
        (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃) ++ sides ++ child)
      o (lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃 + 𝐑) := by
  have hinv := rotPortEntries_inv Cat ws oR oL ss Qp Pp Rest (o + lS) (o + lS + 𝐂 + lG) (o + lS + 𝐂 + lG + 𝐏)
    (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ) (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏)
    (o + lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃) hext
  have hports := (hinv.apart (by omega) (by omega) (by omega) (by omega) (by omega)).mono
    (lo' := o) (len' := lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃 + 𝐑) (by omega) (by omega)
  have hJ' := hJ.mono (lo' := o) (len' := lS + 𝐂 + lG + 𝐏 + 𝐐 + lJ + 𝐏 + 𝐃 + 𝐑) (by omega) (by omega)
  refine (hports.appendCov hS ?_).appendCov hJ' ?_
  · intro a ha b hb x hxa hxb
    have h1 := hinv.covers ha hxa
    have h2 := hScov b hb x hxb
    omega
  · intro a ha b hb x hxa hxb
    have h2 := hJ.2 b hb x hxb
    rcases List.mem_append.mp ha with ha | ha
    · have h1 := hinv.covers ha hxa
      omega
    · have h1 := hScov a ha x hxa
      omega

section Node

variable (Cat) (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

local notation "𝐖₀" => r.program

/-- **The letter entries of a node of the map of a rotated form are apart in the leaves of its expansion**, its
expansion being the outer layer round its sides `G` and the map of the form `xJ` (`hxi`), when the entries of the sides
are apart there covering the leaves of the identities of the sources of the sides and of the sides (`hS`, `hScov`), and
the entries of the disc of the map of the form are apart in its leaves (`hJ`). -/
theorem rotMap_extApart (hext : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (sidesE : RotSidesEs P) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    {i o tR tL j k : ℕ} (hi : i < r.exprs.length) (hE : r.exprs[i] = .rotMap tR tL j k)
    {lR lL lJ cJ cR cL cLt cRt : List Item × List Item} (hlR : r.exprLegs K tR = some lR)
    (hlL : r.exprLegs K tL = some lL) (hlJ : r.exprLegs K j = some lJ) (hcJ : splitItems 𝐖₀ k lJ.2 = some cJ)
    (hcR : splitItems 𝐖₀ ((itemsWord 𝐖₀ lR.1).length - k) lR.1 = some cR)
    (hc_l : splitItems 𝐖₀ ((itemsWord 𝐖₀ lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems 𝐖₀ k lL.2 = some cLt) (hcRt : splitItems 𝐖₀ k lR.2 = some cRt)
    {G xJ : CExpr P.R.signature}
    (hxi : Record.xAt Cat K r i = .comp (.tensor (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))
        (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))))
      (.comp (.tensor G (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)))
        (.comp (.tensor (Cat.idPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) (.tensor xJ (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1))))
          (.tensor (Cat.capPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.2 ++ Cat.ports 𝐖₀ cJ.1))))))
    (hjx : Record.xAt Cat K r j = xJ)
    (hS : ∀ (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))),
      InvL extCov (sidesE oR oL ss cJ cR cL cLt cRt o) o (leafCount (Record.xAt Cat K r i)))
    (hScov : ∀ (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))),
      ∀ e ∈ sidesE oR oL ss cJ cR cL cLt cRt o, ∀ y, entryCovers extCov e y →
        (o ≤ y.1 ∧ y.1 < o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))) ∨
        (o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
            leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) ≤ y.1 ∧
          y.1 < o + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
            leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) + leafCount G))
    (hJ : InvL extCov (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
      (leafCount (Record.xAt Cat K r j))) :
    InvL extCov (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (Record.rotMapLetterEs Cat K r leg cands sidesE i o sub).2 o (leafCount (Record.xAt Cat K r i)) := by
  unfold Record.rotMapLetterEs
  simp only [hi, ↓reduceDIte, hE, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt]
  split
  · rename_i oR oL g1 g2
    split
    · rename_i ss hss
      have hSi := hS oR oL ss
      have hSc := hScov oR oL ss
      simp only [Record.childOff, hxi, compressedBase, hjx, leafCount] at hJ ⊢
      simp only [hxi, leafCount] at hSi ⊢
      have hall := rotMapEntries_inv (Cat := Cat) (ws := 𝐖₀) (oR := oR) (oL := oL) (ss := ss)
        (Qp := dualPorts (Cat.ports 𝐖₀ cJ.1)) (Pp := Cat.ports 𝐖₀ cJ.1) (Rest := Cat.ports 𝐖₀ cJ.2) hext
        (o := o) (lS := leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1)))) (lG := leafCount G)
        (lJ := leafCount xJ) (hS := hSi.mono le_rfl (by omega)) (hScov := hSc) (hJ := (hJ.mono (by omega) (by omega)).prefL (rotInnerPath oR oL ss (rotPorts Cat 𝐖₀ cJ.1).length))
      have hall' := hall.mono (lo' := o) (len' := leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ (cR.1 ++ cL.1))) +
        leafCount (Cat.cupPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) +
        (leafCount G + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) +
          (leafCount (Cat.idPorts 𝐖₀ (dualPorts (Cat.ports 𝐖₀ cJ.1))) +
            (leafCount xJ + leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1))) +
            (leafCount (Cat.capPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.1)) +
              leafCount (Cat.idPorts 𝐖₀ (Cat.ports 𝐖₀ cJ.2 ++ Cat.ports 𝐖₀ cJ.1)))))) le_rfl (by omega)
      have e1 : ∀ a b c : ℕ, a + b + c = a + (b + c) := fun _ _ _ => Nat.add_assoc _ _ _
      refine ⟨?_, ?_⟩
      · simp only [Nat.add_assoc] at hall' ⊢
        exact hall'
      · refine InvL.prefL ?_ [Step.tens_l]
        simp only [Nat.add_assoc] at hall' ⊢
        exact hall'
    · exact ⟨InvL.nil _ _, InvL.nil _ _⟩
  · exact ⟨InvL.nil _ _, InvL.nil _ _⟩

end Node

end SymPlGH.Paper.Section14Composite
