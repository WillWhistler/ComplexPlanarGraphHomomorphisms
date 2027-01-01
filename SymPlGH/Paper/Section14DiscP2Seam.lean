module

public import SymPlGH.Paper.Section14DiscP2
public import SymPlGH.Paper.Section14DiscBitsSeamPair

/-!
# Every turn along the disc with the seams off the colour wires is linked to a variable (Section 14.10, Lemma 14.55)

At the disc `Δ'` with the seams of the root of a closed record, related to the disc `Δ` of the root by the seams of the
maps of the rotated forms (`SeamRelPR`): a turn letter off the colour wires linked to no variable marks the root part of
`Δ'` actively (Stage A, `stageA_termBits`); the marked wires of `Δ` are those of the expansion with markers of the root
(Stage B, `root_bitsIncl`, `partsAt_bitsIncl`), and so are those of `Δ'`, every seam passing every marking
(`SeamRelPR.bitsIncl`); an active marking of the expansion with markers of the root is impossible (`p2_root_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (r : Record)

/-- **Every turn letter of the expansion along the disc with the seams off the colour wires is linked to a variable**
(Lemma 14.55), at a disc `Δ'` with the seams of the maps of the rotated forms inserted into the disc `Δ` of the root of
a closed record: from the shapes of the parts of `Δ'` (`hD`, `hA`), the clearance and the colours of the local tensors
(`hclear`, `hturnc`), and the marking of the wires node after node (`hstep`). -/
theorem p2_root' (hW : Record.RunsArcs Cat K r) (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {rotAt : ℕ → Prop} {i : ℕ} (hroot : r.rootNode = i) (hi : i < r.exprs.length) {Δ Δ' : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) (hrel : SeamRelPR Cat r.program leg rotAt Δ' Δ)
    (hD : StartBlocks Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')))
    (hT : CExpr.Typed P.X (Cat.plusProgram r.program) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ'))
      [] [])
    (hA : AtomShapes Cat r.program (Disc.term (plusKinds Cat r.program) Δ'))
    (hclear : ∀ (a : Piece P) (o : ℕ) (x₀ : ℕ × ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) a.expr o →
      BlocksGoodAt (StartBlock Cat r.program)
        (BlockClear (Cat := Cat) (r := r) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀)
        a.expr o →
      (∀ y ∈ runSrc (Cat.plusProgram r.program) a.expr o,
        ¬ Bit Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀ y.1) ∧
        ∀ y ∈ runTgt (Cat.plusProgram r.program) a.expr o,
          ¬ Bit Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀ y.1)
    (hturnc : ∀ (a : Piece P) (o : ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) a.expr o →
      ∀ e ∈ leavesFrom a.expr o, ∀ y, TurnLetterOf (Cat.plusProgram r.program) e.2 e.1 y →
        ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) y)
    (hstep : ∀ j (hj : j < r.exprs.length),
      (∀ j', NodeBitsIncl Cat r.program (if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩)
        (if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none)) →
      NodeBitsIncl Cat r.program
        (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
          (fun j' => if j' < j then Record.partsAt Cat leg K r j' else ⟨none, none, none⟩) j r.exprs[j])
        (Cat.nodePlus r.program (Cat.legTag r.program) K (r.exprLegs K)
          (fun j' => if j' < j then r.plusAt Cat (Cat.legTag r.program) K j' else none) j r.exprs[j]))
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]) :
    ∀ x₁ k, (x₁, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns
        (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) 0 0 →
      ¬ ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₁ →
        VarLinked (Cat.plusProgram r.program) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₁ :=
  p2_root_of Cat K r hW
    (SeamRelPR.bitsIncl hrel (root_bitsIncl Cat leg K r hroot (partsAt_bitsIncl Cat leg K r hstep i hi) hΔ))
    letterCup (fun _ _ hx hc hv => stageA_termBits hinj hl hD hT hA hclear hturnc letterCup hx hc hv)

/-- **Every turn letter of the expansion along the disc with the seams off the colour wires is linked to a variable at
a record with the hypotheses of the value** (Lemma 14.55): at the disc `Δ'` with the seams of the root, where the wires
of the seams exist (`hS`), with the typing of the closed expansion along `Δ'` (`hE`). -/
theorem p2_of_record' {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ} (H : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K)
    (hW : Record.RunsArcs Cat K r) (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {cands : Bool → List Letter} (hS : SeamWiresExist Cat r.program cands)
    {i : ℕ} (hroot : r.rootNode = i) (hi : i < r.exprs.length) {Δ' : Disc Letter (Piece P)}
    (hΔ' : Record.discAt' Cat leg cands K r i = some Δ') {E : OExpr P.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram r.program)
      (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) = some (⟨[], [], E⟩, ps))
    (hD : StartBlocks Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')))
    (hA : AtomShapes Cat r.program (Disc.term (plusKinds Cat r.program) Δ'))
    (hclear : ∀ (a : Piece P) (o : ℕ) (x₀ : ℕ × ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) a.expr o →
      BlocksGoodAt (StartBlock Cat r.program)
        (BlockClear (Cat := Cat) (r := r) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀)
        a.expr o →
      (∀ y ∈ runSrc (Cat.plusProgram r.program) a.expr o,
        ¬ Bit Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀ y.1) ∧
        ∀ y ∈ runTgt (Cat.plusProgram r.program) a.expr o,
          ¬ Bit Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₀ y.1)
    (hturnc : ∀ (a : Piece P) (o : ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) a.expr o →
      ∀ e ∈ leavesFrom a.expr o, ∀ y, TurnLetterOf (Cat.plusProgram r.program) e.2 e.1 y →
        ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) y)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]) :
    ∀ x₁ k, (x₁, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns
        (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) 0 0 →
      ¬ ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₁ →
        VarLinked (Cat.plusProgram r.program) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) x₁ := by
  have h := discAt'_relR Cat leg cands K r hS i
  rw [hΔ'] at h
  rcases orel_elim h with ⟨h1, -⟩ | ⟨a', Δ, h1, hΔ, hrel⟩
  · cases h1
  · cases h1
    exact p2_root' Cat leg K r hW hinj hl hroot hi hΔ hrel hD ⟨E, ps, hE⟩ hA hclear hturnc
      (nodeBitsIncl_step H hnc hrot hl hold hcov) letterCup

end SymPlGH.Paper.Section14Composite
