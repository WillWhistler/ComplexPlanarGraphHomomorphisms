module

public import SymPlGH.Paper.Section14DiscBitsComp
public import SymPlGH.Paper.Section14RecordPlusRunsWhole

/-!
# The marked wires of the parts of the nodes, node after node (Section 14.10, Lemma 14.55)

The parts of every node of the expressions of a record mark wires as the expansion with markers of the node does
(`partsAt_bitsIncl`), when every node does so given the earlier ones (the hypothesis `hstep`, one theorem per kind of
node). At the root, the term of the disc marks wires as the expansion with markers of the record
(`root_bitsIncl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (r : Record)

/-- **The parts of every node mark wires as its expansion with markers**, node after node: when every node does so
given that the earlier nodes do. -/
theorem partsAt_bitsIncl
    (hstep : ∀ i (hi : i < r.exprs.length),
      (∀ j, NodeBitsIncl Cat r.program (if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩)
        (if j < i then r.plusAt Cat (Cat.legTag r.program) K j else none)) →
      NodeBitsIncl Cat r.program
        (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
          (fun j => if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩) i r.exprs[i])
        (Cat.nodePlus r.program (Cat.legTag r.program) K (r.exprLegs K)
          (fun j => if j < i then r.plusAt Cat (Cat.legTag r.program) K j else none) i r.exprs[i])) :
    ∀ i, i < r.exprs.length →
      NodeBitsIncl Cat r.program (Record.partsAt Cat leg K r i) (r.plusAt Cat (Cat.legTag r.program) K i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  rw [partsAt_eq Cat leg K r i hi, plusAt_eq Cat (Cat.legTag r.program) K r i hi]
  refine hstep i hi fun j => ?_
  by_cases hj : j < i
  · simp only [hj, ↓reduceIte]
    exact ih j hj (by omega)
  · simp only [hj, ↓reduceIte]
    exact nodeBitsIncl_none Cat r.program none

/-- **At the root, the term of the disc marks wires as the expansion with markers of the record.** -/
theorem root_bitsIncl {i : ℕ} (hroot : r.rootNode = i)
    (h : NodeBitsIncl Cat r.program (Record.partsAt Cat leg K r i) (r.plusAt Cat (Cat.legTag r.program) K i))
    {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt Cat leg K r i = some Δ) :
    BitsIncl Cat r.program (Disc.term (plusKinds Cat r.program) Δ) (Record.plusTagged Cat K r).2 := by
  obtain ⟨x, hx, hinc⟩ := h.1 Δ hΔ
  have e : (Record.plusTagged Cat K r).2 = x := by
    rw [plusTagged_snd, hroot]
    unfold Record.nodeTagged
    change ((r.plusAt Cat (Cat.legTag r.program) K i).getD _) = x
    rw [hx]
    rfl
  rw [e]
  exact hinc

end SymPlGH.Paper.Section14Composite
