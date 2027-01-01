module

public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Evaluation.Odd.Record.DensityKron
public import SymPlGH.Evaluation.Odd.Record.BlockProductAppend
public import SymPlGH.Evaluation.Odd.Record.TermRules
public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.InsertPassMove

/-!
# The blocks and the densities of a juxtaposition

Theorem 15.20 (juxtapositions joined by unit edges; the density is the product
of the densities of the parts, the blocks ordered by their positions).

The blocks of `s ⊗ s'` are those of `s` followed by those of `s'` moved past `U₁` (`treeBlockList_tensor`), the
outputs of the second factor keyed past the first (`treeOutputKeys_move`); the projection onto a joined word vanishes
when the readers of its first part vanish (`pieceProj_append_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend
open SymPlGH.Evaluation.Odd.Overlap (siteKron)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (V : VerificationData R laws)
  (K : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.output k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- The block index of a vertex on a word of pieces. -/
abbrev keyOf (U : List (Fin V.pieces)) (x : TreeVertex R.signature R.Perms) : Fin V.blockCount :=
  K x.coupon (vertexLabelSix x.labels) fun j => treeOutputKeys U x j.val

/-- The positions of the vertices of a tree state without grows lie in its word. -/
theorem positions_lt {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) :
    ∀ x ∈ treeVertices R.slotAct t ℓ, ∀ q ∈ x.positions, q < w.length := by
  intro x hx q hq
  have hp := treeBlockList_positions_flat (act := R.slotAct) (fun _ => (0 : Fin 1)) ht ℓ
  have : q ∈ Overlap.positions (treeBlockList R.slotAct (fun _ => (0 : Fin 1)) t ℓ) := by
    simp only [Overlap.positions, treeBlockList, List.flatMap_map]
    exact List.mem_flatMap.mpr ⟨x, hx, hq⟩
  have := hp.subset this
  simpa using this

/-- The action of the passage on a word commutes with scalar multiplication. -/
theorem act_smul (U : List (Fin V.pieces)) (c : L.K) (y : R.OMap [] (R.jflat V.base U)) :
    RecordDatum.act laws V.pass U (c • y) = c • RecordDatum.act laws V.pass U y := by
  unfold RecordDatum.act
  rw [ocomp_smul_right, otensor_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]

namespace VerificationData

end VerificationData

end SymPlGH.Evaluation.Odd.Record
