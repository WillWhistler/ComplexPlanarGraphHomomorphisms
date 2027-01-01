module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusDiscLetterMapScalar

/-!
# The step of a scalar times a node (Section 14.10, Lemma 14.47)

A scalar times a node `a` has the expansion of `a`, the parts of `a` in the family with seams and the letter entries of
`a` standing at the same leaf of `D⁺`. Its invariants (disc, construction (C1), local tensor in its port) are those of
`a` at the leaf of the node: `Record.nodeInvDisc_scalar`, `Record.nodeInvBody_scalar`, `Record.nodeInvPort_scalar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

/-- **The disc of a scalar times a node** is simulated as the disc of the node. -/
theorem Record.nodeInvDisc_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr a
      (Record.childOff Cat K r i [] o)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.NodeInvDisc Record.DLinkDisc at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

/-- **The construction (C1) of a scalar times a node** is simulated as that of the node. -/
theorem Record.nodeInvBody_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.NodeInvBody Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr a
      (Record.childOff Cat K r i [] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.NodeInvBody Record.DLinkBody at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

/-- **The local tensor in its port of a scalar times a node** is simulated as that of the node. -/
theorem Record.nodeInvPort_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.NodeInvPort Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr a
      (Record.childOff Cat K r i [] o)) :
    Record.NodeInvPort Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.NodeInvPort Record.DLinkPort at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

end SymPlGH.Paper.Section14Record
