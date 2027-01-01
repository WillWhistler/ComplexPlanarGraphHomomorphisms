module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusDetachedLetterEs

/-!
# The invariant of the subtrees of a detached tree (Section 14.10, Lemma 14.47)

The disc of a detached tree is built from the discs of its subtrees (`detTree`, `detForest`), the expansion from their
maps (`PlusCatalogue.treeMap`, `PlusCatalogue.forestMap`). A subtree whose expansion stands at the leaf `oT` of `D⁺`
has the entries of its letters at the local tensors of its disc `D` (`Record.detSubEntries`, the letters read by
`detTreeImg` with paths inside `D`). Its disc stands in the disc of the root at a path `Pth`, with cups placed later
in its front (`Record.DetSubLink`, as `Record.DLinkDisc` for a node). The invariant of the subtree
(`Record.DetSubInv`) is the simulation of its expansion by the written-out disc there, up to the places the cups move,
where the two right lifts are equal and the variables of the two agree; the output permutations and the numbers of
variables of the two agree. The same for the further subtrees at an equality tensor (`Record.DetForestInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The entries of the letters of a subtree**: its expansion `tm` standing at the leaf `oT`, its letters read at the
local tensors of its disc `D` by `im` (paths inside `D`), one letter each. -/
def detSubEntries (tm : CExpr P.R.signature) (D : Disc Letter (Section14Composite.Piece P)) (oT : ℕ)
    (im : ℕ × ℕ → Option DImg) : List LetterEntry :=
  idxEntries oT (leafCount tm) (letterBound 𝐖 tm)
    (fun x => ((im x).filter fun dI => isAtomB ((D.term (𝐊)).sub dI.1)).map fun _ => Nat.pair x.1 x.2)
    (fun j => (((im (Nat.unpair j)).filter fun dI => isAtomB ((D.term (𝐊)).sub dI.1))).getD ([], 0, 0))

/-- **The disc `D` of a part of a detached tree, with its entries `Ed`, at the path `Pth` of the disc of the root**:
the disc `F` of the family at `Pth` is `D` with cups placed later in allowed places of its front (map `σ`), and the
entries moved with those cups (`E'`) are root entries under `Pth`, with the same leaf and kind. -/
def Record.DetSubLink (D : Disc Letter (Section14Composite.Piece P)) (Ed : List LetterEntry) (Pth : List Step)
    (F : Disc Letter (Section14Composite.Piece P)) (σ : ℕ → ℕ) (E' : List LetterEntry) : Prop :=
  FamDiscAt Δr Pth F ∧ DiscInsE (𝐊) isDiscL splitAtL cutAtL D Ed F E' σ ∧
    ∀ e ∈ E', ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2

/-- **The invariant of a part of a detached tree**: its expansion `tm` at the leaf `oT` of `D⁺`, its disc `D` with
the letters read by `im`. At every place of `tm` in `D⁺` and every place of `D` in the disc of the root, where the right
lifts are equal and the variables agree, `tm` is simulated by the written-out disc up to the places moved by the cups
placed later, and the output permutations agree; the target of `tm` has the length of the front of `D`, and the
numbers of variables agree at every such place of `D`. -/
def Record.DetPartInv (tm : CExpr P.R.signature) (D : Disc Letter (Section14Composite.Piece P)) (oT : ℕ)
    (im : ℕ × ℕ → Option DImg) : Prop :=
  ((∀ o, (runTgt (𝐖) tm o).length = (D.front (𝐊)).length) ∧
    ∀ Pth F σ E', Record.DetSubLink Cat K r leg cands ext Δr D (detSubEntries Cat r tm D oT im) Pth F σ E' →
      nVars tm = nVars (flatten Cat r.program (F.term (𝐊)))) ∧
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) tm oT iT vbT lT →
    ∀ Pth F σ E', Record.DetSubLink Cat K r leg cands ext Δr D (detSubEntries Cat r tm D oT im) Pth F σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program (F.term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD → (yT.drop vbT).take (nVars tm) = (yD.drop vbD).take (nVars tm) →
        NodeSimS T code act inProgram outP X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD σ
          tm (flatten Cat r.program (F.term (𝐊))) oT (compressedBase (𝐜𝐃) Pth 0) vbT vbD lT lD ∧
        outP tm = outP (flatten Cat r.program (F.term (𝐊)))

/-- **The invariant of a subtree** `t` of a detached tree of the node `i` on the side `s` (counter `j`, cups to be
placed at the positions `G` of its front), its expansion standing at the leaf `oT` of `D⁺`. -/
def Record.DetSubInv (i : ℕ) (s : Bool) (t : RTree) (j oT : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.treeMap r.program (rleg) i s t j = some (tm, jt) →
    detTree Cat r.program leg i s t j G = some (D, jd) →
    Record.DetPartInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr tm D oT
      (detTreeImg Cat r.program (rleg) i s t j oT G [])

/-- **The invariant of the further subtrees at an equality tensor**, as `Record.DetSubInv`. -/
def Record.DetForestInv (i : ℕ) (s : Bool) (cs : RForest) (j oT : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.forestMap r.program (rleg) i s cs j = some (tm, jt) →
    detForest Cat r.program leg i s cs j G = some (D, jd) →
    Record.DetPartInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr tm D oT
      (detForestImg Cat r.program (rleg) i s cs j oT G [])

end SymPlGH.Paper.Section14Record
