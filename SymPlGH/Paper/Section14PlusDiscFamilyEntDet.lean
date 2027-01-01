module

public import SymPlGH.Paper.Section14PlusDetachedSubInv
public import SymPlGH.Paper.Section14PlusDiscEntLoc
public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks

/-! # Typed entries of a detached subtree, including the entire output

The top crossing can refer to an output letter whose own address was not marked.
Keep these addresses through the induction as well.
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
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
  (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (U : ℕ × ℕ → Prop)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

def detEntU (W : WordProgram) (U : ℕ × ℕ → Prop) (tm : CExpr P.R.signature) (oT : ℕ) (x : ℕ × ℕ) : Prop :=
  U x ∨ x ∈ (runTgt W tm oT).map Prod.fst

def Record.DetPartEnt (tm : CExpr P.R.signature) (D : Disc Letter (Section14Composite.Piece P)) (oT : ℕ)
    (im : ℕ × ℕ → Option DImg) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) tm oT iT vbT lT →
    ∀ Pth F σ E', Record.DetSubLink Cat K r leg cands ext Δr D (detSubEntries Cat r tm D oT im) Pth F σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program (F.term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD →
        Record.EntSim Cat K r leg cands ext extMap T inProgram outP X (detEntU 𝐖 U tm oT) Δr tm oT lT ∧
        outP tm = outP (flatten Cat r.program (F.term (𝐊)))

/-- **The invariant of a subtree** `t` of a detached tree of the node `i` on the side `s` (counter `j`, cups to be
placed at the positions `G` of its front), its expansion standing at the leaf `oT` of `D⁺`. -/
def Record.DetSubEnt (i : ℕ) (s : Bool) (t : RTree) (j oT : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.treeMap r.program (rleg) i s t j = some (tm, jt) →
    detTree Cat r.program leg i s t j G = some (D, jd) →
    Record.DetPartEnt Cat K r leg cands ext extMap T inProgram outP X U Δr tm D oT
      (detTreeImg Cat r.program (rleg) i s t j oT G [])

/-- **The invariant of the further subtrees at an equality tensor**, as `Record.DetSubEnt`. -/
def Record.DetForestEnt (i : ℕ) (s : Bool) (cs : RForest) (j oT : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.forestMap r.program (rleg) i s cs j = some (tm, jt) →
    detForest Cat r.program leg i s cs j G = some (D, jd) →
    Record.DetPartEnt Cat K r leg cands ext extMap T inProgram outP X U Δr tm D oT
      (detForestImg Cat r.program (rleg) i s cs j oT G [])


end SymPlGH.Paper.Section14Record
