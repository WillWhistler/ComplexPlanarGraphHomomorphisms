module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeMult
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The coherent matrix-unit gauge at the cut of a type Q record

See Lemma 17.19.

A **coherent matrix-unit gauge of type Q** (`CutGaugeQ`) is a coherent matrix-unit gauge at the cut with a
multiplicity of two on `A` (`CutGaugeMult`) in which the multiplicity number of a coordinate of `A` is its bit `c`:
left multiplication by the odd generator toggles the bit and keeps the tag, the row and the column (`leftA`). On the
typed `X` and its dual the multiplicity number of a coordinate carries a sector `σ` and a bit `c`: left multiplication
by the odd generator toggles the bit (`leftX`), right multiplication toggles it with the sign `(-1)^σ` (`rightX`), the
blocks, rows, columns and the sector kept. The bit of a coordinate (`bitA`, `bitXOf`) and its partner of the other bit
(`copyA`, `copyX`) are the data of the bit coordinates of type Q.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ') {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  {G' : Type} [Fintype G'] [DecidableEq G']
  (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (ιg : G' → G') (blkOf : G' → Blk × Blk) {K : ℕ}
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)

open scoped Notation.LA_strands

/-- **The odd generator in the multiplicity coordinates of type Q**: the toggle of the bit, the sector kept, an
involution of the multiplicity numbers of the typed `X`. -/
structure QMultCoords (K : ℕ) where
  /-- The partner of a multiplicity number: the other bit at the same sector. -/
  tog : Fin K → Fin K
  /-- The sector `σ` of a multiplicity number. -/
  sec : Fin K → Fin 2
  /-- The bit `c` of a multiplicity number. -/
  bit : Fin K → Fin 2
  tog_tog : ∀ k, tog (tog k) = k
  sec_tog : ∀ k, sec (tog k) = sec k
  bit_tog : ∀ k, bit (tog k) = bit k + 1

/-- **The sign of the odd generator at a multiplicity number** of the typed `X` (`b = false`) or its dual
(`b = true`): the left multiplication carries the sign `(-1)^σ` on the typed `X` and the right one on its dual
(Lemma 17.27: the cup exchanges the two sides). -/
def qSign (Mq : QMultCoords K) (right b : Bool) (k : Fin K) : ℂ :=
  if right = b then (-1 : ℂ) ^ (Mq.sec k).val else 1

/-- **A coherent matrix-unit gauge at the cut of type Q** (Section 17, Clifford summands): a coherent matrix-unit
gauge with a multiplicity of two on `A` in which left multiplication `lA` by the odd generator toggles the
multiplicity number of a coordinate of `A`, keeping its tag, row and column, and the grading `GrA` is the sign of the
multiplicity number; on the typed `X` and its dual, with multiplicity coordinates `Mq`, left and right multiplication
`lX`, `rX` by the odd generator toggle the bit of the multiplicity number of a live coordinate, keeping the block, the
row and the column, one of them with the sign of its sector (`qSign`), and the grading `GrX` is the sign of the bit. -/
structure CutGaugeQ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l)
    (lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
      (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ) (Mq : QMultCoords K) : Prop
    extends CutGaugeMult ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX where
  leftQA : ∀ l m, V LA l m * lA l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧
      colA l m c' = colA l m c then 1 else 0
  parA : ∀ l m, V LA l m * GrA l m * (V LA l m)ᴴ = diagonal fun c => (-1 : ℂ) ^ (multA l m c).val
  leftQX : ∀ b l m, V (letterX ρ σ' b) l m * lX b l m * (V (letterX ρ σ' b) l m)ᴴ = Matrix.of fun c' c =>
    if liveX b l m c = true ∧ liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧
      colX b l m c' = colX b l m c ∧ multX b l m c' = Mq.tog (multX b l m c)
    then qSign Mq false b (multX b l m c) else 0
  rightQX : ∀ b l m, V (letterX ρ σ' b) l m * rX b l m * (V (letterX ρ σ' b) l m)ᴴ = Matrix.of fun c' c =>
    if liveX b l m c = true ∧ liveX b l m c' = true ∧ blkX b l m c' = blkX b l m c ∧ rowX b l m c' = rowX b l m c ∧
      colX b l m c' = colX b l m c ∧ multX b l m c' = Mq.tog (multX b l m c)
    then qSign Mq true b (multX b l m c) else 0
  parX : ∀ b l m, V (letterX ρ σ' b) l m * GrX b l m * (V (letterX ρ σ' b) l m)ᴴ =
    diagonal fun c => (-1 : ℂ) ^ (Mq.bit (multX b l m c)).val

/-- **A coherent matrix-unit gauge at the cut of type Q with the right multiplication** (Section 17, Clifford
summands): a coherent matrix-unit gauge of type Q in which right multiplication `rA` by the odd generator toggles the
multiplicity number of a coordinate of `A`, keeping its tag, row and column, with the sign `(-1)^σ` of the sector `σ`
of the tag (`gaugeSgA`), the sector the cup of `A` carries. -/
structure CutGaugeQR (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G') (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B)
    (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
    (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
    (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
    (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
    (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l)
    (lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ)
    (lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
      (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ) (Mq : QMultCoords K)
    (rA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ) : Prop
    extends CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX
      GrX Mq where
  rightQA : ∀ l m, V LA l m * rA l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧
      colA l m c' = colA l m c then (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB V famA l m (famA l m c)).val else 0

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
