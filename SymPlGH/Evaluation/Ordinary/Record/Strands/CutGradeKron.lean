module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedUnitBasis
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The parity operator of a letter at the cut in Kronecker coordinates

See Section 17.

A parity of the Kronecker coordinates of the letters gives letter operators, the parity operators, which keep the labels
(`gradingOp_labels`), commute with every diagonal operator (`gradingOp_comm_diagonal`) and read through the letter
columns as the parity operators of the parities of the fibre coordinates (`colBlocks_gradingOp`). At the cut the
**parity of a coordinate** (`cutParT`) is the parity of its row index plus that of its column index plus a parity of
its core (labels, tag, blocks and multiplicity number), which the slots of the row and the column index keep
(`cutRow_core_set`, `cutCol_core_set`). Read through the letter columns it is the parity of the gauge coordinates
(`colBlocks_cutParT`); on the typed `X` and its dual the parity of the core is the parity of the key of the coordinate
on the multiplicity strand (`keyGrade`, `keyGrade_odd`). Its parity operator commutes with the grade projectors of the
gauge (`cutParT_comm_gaugePg`) and with the projectors of the tags of the gauge when the projectors of the typed `X`
join coordinates of equal parity only (`cutParT_comm_gaugePt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators

section Kron

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- **A parity operator commutes with every diagonal operator.** -/
theorem gradingOp_comm_diagonal {α : Type} [Fintype α] [DecidableEq α] (g : α → ZMod 2) (f : α → ℂ) :
    gradingOp g * diagonal f = diagonal f * gradingOp g := by
  simp only [gradingOp, diagonal_mul_diagonal, mul_comm]

variable (Φ σ)

/-- **A parity operator of the Kronecker coordinates read through the letter columns** is the parity operator of the
parities of the fibre coordinates. -/
theorem colBlocks_gradingOp (g : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2) (x : Fin n) (a b : J₀) :
    colBlocks Φ σ (fun x => gradingOp (g x)) x a b = gradingOp fun i => g x (totEquiv Φ σ x ⟨(a, b), i⟩) := by
  ext i' i
  show ((letterCol Φ σ x a b)ᴴ * gradingOp (g x) * letterCol Φ σ x a b) i' i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (totEquiv Φ σ x ⟨(a, b), i⟩)]
  · rw [gradingOp, mul_diagonal, conjTranspose_apply, gradingOp, diagonal_apply]
    simp only [letterCol, ite_true, mul_one]
    by_cases h : i' = i
    · subst h
      simp
    · have h' : totEquiv Φ σ x ⟨(a, b), i⟩ ≠ totEquiv Φ σ x ⟨(a, b), i'⟩ := fun e =>
        h (eq_of_heq (Sigma.mk.inj ((totEquiv Φ σ x).injective e)).2).symm
      simp [h, h']
  · intro t _ ht
    simp only [letterCol, ht, ite_false, mul_zero]
  · simp

end Kron

section Cut

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (grOf : ∀ y, Gy y → G)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  (upar : Blk → Fin B → ZMod 2)
  (mK : ∀ x : Fin T.letters, (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K → ZMod 2)

open scoped Notation.PΦ_2_strands

/-- **The parity of a coordinate at the cut** (Section 17): the
parity of its row index plus that of its column index, each at its block, plus the parity `mK` of its core. -/
def cutParT (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) : ZMod 2 :=
  upar (coreT P gg σ' fam blkX multX x t).2.2.1.1 (rowT P gg σ' rowI x t) +
    upar (coreT P gg σ' fam blkX multX x t).2.2.1.2 (colT P gg σ' colI x t) + mK x (coreT P gg σ' fam blkX multX x t)

/-- **The parity of the core of a coordinate of the typed `X` or its dual**: the parity `multPar` of its key on the
multiplicity strand, its labels and blocks in the order of the upward `X` with its multiplicity number; zero on the
other letters. -/
def keyGrade (multPar : J₀ × J₀ × (Blk × Blk) × Fin K → ZMod 2) (x : Fin T.letters)
    (core : (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K) : ZMod 2 :=
  match letterOf ρ x with
  | some (.odd b) => multPar (if b then (core.1.2, core.1.1, core.2.2.1.swap, core.2.2.2)
      else (core.1.1, core.1.2, core.2.2.1, core.2.2.2))
  | _ => 0

/-- On the typed `X` and its dual the parity of the core is that of its key. -/
theorem keyGrade_odd (multPar : J₀ × J₀ × (Blk × Blk) × Fin K → ZMod 2) (b : Bool)
    (core : (J₀ × J₀) × Gy (someL σ' (ρ.letter (.odd b))) × (Blk × Blk) × Fin K) :
    keyGrade ρ σ' multPar (ρ.letter (.odd b)) core = multPar (if b then (core.1.2, core.1.1, core.2.2.1.swap,
      core.2.2.2) else (core.1.1, core.1.2, core.2.2.1, core.2.2.2)) := by
  unfold keyGrade
  rw [letterOf_letter]

/-- **The parity of the coordinates at the cut read through the letter columns** is the parity of the gauge
coordinates: of the row index plus that of the column index plus the parity of the core. -/
theorem colBlocks_cutParT (x : Fin T.letters) (a b : J₀) :
    colBlocks PΦ (someL σ') (fun x => gradingOp (cutParT P gg σ' fam rowI colI blkX multX upar mK x)) x a b =
      gradingOp fun c => upar (blkX _ a b c).1 (rowI _ a b c) + upar (blkX _ a b c).2 (colI _ a b c) +
        mK x ((a, b), fam _ a b c, blkX _ a b c, multX _ a b c) := by
  rw [colBlocks_gradingOp]
  congr 1
  funext c
  simp only [cutParT, rowT_totEquiv, colT_totEquiv, coreT_totEquiv]

/-- **The parity operator of the coordinates at the cut commutes with the projectors of the tags of the gauge**, when
the projectors of the typed `X` join coordinates of equal parity only. -/
theorem cutParT_comm_gaugePt
    (hptX : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
      cutParT P gg σ' fam rowI colI blkX multX upar mK (ρ.letter (.odd b)) s =
        cutParT P gg σ' fam rowI colI blkX multX upar mK (ρ.letter (.odd b)) s')
    (x : Fin T.letters) (v : Fin d) :
    gradingOp (cutParT P gg σ' fam rowI colI blkX multX upar mK x) * gaugePt ρ P gg σ' fam tagIx ptX x v =
      gaugePt ρ P gg σ' fam tagIx ptX x v * gradingOp (cutParT P gg σ' fam rowI colI blkX multX upar mK x) := by
  unfold gaugePt
  split
  · rename_i b hb
    obtain rfl := letterOf_eq_some ρ hb
    exact (even_of_apply fun s s' h => hptX b v s s' h).symm
  · exact gradingOp_comm_diagonal _ _

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
