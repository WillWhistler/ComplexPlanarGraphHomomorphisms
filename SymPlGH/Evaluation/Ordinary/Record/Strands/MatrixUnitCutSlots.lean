module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutFramesM
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Index slots of the coordinates at the cut

See Lemma 17.27.

The letters carrying matrix units are `A` and the typed `X` and its dual (`ActsT`). A coordinate of such a letter has
a core, its labels, tag, blocks and multiplicity number, a row and a column index (`coreT`, `rowT`, `colT`), and is
live or not (`liveT`): on a typed `X` the live coordinates span the read projection (Lemma 17.27), every coordinate of
`A` is live. When the row and the column index take every pair of values beside the
core of every live coordinate on live coordinates (`hexM`) and with the core determine the coordinate (`hinjA`,
`hinjX`), moving the row index and moving the column index of a live coordinate are independent index slots (`cutRow`,
`cutCol`, `cut_indep`), whose blocks are the left and the right block of the coordinate. Their matrix units, read
through the letter columns, are the indicators of the moves (`colBlocks_cutRow`, `colBlocks_cutCol`); they keep the
labels (`labels_cutRow`, `labels_cutCol`) and commute with the diagonal operators of functions of the core
(`cutRow_comm_diag`, `cutCol_comm_diag`). In the frames at the cut a slot keeps the strands other than its own
(`slotKeeps_rowA`, `slotKeeps_colA`, `slotKeeps_rowX`, `slotKeeps_colX`), its strand is fixed by its index on a set of
live coordinates with fixed labels, on `A` a fixed tag and on a typed `X` a fixed block (`idxStrand_rowA`,
`idxStrand_colA`, `idxStrand_rowX`, `idxStrand_colX`), and the tuple fixes the coordinate on a set of coordinates
with fixed labels (`tupInj_cut`).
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

/-- **The letters carrying matrix units**: `A` and the typed `X` and its dual. -/
def ActsT {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
    (ρ : CompiledRoles T N W) (x : Fin T.letters) : Prop :=
  x = ρ.letter .even ∨ ∃ b, x = ρ.letter (.odd b)

instance {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
    (ρ : CompiledRoles T N W) : DecidablePred (ActsT ρ) := fun x =>
  inferInstanceAs (Decidable (x = ρ.letter .even ∨ ∃ b : Bool, x = ρ.letter (.odd b)))

section CutSlots

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)

open scoped Notation.PΦ_2_strands

/-- **The core of a coordinate of a letter**: its labels, tag, blocks and multiplicity number. -/
def coreT (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) :
    (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K :=
  (((totEquiv PΦ (someL σ') x).symm t).1, fam _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2,
    blkX _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2, multX _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2)

/-- The row index of a coordinate of a letter. -/
def rowT (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) : Fin B :=
  rowI _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2

/-- The column index of a coordinate of a letter. -/
def colT (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) : Fin B :=
  colI _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2

/-- Whether a coordinate of a letter is live. -/
def liveT (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) : Bool :=
  liveI _ _ _ ((totEquiv PΦ (someL σ') x).symm t).2

open scoped Notation.CoreT Notation.RowT_ColT

set_option hygiene false in
local notation "LiveT" => liveT P gg σ' liveI

/-- The core of a total coordinate. -/
theorem coreT_tot (x : Fin T.letters) (u : TotW PΦ (.letter (someL σ' x))) :
    CoreT x (totEquiv PΦ (someL σ') x u) = (u.1, fam _ _ _ u.2, blkX _ _ _ u.2, multX _ _ _ u.2) := by
  show (fun u : TotW PΦ (.letter (someL σ' x)) => (u.1, fam _ _ _ u.2, blkX _ _ _ u.2, multX _ _ _ u.2))
    ((totEquiv PΦ (someL σ') x).symm (totEquiv PΦ (someL σ') x u)) = _
  rw [Equiv.symm_apply_apply]

/-- The row of the total coordinate of `u` is the row of its fibre index. -/
theorem rowT_tot (x : Fin T.letters) (u : TotW PΦ (.letter (someL σ' x))) :
    RowT x (totEquiv PΦ (someL σ') x u) = rowI _ _ _ u.2 := by
  show (fun u : TotW PΦ (.letter (someL σ' x)) => rowI _ _ _ u.2)
    ((totEquiv PΦ (someL σ') x).symm (totEquiv PΦ (someL σ') x u)) = _
  rw [Equiv.symm_apply_apply]

/-- The column of the total coordinate of `u` is the column of its fibre index. -/
theorem colT_tot (x : Fin T.letters) (u : TotW PΦ (.letter (someL σ' x))) :
    ColT x (totEquiv PΦ (someL σ') x u) = colI _ _ _ u.2 := by
  show (fun u : TotW PΦ (.letter (someL σ' x)) => colI _ _ _ u.2)
    ((totEquiv PΦ (someL σ') x).symm (totEquiv PΦ (someL σ') x u)) = _
  rw [Equiv.symm_apply_apply]

/-- The liveness of the total coordinate of `u` is the liveness of its fibre index. -/
theorem liveT_tot (x : Fin T.letters) (u : TotW PΦ (.letter (someL σ' x))) :
    LiveT x (totEquiv PΦ (someL σ') x u) = liveI _ _ _ u.2 := by
  show (fun u : TotW PΦ (.letter (someL σ' x)) => liveI _ _ _ u.2)
    ((totEquiv PΦ (someL σ') x).symm (totEquiv PΦ (someL σ') x u)) = _
  rw [Equiv.symm_apply_apply]

/-- The core of the total coordinate of a fibre index. -/
theorem coreT_totEquiv (x : Fin T.letters) (a b : J₀) (c : R.Idx (.letter (someL σ' x)) a b) :
    CoreT x (totEquiv PΦ (someL σ') x ⟨(a, b), c⟩) = ((a, b), fam _ a b c, blkX _ a b c, multX _ a b c) :=
  coreT_tot P gg σ' fam blkX multX x ⟨(a, b), c⟩

/-- The row of the total coordinate of a fibre index is `rowI a b c`. -/
theorem rowT_totEquiv (x : Fin T.letters) (a b : J₀) (c : R.Idx (.letter (someL σ' x)) a b) :
    RowT x (totEquiv PΦ (someL σ') x ⟨(a, b), c⟩) = rowI _ a b c :=
  rowT_tot P gg σ' rowI x ⟨(a, b), c⟩

/-- The column of the total coordinate of a fibre index is `colI a b c`. -/
theorem colT_totEquiv (x : Fin T.letters) (a b : J₀) (c : R.Idx (.letter (someL σ' x)) a b) :
    ColT x (totEquiv PΦ (someL σ') x ⟨(a, b), c⟩) = colI _ a b c :=
  colT_tot P gg σ' colI x ⟨(a, b), c⟩

/-- The liveness of the total coordinate of a fibre index is `liveI a b c`. -/
theorem liveT_totEquiv (x : Fin T.letters) (a b : J₀) (c : R.Idx (.letter (someL σ' x)) a b) :
    LiveT x (totEquiv PΦ (someL σ') x ⟨(a, b), c⟩) = liveI _ a b c :=
  liveT_tot P gg σ' liveI x ⟨(a, b), c⟩

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)

include hexM in
/-- Every pair of indices occurs on live coordinates beside the core of every live coordinate of a letter carrying
matrix units. -/
theorem cut_hex2 (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (r q : Fin B)
    (hl : LiveT x t = true) : ∃ t', LiveT x t' = true ∧ CoreT x t' = CoreT x t ∧ RowT x t' = r ∧ ColT x t' = q := by
  obtain ⟨c', h0, h1, h2, h3, h4, h5⟩ := hexM x h _ _ ((totEquiv PΦ (someL σ') x).symm t).2 r q hl
  refine ⟨totEquiv PΦ (someL σ') x ⟨((totEquiv PΦ (someL σ') x).symm t).1, c'⟩, ?_, ?_, ?_, ?_⟩
  · rw [liveT_tot]
    exact h0
  · rw [coreT_tot]
    exact Prod.ext rfl (Prod.ext h1 (Prod.ext h2 h3))
  · rw [rowT_tot]
    exact h4
  · rw [colT_tot]
    exact h5

include hinjA hinjX in
/-- The core and the two indices determine a coordinate of a letter carrying matrix units. -/
theorem cut_hinj3 (x : Fin T.letters) (h : ActsT ρ x) (t t' : Fin (pdim PΦ (someL σ') x))
    (hc : CoreT x t = CoreT x t') (hr : RowT x t = RowT x t') (hq : ColT x t = ColT x t') : t = t' := by
  have key : ∀ u u' : TotW PΦ (.letter (someL σ' x)), u.1 = u'.1 → fam _ _ _ u.2 = fam _ _ _ u'.2 →
      blkX _ _ _ u.2 = blkX _ _ _ u'.2 → multX _ _ _ u.2 = multX _ _ _ u'.2 → rowI _ _ _ u.2 = rowI _ _ _ u'.2 →
      colI _ _ _ u.2 = colI _ _ _ u'.2 → u = u' := by
    rintro ⟨ab, c⟩ ⟨ab', c'⟩ hab h1 h2 h3 h4 h5
    obtain rfl : ab = ab' := hab
    rcases h with rfl | ⟨b, rfl⟩
    · obtain rfl := hinjA ab.1 ab.2 c c' h1 h4 h5
      rfl
    · obtain rfl := hinjX b ab.1 ab.2 c c' h2 h4 h5 h3
      rfl
  simp only [coreT, Prod.mk.injEq] at hc
  exact (totEquiv PΦ (someL σ') x).symm.injective (key _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hr hq)

set_option hygiene false in
local notation "Hex2" => cut_hex2 ρ P gg σ' fam rowI colI blkX multX liveI hexM

set_option hygiene false in
local notation "Hinj3" => cut_hinj3 ρ P gg σ' fam rowI colI blkX multX hinjA hinjX

/-- **The slot of the row index of a coordinate at the cut**, keeping its core and its column index; its block is the
left block of the coordinate, and it moves the live coordinates. -/
def cutRow (x : Fin T.letters) (h : ActsT ρ x) : IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B :=
  IdxShift.rowSlot (LiveT x) (CoreT x) (RowT x) (ColT x) (fun p => p.2.2.1.1) (fun t r q hl => Hex2 x h t r q hl)
    (fun t t' _ _ => Hinj3 x h t t')

/-- **The slot of the column index of a coordinate at the cut**, keeping its core and its row index; its block is the
right block of the coordinate, and it moves the live coordinates. -/
def cutCol (x : Fin T.letters) (h : ActsT ρ x) : IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B :=
  IdxShift.colSlot (LiveT x) (CoreT x) (RowT x) (ColT x) (fun p => p.2.2.1.2) (fun t r q hl => Hex2 x h t r q hl)
    (fun t t' _ _ => Hinj3 x h t t')

open scoped Notation.CutRow Notation.CutCol

/-- Setting the row slot does not change the core. -/
theorem cutRow_core_set (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (r : Fin B) :
    CoreT x ((CutRow x h).set t r) = CoreT x t :=
  IdxShift.rowSlot_core_set (LiveT x) (CoreT x) (RowT x) (ColT x) _ _ _ t r

/-- Setting the row slot does not change the column. -/
theorem cutRow_col_set (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (r : Fin B) :
    ColT x ((CutRow x h).set t r) = ColT x t :=
  IdxShift.rowSlot_idxC_set (LiveT x) (CoreT x) (RowT x) (ColT x) _ _ _ t r

/-- Setting the column slot does not change the core. -/
theorem cutCol_core_set (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (q : Fin B) :
    CoreT x ((CutCol x h).set t q) = CoreT x t :=
  IdxShift.colSlot_core_set (LiveT x) (CoreT x) (RowT x) (ColT x) _ _ _ t q

/-- Setting the column slot does not change the row. -/
theorem cutCol_row_set (x : Fin T.letters) (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (q : Fin B) :
    RowT x ((CutCol x h).set t q) = RowT x t :=
  IdxShift.colSlot_idxR_set (LiveT x) (CoreT x) (RowT x) (ColT x) _ _ _ t q

/-- **The slots of the row and of the column index of a letter are independent.** -/
theorem cut_indep (x : Fin T.letters) (h h' : ActsT ρ x) : IdxShift.Indep (CutRow x h) (CutCol x h') :=
  IdxShift.rowSlot_colSlot_indep (LiveT x) (CoreT x) (RowT x) (ColT x) _ _ _ _

/-- The row slot is live exactly at the live coordinates. -/
theorem cutRow_live (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutRow x h).live o = LiveT x o :=
  rfl

/-- The column slot is live exactly at the live coordinates. -/
theorem cutCol_live (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutCol x h).live o = LiveT x o :=
  rfl

/-- The block of the row slot at `o` is the row block recorded in the core of `o`. -/
theorem cutRow_blk (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutRow x h).blk o = (CoreT x o).2.2.1.1 :=
  rfl

/-- The index of the row slot at `o` is the row of `o`. -/
theorem cutRow_idx (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutRow x h).idx o = RowT x o :=
  rfl

/-- The block of the column slot at `o` is the column block recorded in the core of `o`. -/
theorem cutCol_blk (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutCol x h).blk o = (CoreT x o).2.2.1.2 :=
  rfl

/-- The index of the column slot at `o` is the column of `o`. -/
theorem cutCol_idx (x : Fin T.letters) (h : ActsT ρ x) (o : Fin (pdim PΦ (someL σ') x)) :
    (CutCol x h).idx o = ColT x o :=
  rfl

/-- A coordinate is a move of a live coordinate by the row slot exactly when it is live with the core and the column
index of the other and the target row index. -/
theorem cutRow_eq_set_iff (x : Fin T.letters) (h : ActsT ρ x) (o o' : Fin (pdim PΦ (someL σ') x)) (r : Fin B)
    (hl : LiveT x o = true) :
    o' = (CutRow x h).set o r ↔
      LiveT x o' = true ∧ (CoreT x o' = CoreT x o ∧ ColT x o' = ColT x o) ∧ RowT x o' = r := by
  unfold cutRow IdxShift.rowSlot
  rw [IdxShift.ofRest_eq_set_iff _ _ _ _ _ _ _ _ _ hl, Prod.mk.injEq]

/-- A coordinate is a move of a live coordinate by the column slot exactly when it is live with the core and the row
index of the other and the target column index. -/
theorem cutCol_eq_set_iff (x : Fin T.letters) (h : ActsT ρ x) (o o' : Fin (pdim PΦ (someL σ') x)) (q : Fin B)
    (hl : LiveT x o = true) :
    o' = (CutCol x h).set o q ↔
      LiveT x o' = true ∧ (CoreT x o' = CoreT x o ∧ RowT x o' = RowT x o) ∧ ColT x o' = q := by
  unfold cutCol IdxShift.colSlot
  rw [IdxShift.ofRest_eq_set_iff _ _ _ _ _ _ _ _ _ hl, Prod.mk.injEq]

/-- The units of the letters at a letter carrying matrix units are the units of its slot. -/
theorem letterOps_acts (S : ∀ x, ActsT ρ x → IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B) (i : Blk) (r s : Fin B)
    (x : Fin T.letters) (h : ActsT ρ x) : letterOps (ActsT ρ) S i r s x = (S x h).op i r s := by
  show (if h' : ActsT ρ x then (S x h').op i r s else 1) = _
  exact dite_eq_left h

/-- A nonzero entry of a matrix unit of a slot is a move of a live coordinate by the slot. -/
theorem IdxShift.eq_set_of_op_ne_zero {O : Type} [DecidableEq O] (S : IdxShift O Blk B) {i : Blk} {r s : Fin B}
    {o' o : O} (h : S.op i r s o' o ≠ 0) : S.live o = true ∧ S.blk o = i ∧ S.idx o = s ∧ o' = S.set o r := by
  by_contra hc
  exact h (by simp only [IdxShift.op, Matrix.of_apply]; exact ite_eq_right hc)

/-- **The matrix units of the row slot, read through the letter columns**, are the indicators of the moves of the row
index of live coordinates keeping the core and the column index. -/
theorem colBlocks_cutRow (x : Fin T.letters) (h : ActsT ρ x) (i : Blk) (r s : Fin B) (a b : J₀)
    (c' c : R.Idx (.letter (someL σ' x)) a b) :
    colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow i r s) x a b c' c =
      if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧ liveI _ a b c' = true ∧
        fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧ multX _ a b c' = multX _ a b c ∧
        colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0 := by
  show ((letterCol PΦ (someL σ') x a b)ᴴ * letterOps (ActsT ρ) CutRow i r s x * letterCol PΦ (someL σ') x a b) c' c = _
  rw [letterCol_conj_apply, letterOps_acts ρ P gg σ' _ i r s x h]
  simp only [IdxShift.op, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [cutRow_live, cutRow_blk, cutRow_idx, liveT_totEquiv, coreT_totEquiv, rowT_totEquiv]
  constructor
  · rintro ⟨hl, hb, hs, he⟩
    obtain ⟨hl', ⟨hc, hq⟩, hr⟩ := (cutRow_eq_set_iff ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h _ _
      r (by rw [liveT_totEquiv]; exact hl)).mp he
    rw [liveT_totEquiv] at hl'
    rw [coreT_totEquiv, coreT_totEquiv] at hc
    rw [colT_totEquiv, colT_totEquiv] at hq
    rw [rowT_totEquiv] at hr
    simp only [Prod.mk.injEq, true_and] at hc
    exact ⟨hl, hb, hs, hl', hc.1, hc.2.1, hc.2.2, hq, hr⟩
  · rintro ⟨hl, hb, hs, hl', h1, h2, h3, hq, hr⟩
    refine ⟨hl, hb, hs, ?_⟩
    refine (cutRow_eq_set_iff ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h _ _ r
      (by rw [liveT_totEquiv]; exact hl)).mpr ⟨by rw [liveT_totEquiv]; exact hl', ⟨?_, ?_⟩, ?_⟩
    · rw [coreT_totEquiv, coreT_totEquiv, h1, h2, h3]
    · rw [colT_totEquiv, colT_totEquiv, hq]
    · rw [rowT_totEquiv, hr]

/-- **The matrix units of the column slot, read through the letter columns**, are the indicators of the moves of the
column index of live coordinates keeping the core and the row index. -/
theorem colBlocks_cutCol (x : Fin T.letters) (h : ActsT ρ x) (i : Blk) (r s : Fin B) (a b : J₀)
    (c' c : R.Idx (.letter (someL σ' x)) a b) :
    colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol i r s) x a b c' c =
      if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = s ∧ liveI _ a b c' = true ∧
        fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧ multX _ a b c' = multX _ a b c ∧
        rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = r then 1 else 0 := by
  show ((letterCol PΦ (someL σ') x a b)ᴴ * letterOps (ActsT ρ) CutCol i r s x * letterCol PΦ (someL σ') x a b) c' c = _
  rw [letterCol_conj_apply, letterOps_acts ρ P gg σ' _ i r s x h]
  simp only [IdxShift.op, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [cutCol_live, cutCol_blk, cutCol_idx, liveT_totEquiv, coreT_totEquiv, colT_totEquiv]
  constructor
  · rintro ⟨hl, hb, hs, he⟩
    obtain ⟨hl', ⟨hc, hq⟩, hr⟩ := (cutCol_eq_set_iff ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h _ _
      r (by rw [liveT_totEquiv]; exact hl)).mp he
    rw [liveT_totEquiv] at hl'
    rw [coreT_totEquiv, coreT_totEquiv] at hc
    rw [rowT_totEquiv, rowT_totEquiv] at hq
    rw [colT_totEquiv] at hr
    simp only [Prod.mk.injEq, true_and] at hc
    exact ⟨hl, hb, hs, hl', hc.1, hc.2.1, hc.2.2, hq, hr⟩
  · rintro ⟨hl, hb, hs, hl', h1, h2, h3, hq, hr⟩
    refine ⟨hl, hb, hs, ?_⟩
    refine (cutCol_eq_set_iff ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h _ _ r
      (by rw [liveT_totEquiv]; exact hl)).mpr ⟨by rw [liveT_totEquiv]; exact hl', ⟨?_, ?_⟩, ?_⟩
    · rw [coreT_totEquiv, coreT_totEquiv, h1, h2, h3]
    · rw [rowT_totEquiv, rowT_totEquiv, hq]
    · rw [colT_totEquiv, hr]

/-- **The matrix units of the row slots keep the labels.** -/
theorem labels_cutRow (i : Blk) (r s : Fin B) (x : Fin T.letters) (t t' : Fin (pdim PΦ (someL σ') x))
    (hne : letterOps (ActsT ρ) CutRow i r s x t t' ≠ 0) :
    coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' := by
  unfold letterOps at hne
  split_ifs at hne with h
  · obtain ⟨-, -, -, rfl⟩ := IdxShift.eq_set_of_op_ne_zero _ hne
    exact congrArg Prod.fst (cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h t' r)
  · by_contra hc
    exact hne (Matrix.one_apply_ne fun e => hc (e ▸ rfl))

/-- **The matrix units of the column slots keep the labels.** -/
theorem labels_cutCol (i : Blk) (r s : Fin B) (x : Fin T.letters) (t t' : Fin (pdim PΦ (someL σ') x))
    (hne : letterOps (ActsT ρ) CutCol i r s x t t' ≠ 0) :
    coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' := by
  unfold letterOps at hne
  split_ifs at hne with h
  · obtain ⟨-, -, -, rfl⟩ := IdxShift.eq_set_of_op_ne_zero _ hne
    exact congrArg Prod.fst (cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h t' r)
  · by_contra hc
    exact hne (Matrix.one_apply_ne fun e => hc (e ▸ rfl))

/-- A matrix unit of a slot keeping a function of the coordinates commutes with the diagonal operator of the
function. -/
theorem IdxShift.op_comm_diagonal {O : Type} [Fintype O] [DecidableEq O] {Cr : Type} (S : IdxShift O Blk B)
    (core : O → Cr) (hS : ∀ o r, core (S.set o r) = core o) (f : Cr → ℂ) (i : Blk) (r s : Fin B) :
    S.op i r s * Matrix.diagonal (fun o => f (core o)) = Matrix.diagonal (fun o => f (core o)) * S.op i r s := by
  ext o' o
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : S.op i r s o' o = 0
  · rw [h, zero_mul, mul_zero]
  · obtain ⟨-, -, -, rfl⟩ := IdxShift.eq_set_of_op_ne_zero S h
    rw [hS, mul_comm]

/-- **The units of the row slots commute with the diagonal operators of functions of the core.** -/
theorem cutRow_comm_diag (i : Blk) (r s : Fin B) (x : Fin T.letters)
    (f : (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K → ℂ) :
    letterOps (ActsT ρ) CutRow i r s x * Matrix.diagonal (fun t => f (CoreT x t)) =
      Matrix.diagonal (fun t => f (CoreT x t)) * letterOps (ActsT ρ) CutRow i r s x := by
  unfold letterOps
  split_ifs with h
  · exact IdxShift.op_comm_diagonal _ (CoreT x)
      (cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h) f i r s
  · rw [Matrix.one_mul, Matrix.mul_one]

/-- **The units of the column slots commute with the diagonal operators of functions of the core.** -/
theorem cutCol_comm_diag (i : Blk) (r s : Fin B) (x : Fin T.letters)
    (f : (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K → ℂ) :
    letterOps (ActsT ρ) CutCol i r s x * Matrix.diagonal (fun t => f (CoreT x t)) =
      Matrix.diagonal (fun t => f (CoreT x t)) * letterOps (ActsT ρ) CutCol i r s x := by
  unfold letterOps
  split_ifs with h
  · exact IdxShift.op_comm_diagonal _ (CoreT x)
      (cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h) f i r s
  · rw [Matrix.one_mul, Matrix.mul_one]

open scoped Notation.MTup

/-- The first strand of a coordinate of `A` at the cut: its left label, tag and row index. -/
theorem tupT_cutA_zero (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val = 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j = encA _ ((CoreT _ t).1.1, (CoreT _ t).2.1, RowT _ t) :=
  cutTupM_even_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ _ j hj

/-- The second strand of a coordinate of `A` at the cut: its right label, partner tag and column index. -/
theorem tupT_cutA_one (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val ≠ 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j =
      encA _ ((CoreT _ t).1.2, ιA _ (CoreT _ t).2.1, ColT _ t) :=
  cutTupM_even_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ _ j hj

/-- The row strand of a coordinate of a typed `X` at the cut: its left label, row block and row index. -/
theorem tupT_cutX_row (b : Bool) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j =
      encE ((CoreT _ t).1.1, (CoreT _ t).2.2.1.1, RowT _ t) :=
  cutTupM_odd_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ _ j hj

/-- The column strand of a coordinate of a typed `X` at the cut: its right label, column block and column index. -/
theorem tupT_cutX_col (b : Bool) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 3) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j =
      encE ((CoreT _ t).1.2, (CoreT _ t).2.2.1.2, ColT _ t) :=
  cutTupM_odd_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ _ j hj

/-- The multiplicity strand of a coordinate of a typed `X` at the cut: its labels and blocks in the order of the upward
`X` and its multiplicity number. -/
theorem tupT_cutX_mult (b : Bool) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = multIdx b) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j =
      encX ((if b then (CoreT _ t).1.2 else (CoreT _ t).1.1), (if b then (CoreT _ t).1.1 else (CoreT _ t).1.2),
        (if b then (CoreT _ t).2.2.1.swap else (CoreT _ t).2.2.1), (CoreT _ t).2.2.2) :=
  cutTupM_odd_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ _ j hj

/-- The unit strand of a coordinate of a typed `X` at the cut is zero. -/
theorem tupT_cutX_unit (b : Bool) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (h0 : j.val ≠ 0) (h3 : j.val ≠ 3) (hm : j.val ≠ multIdx b) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j = 0 :=
  cutTupM_odd_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ _ j h0 h3 hm

/-- The strands of a typed `X` off its row and column strands are functions of the core. -/
theorem tupT_cutX_core (b : Bool) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (hc : CoreT _ t = CoreT _ t') (j : Fin (sOf ρ (ρ.letter (.odd b)))) (h0 : j.val ≠ 0) (h3 : j.val ≠ 3) :
    tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j =
      tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t' j := by
  by_cases hm : j.val = multIdx b
  · rw [tupT_cutX_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j hm,
      tupT_cutX_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t' j hm, hc]
  · rw [tupT_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j h0 h3 hm,
      tupT_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t' j h0 h3 hm]

/-- **The row slot of `A` keeps its second strand.** -/
theorem slotKeeps_rowA (h : ActsT ρ (ρ.letter .even)) :
    SlotKeeps MTup (ρ.letter .even) (CutRow _ h) ⟨0, by rw [sOf_even]; omega⟩ := by
  intro t r j' hj'
  have hj : j'.val ≠ 0 := fun e => hj' (Fin.ext e)
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ j' hj,
    tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ j' hj,
    cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r,
    cutRow_col_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r]

/-- **The column slot of `A` keeps its first strand.** -/
theorem slotKeeps_colA (h : ActsT ρ (ρ.letter .even)) :
    SlotKeeps MTup (ρ.letter .even) (CutCol _ h) ⟨1, by rw [sOf_even]; omega⟩ := by
  intro t r j' hj'
  have hj : j'.val = 0 := by
    have hlt : j'.val < 2 := lt_of_lt_of_eq j'.isLt (sOf_even ρ)
    have hne : j'.val ≠ 1 := fun e => hj' (Fin.ext e)
    omega
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ j' hj,
    tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ j' hj,
    cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r,
    cutCol_row_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r]

/-- **The row slot of a typed `X` keeps its other strands.** -/
theorem slotKeeps_rowX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) :
    SlotKeeps MTup (ρ.letter (.odd b)) (CutRow _ h) ⟨0, by rw [sOf_odd]; omega⟩ := by
  intro t r j' hj'
  have hj : j'.val ≠ 0 := fun e => hj' (Fin.ext e)
  by_cases h3 : j'.val = 3
  · rw [tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ j' h3,
      tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ j' h3,
      cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r,
      cutRow_col_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r]
  · exact tupT_cutX_core ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _
      (cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r) j' hj h3

/-- **The column slot of a typed `X` keeps its other strands.** -/
theorem slotKeeps_colX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) :
    SlotKeeps MTup (ρ.letter (.odd b)) (CutCol _ h) ⟨3, by rw [sOf_odd]; omega⟩ := by
  intro t r j' hj'
  have h3 : j'.val ≠ 3 := fun e => hj' (Fin.ext e)
  by_cases h0 : j'.val = 0
  · rw [tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ j' h0,
      tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ j' h0,
      cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r,
      cutCol_row_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r]
  · exact tupT_cutX_core ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _
      (cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ h t r) j' h0 h3

/-- **The row index fixes the first strand of `A` on live coordinates with a fixed left label and tag.** -/
theorem idxStrand_rowA (h : ActsT ρ (ρ.letter .even)) (Q : Fin (pdim PΦ (someL σ') (ρ.letter .even)) → Prop)
    (l₀ : J₀) (g₀ : Gy (someL σ' (ρ.letter .even))) (hQ : ∀ t, Q t → (CoreT _ t).1.1 = l₀ ∧ (CoreT _ t).2.1 = g₀)
    (hQl : ∀ t, Q t → LiveT _ t = true) :
    IdxStrand MTup (ρ.letter .even) (CutRow _ h) ⟨0, by rw [sOf_even]; omega⟩ Q := by
  refine ⟨hQl, ?_⟩
  intro t t' ht ht' hix
  have hix' : RowT _ t = RowT _ t' := hix
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ rfl,
    tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ rfl, (hQ t ht).1, (hQ t ht).2,
    (hQ t' ht').1, (hQ t' ht').2, hix']

/-- **The column index fixes the second strand of `A` on live coordinates with a fixed right label and tag.** -/
theorem idxStrand_colA (h : ActsT ρ (ρ.letter .even)) (Q : Fin (pdim PΦ (someL σ') (ρ.letter .even)) → Prop)
    (l₁ : J₀) (g₀ : Gy (someL σ' (ρ.letter .even))) (hQ : ∀ t, Q t → (CoreT _ t).1.2 = l₁ ∧ (CoreT _ t).2.1 = g₀)
    (hQl : ∀ t, Q t → LiveT _ t = true) :
    IdxStrand MTup (ρ.letter .even) (CutCol _ h) ⟨1, by rw [sOf_even]; omega⟩ Q := by
  refine ⟨hQl, ?_⟩
  intro t t' ht ht' hix
  have hix' : ColT _ t = ColT _ t' := hix
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ one_ne_zero,
    tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ one_ne_zero, (hQ t ht).1,
    (hQ t ht).2, (hQ t' ht').1, (hQ t' ht').2, hix']

/-- **The row index fixes the row strand of a typed `X` on live coordinates with a fixed left label and row
block.** -/
theorem idxStrand_rowX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b)))
    (Q : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))) → Prop) (l₀ : J₀) (i₀ : Blk)
    (hQ : ∀ t, Q t → (CoreT _ t).1.1 = l₀ ∧ (CoreT _ t).2.2.1.1 = i₀)
    (hQl : ∀ t, Q t → LiveT _ t = true) :
    IdxStrand MTup (ρ.letter (.odd b)) (CutRow _ h) ⟨0, by rw [sOf_odd]; omega⟩ Q := by
  refine ⟨hQl, ?_⟩
  intro t t' ht ht' hix
  have hix' : RowT _ t = RowT _ t' := hix
  rw [tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ rfl,
    tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ rfl, (hQ t ht).1, (hQ t ht).2,
    (hQ t' ht').1, (hQ t' ht').2, hix']

/-- **The column index fixes the column strand of a typed `X` on live coordinates with a fixed right label and
column block.** -/
theorem idxStrand_colX (b : Bool) (h : ActsT ρ (ρ.letter (.odd b)))
    (Q : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))) → Prop) (l₁ : J₀) (i₁ : Blk)
    (hQ : ∀ t, Q t → (CoreT _ t).1.2 = l₁ ∧ (CoreT _ t).2.2.1.2 = i₁)
    (hQl : ∀ t, Q t → LiveT _ t = true) :
    IdxStrand MTup (ρ.letter (.odd b)) (CutCol _ h) ⟨3, by rw [sOf_odd]; omega⟩ Q := by
  refine ⟨hQl, ?_⟩
  intro t t' ht ht' hix
  have hix' : ColT _ t = ColT _ t' := hix
  rw [tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ rfl,
    tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b _ _ rfl, (hQ t ht).1, (hQ t ht).2,
    (hQ t' ht').1, (hQ t' ht').2, hix']

include hinjA hinjX in
/-- **The tuple at the cut fixes the coordinate on a set of coordinates with fixed labels.** -/
theorem tupInj_cut (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) (x : Fin T.letters)
    (Q : Fin (pdim PΦ (someL σ') x) → Prop) (L₀ : J₀ × J₀) (hQ : ∀ t, Q t → coordLabels PΦ (someL σ') x t = L₀) :
    TupInj MTup x Q := by
  intro t t' ht ht' htup
  have key : ∀ u u' : TotW PΦ (.letter (someL σ' x)), u.1 = u'.1 → MTup x _ _ u.2 = MTup x _ _ u'.2 → u = u' := by
    rintro ⟨ab, i⟩ ⟨ab', i'⟩ hab htu
    obtain rfl : ab = ab' := hab
    obtain rfl := cutTupM_inj_tup ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX x ab.1 ab.2 i i' htu
    rfl
  exact (totEquiv PΦ (someL σ') x).symm.injective (key _ _ ((hQ t ht).trans (hQ t' ht').symm) htup)

end CutSlots

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
