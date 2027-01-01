module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The frames at the cut with matrix indices

See Lemma 17.27. The blocks of the neutral algebra have one size `B`; a coordinate
of `A` is a tag with a row index and a column index, a coordinate of a typed `X` a pair of blocks with a row index, a
column index and a multiplicity number (`rowI`, `colI`, `blkX`, `multX`). The frames at the cut put a coordinate on an
index tuple that its cup partner carries with the strands reversed (`cutTupM`): a line on the zero tuple; `A` on its
left label, its tag and its row index on the first strand and its right label, the partner tag and its column index on
the second; a typed `X` on its left label, row block and row index on the row strand, its right label, column block
and column index on the column strand, its labels and blocks in the order of the upward `X` with its multiplicity
number on the multiplicity strand, zero on the unit strand; any other letter on its tuple of the gauge. Each matrix
index thus sits on one strand, with its block (`CutXSlot`), so a matrix unit moves one strand of a coordinate, and on
the projector of a tag the strand of an index is fixed by the index. These are graded frames on supports with the
grades of the gauge (`cutFrM`): the coordinates carry their tags in them (`cut_tag_coords_m`), the grade and the tuple of
a coordinate determine it at its labels (`cutM_htotL`), the supports are dual under the reversal of the strands when
every coordinate has a cup partner with the two indices exchanged (`cutM_hspDual`), and the pure cups have their form
when the cup of every letter is the matching of the cup partners (`cutM_pureCupForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- The multiplicity strand of a typed `X` is not its row strand. -/
theorem multIdx_ne_zero (b : Bool) : multIdx b ≠ 0 := by
  unfold multIdx
  split <;> omega

/-- The multiplicity strand of a typed `X` is not its column strand. -/
theorem multIdx_ne_three (b : Bool) : multIdx b ≠ 3 := by
  unfold multIdx
  split <;> omega

/-- **The slot of a matrix index of a typed `X` at the cut**: a label, the block of the index and the index. -/
abbrev CutXSlot (J₀ Blk : Type) (B : ℕ) : Type := J₀ × Blk × Fin B

section CutM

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
  {B K : ℕ} {Blk : Type}
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

/-- **The index tuple of a coordinate at the cut with matrix indices**: the zero tuple on a line; on `A` its left label,
tag and row index on the first strand and its right label, partner tag and column index on the second; on a typed `X`
its left label, row block and row index on the row strand, its right label, column block and column index on the
column strand, its labels and blocks in the order of the upward `X` with its multiplicity number on the multiplicity
strand and zero on the unit strand; on any other letter its tuple of the gauge. -/
def cutTupM (x : Fin T.letters) (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (j : Fin (sOf ρ x)) : Fin n :=
  match letterOf ρ x with
  | some (.line _ _) => 0
  | some .even => if j.val = 0 then encA x (l, fam _ l l' i, rowI _ l l' i)
      else encA x (l', ιA _ (fam _ l l' i), colI _ l l' i)
  | some (.odd b) =>
      if j.val = 0 then encE (l, (blkX _ l l' i).1, rowI _ l l' i)
      else if j.val = 3 then encE (l', (blkX _ l l' i).2, colI _ l l' i)
      else if j.val = multIdx b then
        encX ((if b then l' else l), (if b then l else l'), (if b then (blkX _ l l' i).swap else blkX _ l l' i),
          multX _ l l' i)
      else 0
  | none => enc x (l, l', fam _ l l' i, mult _ l l' i)

open scoped Notation.MTup

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The first strand of a coordinate of `A` at the cut: its left label, its tag and its row index. -/
theorem cutTupM_even_zero (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter .even))) l l')
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val = 0) :
    MTup (ρ.letter .even) l l' i j =
      encA _ (l, fam _ l l' i, rowI _ l l' i) := by
  simp only [cutTupM, letterOf_letter, hj, ↓reduceIte]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The second strand of a coordinate of `A` at the cut: its right label, its partner tag and its column index. -/
theorem cutTupM_even_one (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter .even))) l l')
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) :
    MTup (ρ.letter .even) l l' i j =
      encA _ (l', ιA _ (fam _ l l' i), colI _ l l' i) := by
  simp only [cutTupM, letterOf_letter, hj, ↓reduceIte]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The row strand of a coordinate of a typed `X` at the cut: its left label, its row block and its row index. -/
theorem cutTupM_odd_row (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = 0) :
    MTup (ρ.letter (.odd b)) l l' i j =
      encE (l, (blkX _ l l' i).1, rowI _ l l' i) := by
  simp only [cutTupM, letterOf_letter, hj, ↓reduceIte]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The column strand of a coordinate of a typed `X` at the cut: its right label, its column block and its column
index. -/
theorem cutTupM_odd_col (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = 3) :
    MTup (ρ.letter (.odd b)) l l' i j =
      encE (l', (blkX _ l l' i).2, colI _ l l' i) := by
  simp [cutTupM, letterOf_letter, hj]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The multiplicity strand of a coordinate of a typed `X` at the cut: its labels and blocks in the order of the upward
`X` and its multiplicity number. -/
theorem cutTupM_odd_mult (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = multIdx b) :
    MTup (ρ.letter (.odd b)) l l' i j =
      encX ((if b then l' else l), (if b then l else l'), (if b then (blkX _ l l' i).swap else blkX _ l l' i),
        multX _ l l' i) := by
  simp only [cutTupM, letterOf_letter, hj, multIdx_ne_zero, multIdx_ne_three, ↓reduceIte]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The unit strand of a coordinate of a typed `X` at the cut is zero. -/
theorem cutTupM_odd_unit (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (h0 : j.val ≠ 0) (h3 : j.val ≠ 3) (hm : j.val ≠ multIdx b) :
    MTup (ρ.letter (.odd b)) l l' i j = 0 := by
  simp only [cutTupM, letterOf_letter, h0, h3, hm, ↓reduceIte]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- **The lines sit on the zero tuple at the cut with matrix indices.** -/
theorem cutM_lineTup (ℓ : LineLetter N)
    (s : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
    (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    tupT (P.gauge gg).fibre (someL σ') (sOf ρ)
      (cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA) _ s j = 0 := by
  simp only [tupT, cutTupM, letterOf_letter, CompiledLetter.ofLine]

omit [DecidableEq G] in
/-- **The tuple of a coordinate at the cut with matrix indices determines it at its labels**: on `A` through its tag,
row index and column index (`hinjA`); on a typed `X` through its blocks, row index, column index and multiplicity
number (`hinjX`); on a line by its labels; elsewhere through the gauge. -/
theorem cutTupM_inj_tup (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
      rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
    (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
      blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
      multX _ l l' i = multX _ l l' j → i = j)
    (x : Fin T.letters) (l l' : J₀) (i j : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (ht : cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA x l l' i =
      cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA x l l' j) : i = j := by
  rcases h : letterOf ρ x with _ | y
  · have e := congrFun ht ⟨0, sOf_pos ρ x⟩
    simp only [cutTupM, h] at e
    have e' := (enc x).injective e
    simp only [Prod.mk.injEq, true_and] at e'
    exact H.mult _ l l' i j e'.1 e'.2
  · cases y with
    | line r b =>
      obtain rfl := letterOf_eq_some ρ h
      have hc : Fintype.card ((P.gauge gg).fibre.Idx
          (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine (r, b))))) l l') ≤ 1 := by
        rw [H.lines (r, b)]
        split <;> omega
      exact (Fintype.card_le_one_iff_subsingleton.mp hc).elim i j
    | even =>
      obtain rfl := letterOf_eq_some ρ h
      have h1 : 1 < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
      have e0 := congrFun ht ⟨0, sOf_pos ρ _⟩
      have e1 := congrFun ht ⟨1, h1⟩
      rw [cutTupM_even_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l l' i ⟨0, sOf_pos ρ _⟩ rfl,
        cutTupM_even_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l l' j ⟨0, sOf_pos ρ _⟩ rfl]
        at e0
      rw [cutTupM_even_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l l' i ⟨1, h1⟩ one_ne_zero,
        cutTupM_even_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l l' j ⟨1, h1⟩ one_ne_zero]
        at e1
      have e0' := (encA _).injective e0
      have e1' := (encA _).injective e1
      simp only [Prod.mk.injEq, true_and] at e0' e1'
      exact hinjA l l' i j e0'.1 e0'.2 e1'.2
    | odd b =>
      obtain rfl := letterOf_eq_some ρ h
      have h3 : 3 < sOf ρ (ρ.letter (.odd b)) := by rw [sOf_odd]; omega
      have hb : multIdx b < sOf ρ (ρ.letter (.odd b)) := by
        rw [sOf_odd]
        unfold multIdx
        split <;> omega
      have e0 := congrFun ht ⟨0, sOf_pos ρ _⟩
      have e3 := congrFun ht ⟨3, h3⟩
      have em := congrFun ht ⟨multIdx b, hb⟩
      rw [cutTupM_odd_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' i ⟨0, sOf_pos ρ _⟩ rfl,
        cutTupM_odd_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' j ⟨0, sOf_pos ρ _⟩ rfl]
        at e0
      rw [cutTupM_odd_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' i ⟨3, h3⟩ rfl,
        cutTupM_odd_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' j ⟨3, h3⟩ rfl] at e3
      rw [cutTupM_odd_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' i ⟨multIdx b, hb⟩ rfl,
        cutTupM_odd_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b l l' j ⟨multIdx b, hb⟩ rfl]
        at em
      have e0' := encE.injective e0
      have e3' := encE.injective e3
      have em' := encX.injective em
      simp only [Prod.mk.injEq, true_and] at e0' e3' em'
      have hblk : blkX _ l l' i = blkX _ l l' j := by
        have e := em'.1
        cases b
        · exact e
        · exact Prod.swap_injective e
      exact hinjX b l l' i j hblk e0'.2 e3'.2 em'.2

omit [DecidableEq G] in
/-- **The grade and the tuple of a coordinate at the cut with matrix indices determine it at its labels**
(`cutTupM_inj_tup`). -/
theorem cutTupM_inj (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
      rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
    (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
      blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
      multX _ l l' i = multX _ l l' j → i = j)
    (x : Fin T.letters) (l l' : J₀) (i j : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (_ : gaugeGr ρ trXL P gg σ' grOf fam x l l' i = gaugeGr ρ trXL P gg σ' grOf fam x l l' j)
    (ht : cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA x l l' i =
      cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA x l l' j) : i = j :=
  cutTupM_inj_tup ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA
    H hinjA hinjX x l l' i j ht

/-- **The frames at the cut with matrix indices**: every coordinate on its tuple (`cutTupM`), graded by `gaugeGr`. -/
def cutFrM (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
      rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
    (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
      blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
      multX _ l l' i = multX _ l l' j → i = j) :
    GradedFramesOn (P.gauge gg).fibre (someL σ') G n (sOf ρ) :=
  tupleFramesOn (P.gauge gg).fibre (someL σ') (sOf ρ) (gaugeGr ρ trXL P gg σ' grOf fam)
    (cutTupM ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA)
    (cutTupM_inj ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA
      H hinjA hinjX)
    (gaugeFr ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc H).det (sOf_pos ρ)

variable (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)

set_option hygiene false in
local notation "MFr" =>
  (cutFrM ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA H hinjA
    hinjX)

/-- **The coordinates carry their tags in the frames at the cut with matrix indices** (`gaugeTagCoords`). -/
theorem cut_tag_coords_m
    (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
      (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).2 =
        tagTr v • (coordLabels (P.gauge gg).fibre (someL σ') (ρ.letter (.odd b)) s).1) :
    TagCoords ρ tagTr trXL MFr MTup (gaugePt ρ P gg σ' fam tagIx ptX) := by
  have TC := gaugeTagCoords ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc ptX H hptX
  exact { diag := TC.diag, grade := TC.grade, gradeX := TC.gradeX, shift := TC.shift, lineGrade := TC.lineGrade }

/-- **The frames at the cut with matrix indices are on the index tuples of the coordinates.** -/
theorem cutFrM_B : (MFr).B = tupleB (P.gauge gg).fibre (someL σ') (sOf ρ) MTup :=
  rfl

/-- **The grade and the index tuple of a coordinate of a total fibre determine it at its labels** in the frames at the
cut with matrix indices. -/
theorem cutM_htotL (x : Fin T.letters) (t t' : Fin (pdim (P.gauge gg).fibre (someL σ') x))
    (hl : coordLabels (P.gauge gg).fibre (someL σ') x t = coordLabels (P.gauge gg).fibre (someL σ') x t')
    (hg : grT (P.gauge gg).fibre (someL σ') (MFr).gr x t = grT (P.gauge gg).fibre (someL σ') (MFr).gr x t')
    (ht : tupT (P.gauge gg).fibre (someL σ') (sOf ρ) MTup x t = tupT (P.gauge gg).fibre (someL σ') (sOf ρ) MTup x t') :
    t = t' := by
  have key : ∀ u u' : TotW (P.gauge gg).fibre (.letter (someL σ' x)), u.1 = u'.1 →
      gaugeGr ρ trXL P gg σ' grOf fam x _ _ u.2 = gaugeGr ρ trXL P gg σ' grOf fam x _ _ u'.2 →
      MTup x _ _ u.2 = MTup x _ _ u'.2 → u = u' := by
    rintro ⟨ab, i⟩ ⟨ab', i'⟩ hab hgr htu
    obtain rfl : ab = ab' := hab
    rw [cutTupM_inj ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA
      H hinjA hinjX x ab.1 ab.2 i i' hgr htu]
  exact (totEquiv (P.gauge gg).fibre (someL σ') x).symm.injective (key _ _ hl hg ht)

/-- **The supports at the cut with matrix indices are dual under the reversal of the strands** (Lemma 17.27, the dual
basis on a reversed wire and the same frames on the two ends of a matched wire): when the partner tags of `A` are an
involution inverting the grades (`hιA`, `hιg`), every coordinate of `A` has a coordinate of the partner tag at the
reversed labels with the row and column indices exchanged (`hAdual`), every coordinate of a typed `X` one of the dual
`X` at the reversed labels with the blocks reversed, the row and column indices exchanged and the same multiplicity
number (`hXdual`), the frames of the two `X` reverse their transitions (`hXtr`) and the dual of a line steps back
(`hLdual`). -/
theorem cutM_hspDual [NeZero N]
    (hιA : ∀ v : Gy (someL σ' (ρ.letter .even)), ιA _ (ιA _ v) = v)
    (hιg : ∀ v : Gy (someL σ' (ρ.letter .even)), grOf _ (ιA _ v) = (grOf _ v)⁻¹)
    (hAdual : ∀ (m l : J₀) (i : R.Idx (.letter (someL σ' (ρ.letter .even))) m l),
      ∃ i' : R.Idx (.letter (someL σ' (ρ.letter .even))) l m, fam _ l m i' = ιA _ (fam _ m l i) ∧
        rowI _ l m i' = colI _ m l i ∧ colI _ l m i' = rowI _ m l i)
    (hXdual : ∀ (b : Bool) (m l : J₀) (i : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) m l),
      ∃ i' : R.Idx (.letter (someL σ' (ρ.letter (.odd (!b))))) l m, blkX _ l m i' = (blkX _ m l i).swap ∧
        rowI _ l m i' = colI _ m l i ∧ colI _ l m i' = rowI _ m l i ∧ multX _ l m i' = multX _ m l i)
    (hXtr : ∀ (b : Bool) (m l : J₀), trXL (!b) l m = (trXL b m l)⁻¹)
    (hLdual : ∀ (r : Fin N) (b : Bool) (m : J₀), lineR (-r, !b) (lineR (r, b) m) = m)
    (x : CompiledLetter N) (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin n)
    (hs : (MFr).sp (ρ.letter x) m l h ι') :
    (MFr).sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x) := by
  obtain ⟨i, hgi, rfl⟩ := hs
  cases x with
  | even =>
    have hA := isSortT_even ρ
    have hX : ∀ b, ρ.letter (.odd b) ≠ ρ.letter .even := letter_odd_ne_even ρ
    obtain ⟨i', hf, hr, hc⟩ := hAdual m l i
    rw [gaugeGr_sort ρ trXL P gg σ' grOf fam hA hX] at hgi
    refine ⟨i', ?_, ?_⟩
    · show gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter .even) l m i' = h⁻¹
      rw [gaugeGr_sort ρ trXL P gg σ' grOf fam hA hX, hf, hιg, hgi]
    · funext j
      have hj : j.val < 2 := lt_of_lt_of_eq j.isLt (sOf_even ρ)
      have hrv : (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even j).val = 1 - j.val := by
        rw [cupRevIdx_val, sOf_even]
      show MTup (ρ.letter .even) l m i' j = MTup (ρ.letter .even) m l i (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even j)
      generalize cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even j = jr at hrv ⊢
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
      · rw [cutTupM_even_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l m i' j h0,
          cutTupM_even_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA m l i jr (by omega), hf, hr]
      · rw [cutTupM_even_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l m i' j (by omega),
          cutTupM_even_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA m l i jr (by omega), hf, hc,
          hιA]
  | odd b =>
    obtain ⟨i', hbk, hr, hc, hm⟩ := hXdual b m l i
    rw [gaugeGr_odd ρ trXL P gg σ' grOf fam b] at hgi
    refine ⟨i', ?_, ?_⟩
    · show gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter (.odd (!b))) l m i' = h⁻¹
      rw [gaugeGr_odd ρ trXL P gg σ' grOf fam (!b), hXtr, hgi]
    · funext j
      have hj : j.val < 4 := lt_of_lt_of_eq j.isLt (sOf_odd ρ (!b))
      have hrv : (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) j).val = 3 - j.val := by
        rw [cupRevIdx_val, sOf_odd]
      have key : j.val = multIdx (!b) ↔ 3 - j.val = multIdx b := by
        cases b <;> simp only [multIdx, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
      show MTup (ρ.letter (.odd (!b))) l m i' j =
        MTup (ρ.letter (.odd b)) m l i (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) j)
      generalize cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) j = jr at hrv ⊢
      by_cases h0 : j.val = 0
      · rw [cutTupM_odd_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) l m i' j h0,
          cutTupM_odd_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b m l i jr (by omega), hbk, hr,
          Prod.fst_swap]
      by_cases h3 : j.val = 3
      · rw [cutTupM_odd_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) l m i' j h3,
          cutTupM_odd_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b m l i jr (by omega), hbk, hc,
          Prod.snd_swap]
      by_cases hmj : j.val = multIdx (!b)
      · rw [cutTupM_odd_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) l m i' j hmj,
          cutTupM_odd_mult ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b m l i jr
            (by rw [hrv]; exact key.mp hmj), hbk, hm]
        cases b <;> rfl
      · rw [cutTupM_odd_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) l m i' j h0 h3 hmj,
          cutTupM_odd_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b m l i jr (by omega)
            (by omega) (by rw [hrv]; exact fun h' => hmj (key.mpr h'))]
  | line r b =>
    have hl := gauge_line_label ρ lineR P gg σ' H.lines (r, b) m l i
    have hcond : m = lineR (-r, !b) l := by rw [hl, hLdual]
    have hne : Nonempty ((P.gauge gg).fibre.Idx
        (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine (-r, !b))))) l m) := by
      have hc := H.lines (-r, !b) l m
      rw [ite_eq_left hcond] at hc
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i'⟩ := hne
    rw [gaugeGr_line ρ trXL P gg σ' grOf fam (r, b)] at hgi
    refine ⟨i', ?_, ?_⟩
    · show gaugeGr ρ trXL P gg σ' grOf fam (ρ.letter (CompiledLetter.ofLine (-r, !b))) l m i' = h⁻¹
      rw [gaugeGr_line ρ trXL P gg σ' grOf fam (-r, !b), ← hgi, inv_one]
    · funext j
      show MTup (ρ.letter (CompiledLetter.ofLine (-r, !b))) l m i' j =
        MTup (ρ.letter (CompiledLetter.ofLine (r, b))) m l i (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.line r b) j)
      simp only [cutTupM, letterOf_letter, CompiledLetter.ofLine]

/-- **The pure cups have their form in the frames at the cut with matrix indices** (Lemma 17.27, the dual basis on a
reversed wire; `pureCupFormL_of_tuples`): when the fibre cup of every letter, in Kronecker coordinates at the labels
`(l, m, l)`, is `1` exactly at the cup partners, the coordinates of inverse grades with reversed tuples, and `0` at the
other pairs (`hcupM`). -/
theorem cutM_pureCupForm [NeZero N] (LB : LetterBends ρ F σ') {Dq : ℕ} [NeZero Dq]
    {Pr : SymPlGH.Statement.Presentation Dq} (κ : Pr.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
    (hcupM : ∀ (x : CompiledLetter N) (l m : J₀)
      (s' : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter (CompiledLetter.dualL x))))
      (t : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter x))),
      coordLabels (P.gauge gg).fibre (someL σ') _ s' = (l, m) →
      coordLabels (P.gauge gg).fibre (someL σ') _ t = (m, l) →
      (kronAt (P.gauge gg).fibre (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l *
          cupFamily ρ (P.gauge gg).fibre σ' LB x l l * (kronAt (P.gauge gg).fibre (someL σ') [] l l)ᴴ)
          (s', (t, ())) () =
        if grT (P.gauge gg).fibre (someL σ') (MFr).gr _ s' = (grT (P.gauge gg).fibre (someL σ') (MFr).gr _ t)⁻¹ ∧
            tupT (P.gauge gg).fibre (someL σ') (sOf ρ) MTup _ s' =
              tupT (P.gauge gg).fibre (someL σ') (sOf ρ) MTup _ t ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x
        then 1 else 0) :
    PureCupFormL ρ (P.gauge gg).fibre σ' LB κ (sOf ρ) (sOf_dualL ρ) crd MFr :=
  pureCupFormL_of_tuples ρ (P.gauge gg).fibre σ' LB κ (sOf ρ) (sOf_dualL ρ) crd (gaugeGr ρ trXL P gg σ' grOf fam)
    MTup (cutTupM_inj ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX
      ιA H hinjA hinjX)
    (gaugeFr ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc H).det (sOf_pos ρ) hcupM

end CutM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
