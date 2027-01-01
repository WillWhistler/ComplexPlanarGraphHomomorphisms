module

public import SymPlGH.Problem.Placed.PlacedFineProjectionTable
public import SymPlGH.Problem.NativeFine.NativeFineSelfRatio
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder

/-!
# The core four-cycle on the original fine carrier

Summing over one fine row class resolves the row Hadamard
factor. The remaining four entries are those of one column
Hadamard factor. This gives the intertwiner before compression
and identifies exactly which original outer class is retained.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

local notation "D" => Fin (Fintype.card (Fin q) / S.card)

variable {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

private theorem crossing_entry (x x' y z : Fin q) :
    (checkerboardSourceCrossing H)ᵀ (z,x') (x,y) =
      (Fintype.card (Fin q) : ℂ)⁻¹ * (H x z * star (H x y)) * (star (H x' z) * H x' y) := by
  simp only [Matrix.transpose_apply,checkerboardSourceCrossing,Matrix.of_apply,
    checkerboardEncoderPhase_apply,star_mul,star_star]
  ring

/-- The fine crossing in the original full right colour numbering. -/
def fineFourCycle : Matrix (Fin q × S) (S × Fin q) ℂ :=
  Matrix.of fun (z,l') (l,y) =>
    let j := (C.column z).1
    let A := F.columnFactor j
    if j = (C.column y).1 then
      (Fintype.card S : ℂ)⁻¹ * (A l (C.column z).2 * star (A l (C.column y).2)) *
        (star (A l' (C.column z).2) * A l' (C.column y).2)
    else 0

private theorem sum_fine_ratio (hadamard : Matrix.IsHadamard H) (l : S) (y z : Fin q) :
    (∑ u : D, H (C.row.symm (u,l)) z * star (H (C.row.symm (u,l)) y)) =
      if (C.column z).1 = (C.column y).1 then
        (Fintype.card D : ℂ) * (F.columnFactor (C.column z).1 l (C.column z).2 *
          star (F.columnFactor (C.column y).1 l (C.column y).2))
      else 0 := by
  let j := (C.column z).1
  let k := (C.column y).1
  let a := F.columnFactor j l (C.column z).2
  let b := F.columnFactor k l (C.column y).2
  let R := F.rowFactor l
  have term (u : D) : H (C.row.symm (u,l)) z * star (H (C.row.symm (u,l)) y) =
      (R u j * star (R u k)) * (a * star b) := by
    let i := C.row.symm (u,l)
    have v := F.exactValue (C.row.symm (u,l)) z
    have w := F.exactValue (C.row.symm (u,l)) y
    simp only [Equiv.apply_symm_apply] at v w
    change H i z = H i C.anchor.val * (R u j * a) at v
    change H i y = H i C.anchor.val * (R u k * b) at w
    rw [v,w]
    simp only [star_mul]
    calc
      _ = (H i C.anchor.val * star (H i C.anchor.val)) * ((R u j * star (R u k)) * (a * star b)) := by ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _),one_mul]
  simp_rw [term,← Finset.sum_mul]
  have gram := congrFun₂ (F.rowHadamard l).conjTranspose_mul k j
  have read : (∑ u, R u j * star (R u k)) = if j = k then (Fintype.card D : ℂ) else 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,mul_comm (R _ _),mul_ite,mul_one,mul_zero,eq_comm] using gram
  change (∑ u, R u j * star (R u k)) * (a * star b) =
    if j = k then (Fintype.card D : ℂ) * (a * star b) else 0
  rw [read]
  split <;> simp

/-- The four-cycle carries the original fine inclusion to its own
output with the same class numbering. No projection is inserted
on the far side in this equality. -/
theorem fineFourCycle_slide (hadamard : Matrix.IsHadamard H) :
    let J := (hadamardClassIncidence : Matrix (D × S) S ℂ).submatrix C.row id
    let I := (1 : Matrix (Fin q) (Fin q) ℂ)
    (checkerboardSourceCrossing H)ᵀ * (J ⊗ₖ I) = (I ⊗ₖ J) * F.fineFourCycle := by
  intro J I
  let α := hadamardClassScale D
  let W := (checkerboardSourceCrossing H)ᵀ
  let T := F.fineFourCycle
  have entry (x : Fin q) (l : S) : J x l = if (C.row x).2 = l then α else 0 := rfl
  have size : (Fintype.card (Fin q) : ℂ) = (Fintype.card D : ℂ) * (Fintype.card S : ℂ) := by
    exact_mod_cast ((Fintype.card_congr C.row).trans (Fintype.card_prod D S))
  let _ : Nonempty D := ⟨C.referenceClass⟩
  have dLive : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨z,x'⟩ ⟨l,y⟩
  have incoming : (W * (J ⊗ₖ I)) (z,x') (l,y) = ∑ x, W (z,x') (x,y) * J x l := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,I,Matrix.one_apply,mul_ite]
  have outgoing : ((I ⊗ₖ J) * T) (z,x') (l,y) = α * T (z,(C.row x').2) (l,y) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,I,Matrix.one_apply,entry,ite_mul]
  rw [incoming,outgoing]
  have reorder : (∑ x, W (z,x') (x,y) * J x l) =
      ∑ u : D, W (z,x') (C.row.symm (u,l),y) * α := by
    calc
      _ = ∑ p : D × S, W (z,x') (C.row.symm p,y) * (if p.2 = l then α else 0) :=
        Fintype.sum_equiv C.row _ _ (fun x => by simp [entry])
      _ = _ := by
        simp only [Fintype.sum_prod_type,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [reorder]
  simp only [W,crossing_entry,← Finset.sum_mul,← Finset.mul_sum]
  rw [F.sum_fine_ratio hadamard]
  by_cases same : (C.column z).1 = (C.column y).1
  · have term : star (H x' z) * H x' y =
        star (F.columnFactor (C.column z).1 (C.row x').2 (C.column z).2) *
          F.columnFactor (C.column z).1 (C.row x').2 (C.column y).2 := by
      rw [F.exactValue x' z,F.exactValue x' y,← same]
      simp only [star_mul]
      let i := C.row x'
      let j := (C.column z).1
      let a := H x' C.anchor.val
      let b := F.rowFactor i.2 i.1 j
      let e := F.columnFactor j i.2 (C.column z).2
      let f := F.columnFactor j i.2 (C.column y).2
      change (star e * star b) * star a * (a * (b * f)) = star e * f
      calc
        _ = (star a * a) * (star b * b) * (star e * f) := by ring
        _ = _ := by
          rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem _ _),
            Unitary.star_mul_self_of_mem ((F.rowHadamard i.2).apply_mem i.1 j),one_mul,one_mul]
    simp only [T,fineFourCycle,Matrix.of_apply,same,ite_true]
    first | rw [term,same,size,_root_.mul_inv_rev] | (rw [term]; dsimp only; rw [same, size, _root_.mul_inv_rev])
    field_simp [dLive]
  · simp [T,fineFourCycle,same]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "lsite" => (fun _ : Fin 1 => false)
local notation "rsite" => (fun _ : Fin 1 => true)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

/-- A four-cycle with the complementary edge power makes the
fine crossing on the original left projector and right wire. -/
theorem PlacedFineClassProjection.paid_fineFourCycle
    {C : MaskedHadamardClassNumbering (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S}
    (Q : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rsite rsite zero zero K K) :
    let J := C.fineInclusion
    F.fineFourCycle ∈ R.currentCodeMapBank (Fin.append lsite rsite) (Fin.append rsite lsite)
      (Fin.append zero zero) (Fin.append zero zero) (orderedProductChart (L*J) K) (orderedProductChart K (L*J)) := by
  intro J
  let I := (1 : Matrix (Fin q) (Fin q) ℂ)
  let W := (checkerboardSourceCrossing H)ᵀ
  let b : Fin M.period := ⟨M.period - 1,by have := M.positive; omega⟩
  have qPositive : 0 < q := (Nat.zero_le _).trans_lt C.anchor.val.isLt
  have qLive : (q : P.field.K) ≠ 0 := (map_ne_zero emb).mp
    (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr qPositive.ne')
  have unit (x y : Fin q) : star (emb (P.block x y)) * emb (P.block x y) = 1 :=
    Unitary.star_mul_self_of_mem (hadamard.apply_mem x y)
  have crossed : (q : ℂ)⁻¹ • leftChargedCycleMatrix emb b b = W := by
    ext ⟨z,x'⟩ ⟨x,y⟩
    rw [show W (z,x') (x,y) = _ from MaskedDoubleHadamardForm.crossing_entry x x' y z]
    simp only [Matrix.smul_apply,smul_eq_mul,leftChargedCycleMatrix,Matrix.of_apply,leftChargedCycleVector,
      show b.val = M.period - 1 from rfl,edge,star_mul,star_star,Fintype.card_fin]
    ring
  have currents : (0 : Fin 2 → R.PortCurrent) = Fin.append zero zero := by
    funext i
    fin_cases i <;> rfl
  have actual : W ∈ R.currentCodeMapBank (Fin.append lsite rsite) (Fin.append rsite lsite)
      (Fin.append zero zero) (Fin.append zero zero) (orderedProductChart L K) (orderedProductChart K L) := by
    refine ⟨(placedPoweredSelfRatioPassage R b M.leftDivides M.rightDivides).castWordsAndCurrents
      rfl rfl currents currents,q,qLive,?_⟩
    rw [table_castWordsAndCurrents,table_map_placedPoweredSelfRatioPassage emb b qPositive
      M.leftDivides M.rightDivides power unit,crossed]
  have insertFine : J ∈ R.currentCodeMapBank lsite lsite zero zero (L*J) L :=
    ⟨Q.rectangular,Q.scalar⁻¹,inv_ne_zero Q.scalarLive,Q.rectangular_table⟩
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have lIso := physicalPinChart_isometry (leftColourEmbedding q q)
  obtain ⟨G,s,sLive,entry⟩ := R.currentCodeMapBank_series
    (by convert orderedProductChart_isometry L K lIso kIso)
    (R.currentCodeMapBank_parallel insertFine wire) actual
  have slide : W * (J ⊗ₖ I) = (I ⊗ₖ J) * F.fineFourCycle := F.fineFourCycle_slide hadamard
  have chart : orderedProductChart K L * (I ⊗ₖ J) = orderedProductChart K (L*J) := by
    unfold orderedProductChart
    change (K ⊗ₖ L).submatrix (Fin.appendEquiv 1 1).symm (Equiv.refl (Fin q × Fin q)) *
      (I ⊗ₖ J).submatrix (Equiv.refl (Fin q × Fin q)) id = _
    rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  refine ⟨G,s,sLive,?_⟩
  change G.table.map emb = emb s • (orderedProductChart K (L*J) * F.fineFourCycle *
    (orderedProductChart (L*J) K)ᴴ)
  rw [entry,slide,
    ← Matrix.mul_assoc (orderedProductChart K L) (I ⊗ₖ J) F.fineFourCycle,chart]

end SymPlGH.TwoSorted
