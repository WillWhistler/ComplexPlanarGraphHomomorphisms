module

public import SymPlGH.Problem.Placed.PlacedFineProjectionTable
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Core.UniformClassCompression
public import SymPlGH.Problem.Native.NativeCodeVacuumSeed
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The uniform pair on an original fine chart

Restricting two original uniform ports to the fine classes
pays the class width. This integer is the product of the two
normalized class-column sums.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} {side : Bool}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "embed" => P.field.complexEmbedding
private abbrev Width (s : Finset (Fin q)) := Fin (Fintype.card (Fin q) / s.card)

private theorem normalizedFineColumn_sum (A : MaskedHadamardClassNumbering H S) (a : S) :
    (∑ x, star ((numberedClassIncidence A.row) x a)) =
      (Fintype.card (Width S) : ℂ) * hadamardClassScale (Width S) := by
  rw [← A.row.symm.sum_comp, Fintype.sum_prod_type]
  have term (x : Width S) (b : S) :
      star ((numberedClassIncidence A.row) (A.row.symm (x,b)) a) =
        if b = a then hadamardClassScale (Width S) else 0 := by
    change star (if (A.row (A.row.symm (x,b))).2 = a then
      hadamardClassScale (Width S) else 0) = _
    rw [A.row.apply_symm_apply]
    split <;> simp_all [hadamardClassScale_adjoint]
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem fineUniformPair_width (A : MaskedHadamardClassNumbering H S) :
    ((numberedClassIncidence A.row) ⊗ₖ (numberedClassIncidence A.row))ᴴ *
        (Matrix.of (fun _ _ => 1) : Matrix (Fin q × Fin q) Unit ℂ) =
      (Fintype.card (Width S) : ℂ) • (Matrix.of (fun _ _ => 1) : Matrix (S × S) Unit ℂ) := by
  ext ⟨a,b⟩ j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  simp only [Fintype.sum_prod_type, star_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    normalizedFineColumn_sum]
  let k := (Fintype.card (Width S) : ℂ)
  let c := hadamardClassScale (Width S)
  let _ : Nonempty (Width S) := ⟨A.referenceClass⟩
  have live : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have square : c * c = k⁻¹ := hadamardClassScale_mul_self
  calc
    _ = (k * k) * (c * c) := by ring
    _ = _ := by rw [square, mul_assoc, mul_inv_cancel₀ live, mul_one]

private def emptyNumbering (C : Type) : Unit ↪ (Fin 0 → C) :=
  ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩

local notation "emptyPin" => emptyNumbering Colour

private theorem emptyNumberingChart : physicalPinChart emptyPin = emptyPacketChart (l := l) (r := r) := by
  ext x ⟨⟩
  simp [physicalPinChart,emptyPacketChart,Subsingleton.elim x (emptyPin ())]

/-- A parallel pair of the actual fine projection puts the two
uniform inputs in the original fine bank. -/
theorem PlacedFineClassProjection.paid_uniformFinePair
    (A : MaskedHadamardClassNumbering H S)
    (colour : Fin q ↪ Colour) (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire :
      let F := physicalPinChart (singleHostNumbering colour) * (numberedClassIncidence A.row)
      (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank site site 0 0 F F) :
    let F := physicalPinChart (singleHostNumbering colour) * (numberedClassIncidence A.row)
    (Matrix.of (fun _ _ => 1) : Matrix (S × S) Unit ℂ) ∈ R.currentCodeMapBank Fin.elim0 word 0 0
      emptyPacketChart (orderedProductChart F F) := by
  intro F
  rw [← emptyNumberingChart]
  let f := singleHostNumbering colour
  let Raw := orderedProductChart (physicalPinChart f) (physicalPinChart f)
  let number := returnAppendPins f f
  let View := orderedProductChart F F
  let C := (numberedClassIncidence A.row) ⊗ₖ (numberedClassIncidence A.row)
  let state := NativeUniformCodeModel.uniformPairState R side
  have numbering : number = physicalChannelNumbering colour := by
    apply Function.Embedding.ext
    intro ab
    funext i
    fin_cases i <;> rfl
  have raw : Raw = physicalPinChart number := (physicalPinChart_returnAppendPins f f).symm
  have fromFine : View = Raw * C :=
    (orderedProductChart_numbered f f (numberedClassIncidence A.row) (numberedClassIncidence A.row)).trans
      (congrArg (· * C) raw.symm)
  have reads : (state.table.submatrix number emptyPin).map embed =
      embed (1 : P.field.K) • (Matrix.of (fun _ _ => 1) : Matrix (Fin q × Fin q) Unit ℂ) := by
    ext ab a
    rw [Matrix.map_apply,Matrix.submatrix_apply,numbering]
    have exactRead := NativeUniformCodeModel.uniformPairState_table (R := R) (colour := colour) typed ab
    change embed (state.table (physicalChannelNumbering colour ab) Fin.elim0) = embed 1 * 1
    rw [exactRead,mul_one]
  have entered : (Matrix.of (fun _ _ => 1) : Matrix (Fin q × Fin q) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 0 (physicalPinChart emptyPin) Raw := by
    have covers : ∀ y, (∀ j, shoreSide (y j) = word j) → y ∈ Set.range number := by
      rw [numbering]
      exact physicalChannelNumbering_complete colour complete
    refine ⟨state,1,one_ne_zero,?_⟩
    rw [state.table_map_numberedSupport emptyPin number (fun x _ => ⟨(),Subsingleton.elim _ _⟩)
      covers embed _ _ reads, raw]
  have currents : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
    funext i
    fin_cases i <;> rfl
  have chartId : (1 : Matrix (S × S) (S × S) ℂ) ∈ R.currentCodeMapBank word word 0 0 View View := by
    simpa only [Matrix.one_kronecker_one,currents] using R.currentCodeMapBank_parallel wire wire
  obtain ⟨G,s,sLive,read⟩ := chartId
  have restricted : Cᴴ ∈ R.currentCodeMapBank word word 0 0 Raw View := by
    refine ⟨G,s,sLive,?_⟩
    rw [read, Matrix.mul_one, Matrix.mul_assoc View, ← Matrix.conjTranspose_mul, ← fromFine]
  have rawIso : Rawᴴ * Raw = 1 := by rw [raw]; exact physicalPinChart_isometry _
  have paid := R.currentCodeMapBank_series (B := Raw) (by convert rawIso) entered restricted
  change (((numberedClassIncidence A.row) ⊗ₖ (numberedClassIncidence A.row))ᴴ *
      (Matrix.of (fun _ _ => 1) : Matrix (Fin q × Fin q) Unit ℂ)) ∈ _ at paid
  rw [fineUniformPair_width A] at paid
  obtain ⟨V,t,tLive,table⟩ := paid
  let _ : CharZero P.field.K := P.field.charZero
  let _ : Nonempty (Width S) := ⟨A.referenceClass⟩
  let width : P.field.K := Fintype.card (Width S)
  refine ⟨V,t*width,mul_ne_zero tLive (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),?_⟩
  rw [table,map_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  rw [map_natCast]

end SymPlGH.TwoSorted
