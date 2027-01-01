module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Native.NativeCodeSiteInclusions
public import SymPlGH.Problem.Ordinary.OrdinaryCodeDiagramPlacement

/-!
# A native coordinate code in its original one-site chart

The occupied identity, coordinate product, unit, point and self exchange
are placed on the same chart. Reindexing the code words preserves their
physical tables and field scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {D : Type} [Fintype D] [DecidableEq D]

local notation "read" => P.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "two" => (fun _ : Fin 2 => side)
local notation "emptyWord" => (fun _ : Fin 0 => side)
local notation "Colour" => (Fin l ⊕ Fin r)
local notation "Z" => (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)

private def emptyCodeIndex (D : Type) : (Fin 0 → D) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => Fin.elim0
  left_inv := fun _ => funext fun i => i.elim0
  right_inv := fun _ => rfl

/-- The actual native generators give the coordinate diagram placement
on every finite word of the same original singleton chart. -/
theorem exists_ofPaidCoordinateSite (J : Matrix (Fin 1 → Colour) D ℂ) (iso : Jᴴ * J = 1)
    (p : D) (V : Matrix (D × D) (D × D) ℂ)
    (wire : (1 : Matrix D D ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (product : (coordinateCopy (C := D))ᴴ ∈ R.currentCodeMapBank two site 0 0 (orderedProductChart J J) J)
    (unit : (Matrix.of fun (_ : D) (_ : Unit) => (1 : ℂ)) ∈ R.currentCodeMapBank emptyWord site 0 0 Z J)
    (point : (Matrix.of fun (i : D) (_ : Unit) => if i = p then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank emptyWord site 0 0 Z J)
    (exchange : V ∈ R.currentCodeMapBank two two 0 0 (orderedProductChart J J) (orderedProductChart J J)) :
    ∃ B : NativeCodeDiagramPlacement R side 1 read (ordinaryCodeSeed p V),
      (B.inclusion 1).submatrix id (oneCodeIndex D).symm = J := by
  let S := ordinaryCodeSeed p V
  let O := orderedProductChart J J
  let Jw := codeSiteInclusion J
  let e₀ := emptyCodeIndex D
  let e₁ := oneCodeIndex D
  let e₂ := twoCodeIndex D
  have zeroChart : Jw 0 = (Z).submatrix id e₀ := by
    ext x y
    simp [Jw,codeSiteInclusion,emptyPacketChart]
  have oneChart : Jw 1 = J.submatrix id e₁ := codeSiteInclusion_one J
  have twoChart : Jw 2 = O.submatrix id e₂ := codeSiteInclusion_two J
  have merge : S.mul = (coordinateCopy (C := D))ᴴ.submatrix e₁ e₂ := by
    ext y x
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective x
    rw [show (Fin.appendEquiv 1 1) (a,b) = Fin.append a b from rfl,
      ordinaryCodeSeed_copyRead p V]
    have eq (a b : Fin 1 → D) : a = b ↔ a 0 = b 0 := (oneCodeIndex D).injective.eq_iff.symm
    simp only [eq]
    change (if a 0 = y 0 ∧ b 0 = y 0 then 1 else 0) = (coordinateCopy (C := D))ᴴ (y 0) (a 0,b 0)
    by_cases same : a 0 = y 0 ∧ b 0 = y 0 <;> simp [coordinateCopy,same]
  obtain ⟨A,a,aLive,aRead⟩ := wire
  obtain ⟨B,b,bLive,bRead⟩ := product
  obtain ⟨C,c,cLive,cRead⟩ := unit
  obtain ⟨D₀,d,dLive,dRead⟩ := point
  obtain ⟨E,e,eLive,eRead⟩ := exchange
  let wireWord : SupportedNeutralOperator (R := R) (side := side) read (Jw 1) (Jw 1) 1 :=
    ⟨A,read a,(map_ne_zero read).mpr aLive,by
      rw [aRead,Matrix.mul_one,oneChart,Matrix.mul_one,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
      rfl⟩
  let product_word : SupportedNeutralOperator (R := R) (side := side) read (Jw 2) (Jw 1) S.mul :=
    ⟨B,read b,(map_ne_zero read).mpr bLive,by
      rw [bRead,merge,oneChart,twoChart,Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      rfl⟩
  let unitWord : SupportedNeutralOperator (R := R) (side := side) read (Jw 0) (Jw 1) S.unit :=
    ⟨C,read c,(map_ne_zero read).mpr cLive,by
      have table : S.unit = (Matrix.of fun (_ : D) (_ : Unit) => (1 : ℂ)).submatrix e₁ e₀ := rfl
      rw [cRead,table,oneChart,zeroChart,Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      rfl⟩
  let point_word : SupportedNeutralOperator (R := R) (side := side) read (Jw 0) (Jw 1) S.vacuum :=
    ⟨D₀,read d,(map_ne_zero read).mpr dLive,by
      have table : S.vacuum = (Matrix.of fun (i : D) (_ : Unit) => if i = p then (1 : ℂ) else 0).submatrix e₁ e₀ := rfl
      rw [dRead,table,oneChart,zeroChart,Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      rfl⟩
  let exchangeWord : SupportedNeutralOperator (R := R) (side := side) read (Jw 2) (Jw 2) S.exchange :=
    ⟨E,read e,(map_ne_zero read).mpr eLive,by
      have table : S.exchange = V.submatrix e₂ e₂ := rfl
      rw [eRead,table,twoChart,Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      rfl⟩
  refine ⟨ofOneSiteInclusion J iso wireWord product_word unitWord point_word exchangeWord,?_⟩
  change (Jw 1).submatrix id e₁.symm = J
  rw [oneChart]
  rfl

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
