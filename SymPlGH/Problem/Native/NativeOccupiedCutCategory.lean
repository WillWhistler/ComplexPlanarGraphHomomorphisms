module

public import SymPlGH.Problem.Marked.MarkedOwnerTensorRead
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# Faithful occupied charts on current-marked cuts

The alphabet retains the signed current vector at each side of
an original paid rectangle. The analytic category is used for
matrix identities. A literal rectangle keeps its original cut,
chart gauge and exact field unit outside that analytic read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.CopyPartition CategoryTheory CategoryTheory.Idempotents MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (embed : P.field.K →+* ℂ)

local notation "Y" => Fin l ⊕ Fin r
local notation "Ix[" X "]" => MixedMatrixWord.Index Y Unit X

/-- The exact original cut currents of one placed generator. -/
structure Placement (X Z : MixedMatrixWord) where
  input : MarkedOwnerCut X
  output : MarkedOwnerCut Z
  source_current : Fin input.length → R.PortCurrent
  target_current : Fin output.length → R.PortCurrent
  marked : MarkedRectangularOperator R input.shores output.shores source_current target_current

/-- Original paid generators are reindexed by their numberings. -/
def alphabet : MixedMatrixAlphabet Y Unit where
  Generator := Placement R
  read := fun g => (g.marked.table.map embed).submatrix (g.output.numbering Y) (g.input.numbering Y)

/-- The Karoubi envelope of the mixed matrix category. -/
abbrev Category := Karoubi (MixedMatrixCategory (alphabet R embed))

instance : MonoidalCategory (Category R embed) := IdempotentCompletion.monoidal

local notation "C" => Category R embed
local notation "D" => MixedMatrixCategory (alphabet R embed)

/-- The full matrix read of a morphism. -/
abbrev fullRead {A B : C} (f : A ⟶ B) : Matrix Ix[B.X.word] Ix[A.X.word] ℂ := MixedMatrixCategory.read f.f

/-- A chart keeps the native occupied coordinates explicitly. -/
structure Chart (A : C) (I : Type) [Fintype I] [DecidableEq I] where
  matrix : Matrix Ix[A.X.word] I ℂ
  isometry : matrixᴴ * matrix = 1
  projector : fullRead R embed (𝟙 A) = matrix * matrixᴴ

namespace Chart

variable {R embed} {A B T U : Category R embed} {I J K L : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- The matrix read between the original occupied coordinates. -/
def read (source : Chart R embed A I) (target : Chart R embed B J) (f : A ⟶ B) : Matrix J I ℂ :=
  target.matrixᴴ * fullRead R embed f * source.matrix

/-- The occupied read reflects equality of the original morphisms. -/
theorem read_injective (a : Chart R embed A I) (b : Chart R embed B J) :
    Function.Injective (read a b) := by
  intro f g same
  apply Karoubi.hom_ext
  apply MixedMatrixCategory.read_injective
  have supported (m : A ⟶ B) : b.matrix * read a b m * a.matrixᴴ = fullRead R embed m := by
    have left : fullRead R embed m * (a.matrix * a.matrixᴴ) = fullRead R embed m := by
      rw [← a.projector]
      change fullRead R embed (𝟙 A ≫ m) = _
      rw [Category.id_comp]
    have right : (b.matrix * b.matrixᴴ) * fullRead R embed m = fullRead R embed m := by
      rw [← b.projector]
      change fullRead R embed (m ≫ 𝟙 B) = _
      rw [Category.comp_id]
    calc
      _ = (b.matrix * b.matrixᴴ) * fullRead R embed m * (a.matrix * a.matrixᴴ) := by simp only [read,Matrix.mul_assoc]
      _ = _ := by rw [right,left]
  exact (supported f).symm.trans ((congrArg (fun m => b.matrix * m * a.matrixᴴ) same).trans (supported g))

/-- The read of a composite is the product of the reads. -/
theorem read_comp (a : Chart R embed A I) (b : Chart R embed B J) (c : Chart R embed T K)
    (f : A ⟶ B) (g : B ⟶ T) : read a c (f ≫ g) = read b c g * read a b f := by
  have identity : fullRead R embed g * fullRead R embed (𝟙 B) = fullRead R embed g := by
    change fullRead R embed (𝟙 B ≫ g) = fullRead R embed g
    rw [Category.id_comp]
  rw [b.projector] at identity
  change c.matrixᴴ * (fullRead R embed g * fullRead R embed f) * a.matrix = _
  calc
    _ = c.matrixᴴ * ((fullRead R embed g * (b.matrix * b.matrixᴴ)) * fullRead R embed f) * a.matrix := by rw [identity]
    _ = _ := by simp only [read,Matrix.mul_assoc]

/-- The read of an identity is the identity matrix. -/
theorem read_id (a : Chart R embed A I) : read a a (𝟙 A) = 1 := by
  unfold read
  rw [a.projector,← Matrix.mul_assoc a.matrixᴴ a.matrix,a.isometry,Matrix.one_mul,a.isometry]

/-- Ordered juxtaposition of the two original occupied charts. -/
abbrev tensor (a : Chart R embed A I) (b : Chart R embed B J) : Chart R embed (A ⊗ B) (I × J) where
  matrix := a.matrix ⊗ₖ b.matrix
  isometry := by
    change (a.matrix ⊗ₖ b.matrix)ᴴ * (a.matrix ⊗ₖ b.matrix) = 1
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,a.isometry,b.isometry,Matrix.one_kronecker_one]
  projector := by
    change fullRead R embed (𝟙 A) ⊗ₖ fullRead R embed (𝟙 B) =
      (a.matrix ⊗ₖ b.matrix) * (a.matrix ⊗ₖ b.matrix)ᴴ
    rw [a.projector,b.projector,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

/-- The read of a tensor product is the Kronecker product of the reads. -/
theorem read_tensor (a : Chart R embed A I) (b : Chart R embed B J) (c : Chart R embed T K) (d : Chart R embed U L)
    (f : A ⟶ T) (g : B ⟶ U) : read (tensor a b) (tensor c d) (f ⊗ₘ g) = read a c f ⊗ₖ read b d g := by
  change (c.matrix ⊗ₖ d.matrix)ᴴ * (fullRead R embed f ⊗ₖ fullRead R embed g) * (a.matrix ⊗ₖ b.matrix) = _
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  rfl

end Chart

variable {R embed}

def NativeOccupiedCutCategory.normalized {X Z : MixedMatrixWord} (label : Placement R X Z) (scale : ℂ) :
    (⟨X⟩ : D) ⟶ (⟨Z⟩ : D) := scale⁻¹ • MixedMatrixCategory.ofDiagram (.generator label)
open NativeOccupiedCutCategory

theorem normalized_read {X Z : MixedMatrixWord} (label : Placement R X Z)
    {I J : Type} [Fintype I] [Fintype J]
    (a : Matrix (Fin label.input.length → Y) I ℂ) (b : Matrix (Fin label.output.length → Y) J ℂ)
    (value : Matrix J I ℂ) (scale : ℂ) (live : scale ≠ 0)
    (paid : label.marked.table.map embed = scale • (b * value * aᴴ)) :
    MixedMatrixCategory.read (normalized (embed := embed) label scale) =
      b.submatrix (label.output.numbering Y) id * value * (a.submatrix (label.input.numbering Y) id)ᴴ := by
  change scale⁻¹ • (label.marked.table.map embed).submatrix (label.output.numbering Y) (label.input.numbering Y) = _
  have unscaled : scale⁻¹ • (label.marked.table.map embed).submatrix (label.output.numbering Y) (label.input.numbering Y) =
      (b * value * aᴴ).submatrix (label.output.numbering Y) (label.input.numbering Y) := by
    ext y x
    simp only [paid,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ live,one_mul]
  rw [unscaled,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,← Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]

variable {X : MixedMatrixWord} (input : MarkedOwnerCut X)
  {I : Type} [Fintype I] [DecidableEq I] {p : Fin input.length → R.PortCurrent}

/-- Split the actual projector on the specified native current cut. -/
abbrev chartOf (A : NativePacketCut R embed input.shores p I) : Σ W : C, Chart R embed W I := by
  let label : Placement R X X := ⟨input,input,p,p,A.projector⟩
  let normal := normalized (embed := embed) label (embed (A.projectorScale : P.field.K))
  let measured := A.chart.submatrix (input.numbering Y) id
  have isometry : measuredᴴ * measured = 1 := by
    dsimp only [measured]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    exact A.isometry
  have projection : MixedMatrixCategory.read normal = measured * measuredᴴ := by
    have paid : label.marked.table.map embed = embed (A.projectorScale : P.field.K) •
        (A.chart * (1 : Matrix I I ℂ) * A.chartᴴ) := by
      simpa only [Matrix.mul_one] using A.projectorRead
    have exactRead := normalized_read label A.chart A.chart (1 : Matrix I I ℂ) _
      ((map_ne_zero embed).mpr A.projectorScale.ne_zero) paid
    simpa only [normal,label,measured,Matrix.mul_one] using exactRead
  have idempotent : normal ≫ normal = normal := by
    apply MixedMatrixCategory.read_injective
    change MixedMatrixCategory.read normal * MixedMatrixCategory.read normal = _
    rw [projection,Matrix.mul_assoc measured,← Matrix.mul_assoc measuredᴴ measured,isometry,Matrix.one_mul]
  let W : C := ⟨⟨X⟩,normal,idempotent⟩
  exact ⟨W,⟨measured,isometry,projection⟩⟩

section PlacedHom

variable {A B : Category R embed} (a : MarkedOwnerCut A.X.word) (b : MarkedOwnerCut B.X.word)
  {J : Type} [Fintype J] [DecidableEq J] {x : Fin a.length → R.PortCurrent} {y : Fin b.length → R.PortCurrent}
  {S : NativePacketCut R embed a.shores x I} {T : NativePacketCut R embed b.shores y J} {f : Matrix J I ℂ}

/-- Cut the literal native rectangle with its two supplied occupied
idempotents. The generator keeps the actual source and target currents. -/
def paidHom (paid : S.PaidMap T f) : A ⟶ B := by
  let h := normalized (embed := embed) ⟨a,b,x,y,paid.placed⟩ (S.multiplier T paid.scale)
  refine ⟨A.p ≫ h ≫ B.p,?_⟩
  calc
    _ = (A.p ≫ A.p) ≫ h ≫ (B.p ≫ B.p) := by simp only [Category.assoc]
    _ = _ := by rw [A.idem,B.idem]

/-- On the same original occupied charts the paid morphism reads its
exact native matrix, using the original gauge ratio and field factor. -/
theorem paidHom_read (paid : S.PaidMap T f) (source : Chart R embed A I) (target : Chart R embed B J)
    (first : source.matrix = S.chart.submatrix (a.numbering Y) id)
    (last : target.matrix = T.chart.submatrix (b.numbering Y) id) :
    source.read target (paidHom a b paid) = f := by
  let label : Placement R A.X.word B.X.word := ⟨a,b,x,y,paid.placed⟩
  have live : S.multiplier T paid.scale ≠ 0 := mul_ne_zero ((map_ne_zero embed).mpr paid.scale.ne_zero)
    (T.gauge / S.gauge).ne_zero
  have measured : MixedMatrixCategory.read (normalized (embed := embed) label (S.multiplier T paid.scale)) =
      target.matrix * f * source.matrixᴴ := by
    rw [first,last]
    exact normalized_read label S.chart T.chart f _ live paid.read
  change target.matrixᴴ * ((fullRead R embed (𝟙 B) *
      MixedMatrixCategory.read (normalized (embed := embed) label (S.multiplier T paid.scale))) *
      fullRead R embed (𝟙 A)) * source.matrix = _
  rw [source.projector,target.projector,measured]
  calc
    _ = (target.matrixᴴ * target.matrix) * (target.matrixᴴ * target.matrix) * f *
        (source.matrixᴴ * source.matrix) * (source.matrixᴴ * source.matrix) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [source.isometry,target.isometry,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

end PlacedHom

end SymPlGH.TwoSorted.NativeOccupiedCut
