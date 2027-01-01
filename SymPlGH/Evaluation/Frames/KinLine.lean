module

public import SymPlGH.Evaluation.Frames.KinRegular

/-!
# The physical rule of a code of width one

See Lemmas 13.19 and 17.6 and Theorem 13.16: when the copy basis of the
code `K` of the first opening has one vector, the vacuum `e₀` spans `K`, and the literal code
category has one point. A literal map `M` is then realized by the copy-basis inclusion alone,
`phys M = ι_Y M ι_X†` (`CopyCoordinates.lineRule`): every literal generator is the copy-basis
compression of its physical counterpart (the product, the unit, the vacuum and the self-passage
of `K` all have the single coordinate `1`), and the crossing of two pair words compressed to the
copy basis is the literal flip (`CopyCoordinates.wordCross_line`, from the two hexagons). With the
rule of width at least two (`CopyCoordinates.exists_codeRealization`), every copy basis realizes its
literal code category (`CopyCoordinates.exists_codeRealization_copy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open WordOpening SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

local notation "L[" w "]" => Word.Index (fun _ : Bool => 1) w

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) (hk : B.k = 1)

local notation "K₁" => CopyCoordinates.reindex B 1 hk

/-- For a code of width one, the named point is its only basis vector. -/
theorem point_line : Kin.point = (K₁).e (0 : Fin 1) := by
  obtain ⟨a, ha⟩ := B.exists_point_eq
  rw [ha]
  change B.e a = B.e (Fin.cast hk.symm 0)
  congr 1
  ext
  have := a.isLt
  simp only [Fin.val_cast, Fin.val_zero]
  omega

/-- For a code of width one, the self-passage is the trivial swap. -/
theorem selfPassage_line : (K₁).selfPassage = ofEquiv (Equiv.prodComm (Fin 1) (Fin 1)) := by
  have col := (K₁).selfPassage_point_column (B.point_line hk) (0 : Fin 1)
  ext ⟨(i : Fin 1), (j : Fin 1)⟩ ⟨(i' : Fin 1), (j' : Fin 1)⟩
  have h := congrFun (congrFun col ((0 : Fin 1), (0 : Fin 1))) ()
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim i' 0, Subsingleton.elim j' 0]
  have h' : (K₁).selfPassage ((0 : Fin 1), (0 : Fin 1)) ((0 : Fin 1), (0 : Fin 1)) = 1 := by
    simpa [Matrix.mul_apply, Matrix.single_apply, Fintype.sum_prod_type] using h
  rw [h']
  rfl

/-- For a code of width one, the coordinate multiplication is the literal multiplication. -/
theorem coordMul_line :
    (K₁).coordMul = (codeGenRead (0 : Fin 1) CodeGen.mul : Word.Mat (fun _ => 1) _ _) := by
  rw [coordMul_eq]
  ext (i : Fin 1) ⟨(a : Fin 1), (b : Fin 1)⟩
  change star (coordinateCopy (C := Fin 1) (a, b) i) = if a = i ∧ b = i then 1 else 0
  simp only [coordinateCopy, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- For a code of width one, the word crossing of two letters is the swap. -/
theorem wordCross_line_letters (a b : Bool) :
    B.wordCross hk (.letter a) (.letter b) = ofEquiv (Equiv.prodComm L[.letter a] L[.letter b]) :=
  B.selfPassage_line hk

/-- For a code of width one, the word crossing being the swap passes to `X` against `Y ⊗ Z`. -/
theorem wordCross_line_step_right (X Y Z : Word Bool)
    (hY : B.wordCross hk X Y = ofEquiv (Equiv.prodComm L[X] L[Y]))
    (hZ : B.wordCross hk X Z = ofEquiv (Equiv.prodComm L[X] L[Z])) :
    B.wordCross hk X (.tensor Y Z) = ofEquiv (Equiv.prodComm L[X] (L[Y] × L[Z])) := by
  calc B.wordCross hk X (.tensor Y Z)
      = (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]))ᴴ * (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) *
          B.wordCross hk X (.tensor Y Z) * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z])) *
          (ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]))ᴴ := (ofEquiv_conj_cancel _ _ _).symm
    _ = (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]))ᴴ * (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) *
          ofEquiv (Equiv.prodComm L[X] (L[Y] × L[Z])) * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z])) *
          (ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]))ᴴ := by
        rw [B.wordCross_hexagon hk X Y Z, hY, hZ, literal_hexagon]
    _ = _ := ofEquiv_conj_cancel _ _ _

/-- For a code of width one, the word crossing being the swap passes to `X ⊗ Y` against `Z`. -/
theorem wordCross_line_step_left (X Y Z : Word Bool)
    (hX : B.wordCross hk X Z = ofEquiv (Equiv.prodComm L[X] L[Z]))
    (hY : B.wordCross hk Y Z = ofEquiv (Equiv.prodComm L[Y] L[Z])) :
    B.wordCross hk (.tensor X Y) Z = ofEquiv (Equiv.prodComm (L[X] × L[Y]) L[Z]) := by
  calc B.wordCross hk (.tensor X Y) Z
      = (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm)ᴴ * (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm *
          B.wordCross hk (.tensor X Y) Z * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm) *
          (ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm)ᴴ := (ofEquiv_conj_cancel _ _ _).symm
    _ = (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm)ᴴ * (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm *
          ofEquiv (Equiv.prodComm (L[X] × L[Y]) L[Z]) * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm) *
          (ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm)ᴴ := by
        rw [B.wordCross_hexagon_rev hk X Y Z, hX, hY, literal_hexagon_rev]
    _ = _ := ofEquiv_conj_cancel _ _ _

/-- For a code of width one, the word crossing of a letter with every word is the swap. -/
theorem wordCross_line_letter (a : Bool) :
    ∀ Y : Word Bool, B.wordCross hk (.letter a) Y = ofEquiv (Equiv.prodComm L[.letter a] L[Y])
  | .empty => B.wordCross_empty_right hk (.letter a)
  | .letter b => B.wordCross_line_letters hk a b
  | .tensor Y Z => B.wordCross_line_step_right hk (.letter a) Y Z
      (wordCross_line_letter a Y) (wordCross_line_letter a Z)

/-- **On one point the crossing of two pair words is the literal flip** in copy coordinates. -/
theorem wordCross_line :
    ∀ X Y : Word Bool, B.wordCross hk X Y = ofEquiv (Equiv.prodComm L[X] L[Y])
  | .empty, Y => B.wordCross_empty_left hk Y
  | .letter a, Y => B.wordCross_line_letter hk a Y
  | .tensor X₁ X₂, Y => B.wordCross_line_step_left hk X₁ X₂ Y
      (wordCross_line X₁ Y) (wordCross_line X₂ Y)

local notation "Lit₁" => ordinary 1 (CodeGen 1) (codeGenRead (0 : Fin 1))

/-- **Every literal map on one point is a copy-basis compression of a generated map.** -/
theorem lit_line_physGen (X Y : Word Bool) : (Lit₁).homSpan X Y ≤ (K₁).physGen X Y := by
  refine (Lit₁).homSpan_le (K₁).physGen ?_ (K₁).physGen_one (K₁).physGen_assoc (K₁).physGen_unitL
    (K₁).physGen_unitR (fun hg hh => (K₁).physGen_comp hg hh) (fun hg hh => (K₁).physGen_tensor hg hh)
    (fun hg => (K₁).physGen_adjoint hg) X Y
  intro X Y g
  cases g with
  | given g =>
    cases g with
    | mul =>
      change (codeGenRead (0 : Fin 1) CodeGen.mul : Word.Mat (fun _ => 1) _ _) ∈ _
      rw [← B.coordMul_line hk]
      exact (K₁).physGen_mul true true true
    | unit => exact (K₁).physGen_unit true
    | point =>
      exact (K₁).physGen_point (B.point_line hk) true
  | coev b =>
    have h := (K₁).physGen_comp ((K₁).physGen_unit b) ((K₁).physGen_adjoint ((K₁).physGen_mul b (!b) b))
    suffices e : (Lit₁).read (Std.coev b) = (K₁).coordMulᴴ * (K₁).coordUnit by rw [e]; exact h
    ext ⟨(i : Fin 1), (j : Fin 1)⟩ u
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [B.coordMul_line hk]
    change (Matrix.of fun (p : Fin 1 × Fin 1) (_ : Unit) => if p.1 = p.2 then (1 : ℂ) else 0) (0, 0) u =
      ((Matrix.of fun (i : Fin 1) (p : Fin 1 × Fin 1) => if p.1 = i ∧ p.2 = i then (1 : ℂ) else 0)ᴴ *
        Matrix.of fun (_ : Fin 1) (_ : Unit) => (1 : ℂ)) (0, 0) u
    simp [Matrix.mul_apply]
  | ev b =>
    have h := (K₁).physGen_comp ((K₁).physGen_mul (!b) b b) ((K₁).physGen_adjoint ((K₁).physGen_unit b))
    suffices e : (Lit₁).read (Std.ev b) = (K₁).coordUnitᴴ * (K₁).coordMul by rw [e]; exact h
    ext u ⟨(i : Fin 1), (j : Fin 1)⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [B.coordMul_line hk]
    change (Matrix.of fun (_ : Unit) (p : Fin 1 × Fin 1) => if p.1 = p.2 then (1 : ℂ) else 0) u (0, 0) =
      ((Matrix.of fun (_ : Fin 1) (_ : Unit) => (1 : ℂ))ᴴ *
        Matrix.of fun (i : Fin 1) (p : Fin 1 × Fin 1) => if p.1 = i ∧ p.2 = i then (1 : ℂ) else 0) u (0, 0)
    simp [Matrix.mul_apply]
  | flip a b =>
    have h := (K₁).physGen_flip a b
    rw [B.selfPassage_line hk] at h
    exact h

/-- **The physical rule on one point**: `phys M = ι_Y M ι_X†`. -/
def lineRule : PhysicalRule Kin 1 (0 : Fin 1) where
  phys {X Y} M _ := B.kinIota hk Y * M * (B.kinIota hk X)ᴴ
  phys_mem M hM := B.lit_line_physGen hk _ _ hM
  phys_comp {X Y Z} M N hM hN := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.kinIota hk Y)ᴴ, B.kinIota_isometry, Matrix.one_mul]
  phys_tensor hM hN := by
    rw [kinIota_tensor, kinIota_tensor, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
  phys_adjoint hM := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  phys_one X := by rw [Matrix.mul_one, kinIota_range]
  phys_assoc X Y Z hM := by rw [B.kinIota_assoc, Matrix.mul_assoc, B.kinIota_range]
  phys_unitL X hM := by rw [B.kinIota_unitL, Matrix.mul_assoc, B.kinIota_range]
  phys_unitR X hM := by rw [B.kinIota_unitR, Matrix.mul_assoc, B.kinIota_range]
  phys_cross X Y hM := by
    rw [← B.wordCross_line hk X Y, ← B.cross_kinIota hk X Y, Matrix.mul_assoc, B.kinIota_range]
    rfl
  phys_mul hM := by
    rw [← B.coordMul_line hk]
    change (K₁).iota * (K₁).coordMul * ((K₁).iota ⊗ₖ (K₁).iota)ᴴ = Kin.mul
    rw [← (K₁).mul_iota, Matrix.mul_assoc, (K₁).iotaiota_range]
    conv_lhs => rw [← Kin.mul_support]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Kin.code_idem, Kin.mul_support]
  phys_unit hM := by
    change (K₁).iota * (K₁).coordUnit * (1 : Matrix Unit Unit ℂ)ᴴ = Kin.unit
    rw [Matrix.conjTranspose_one, Matrix.mul_one, ← (K₁).unit_eq_iota]
  phys_point hM := by
    rw [B.point_line hk]
    ext x u
    simp only [kinIota, iotaWord, Matrix.conjTranspose_one, Matrix.mul_one]
    erw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 1) (fun b _ hb => by simp [codeGenRead, hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [codeGenRead, Matrix.of_apply, ↓reduceIte, mul_one]
    rfl

include hk in
/-- **The literal code category is realized on one point.** -/
theorem exists_codeRealization_line : Nonempty (CodeRealization Φ Kin 1 (0 : Fin 1)) :=
  ⟨(B.lineRule hk).realization⟩

/-- **Every copy basis realizes its literal code category** (Theorem 13.16): for the copy
basis of the code `K` of the first opening, of size `B.k`, some slot `x₀` carries the code letter to
`K` by a braided central functor, unitary for the daggers, with literal passage. -/
theorem exists_codeRealization_copy : ∃ x₀ : Fin B.k, Nonempty (CodeRealization Φ Kin B.k x₀) := by
  obtain ⟨a, _⟩ := B.exists_point_eq
  suffices h : ∀ k (hk : B.k = k), ∃ x₀ : Fin k, Nonempty (CodeRealization Φ Kin k x₀) from h _ rfl
  intro k hk
  match k, hk with
  | 0, hk => exact (Fin.cast hk a).elim0
  | 1, hk => exact ⟨0, B.exists_codeRealization_line hk⟩
  | n + 2, hk => exact B.exists_codeRealization hk

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
