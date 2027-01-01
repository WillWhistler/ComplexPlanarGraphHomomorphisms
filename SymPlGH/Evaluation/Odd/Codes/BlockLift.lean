module

public import SymPlGH.Evaluation.Odd.Codes.BlockChartMatrices
public import SymPlGH.Evaluation.Odd.Selection.BlockAlgebra
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The lift of a graded block of the vacuum and its laws from the matching cut (Section 27)

Lemma 15.16 (every structural map of the symmetric family at the matching cut lifts to the transported objects
over the chains, naturally for the passages through `W` and `W^v`; an equation between such lifted maps holds
when it holds at the matching cut, since both sides intertwine the passage through `eW` and tensoring with
`eW` is faithful; at the matching cut it may be checked for arrows of the symmetric family), Lemma 15.17 (the
graded-simple blocks of the vacuum, of one dimension, with the standard trace; the lift of the block `B_i` at
`c` on the whole reference `R`), Section 15 (`H_Y` is graded-simple in every verifying component under `p`,
the algebra being read in the fibre through the two block charts of Lemma 15.17 and the graded product chart
of Lemma 15.21).

`BlockCutLift N B E A a`: a member `T` of the symmetric neutral family with a product and a unit natural for its
passages through the letters (the lifted structure maps of the graded block `B_a = A.blockAlgebra a`), on a neutral
object, with a letter reaching every point from the cut `E`, read at every point of `E` through unitary coordinates
`U_α` onto the coordinates of `B_a`: the product as the product of `B_a`, the unit as its unit and the self-crossing
of `T` as the super flip of its parity (`B_a` is the corner `z_a C_0 z_a` of the graded matching cut through
`blockEmbed`, with the matrix product, the unit `z_a` and the adjoint). Every law below is an equation between maps
of neutral objects both of whose sides intertwine the cabled passages through the reaching letter, so it holds by
the checking rule `BlockReading.eq_of_cut`, as `CutLift.family` does for the codes:

* `mul_assoc`, `unit_mul`, `mul_unit`: `T` is an algebra;
* `loop`, `unitNorm`: the loops `μ^† μ = τ(1)`, `η η^† = τ(1)` of the standard block (`τ(1) = d_B^{1/2}`);
* `sep`: the separability equation `sepMorW μ η c = c₀ η^† η` with the self-crossing `c` of `T`: the chart of
  Lemma 15.21 is invertible at the cut, `B_a` being graded-simple, and the equation is carried by the lift.

The separability morphism read at a point is the separability expression of the readings of the product, the unit
and the crossing (`BlockReading.read_sepMorW`); in the coordinates of a block it is the separability operator of
the block (`chart_sep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

namespace BlockReading

variable {B : BlockReading d}

/-- The unit column has norm one. -/
theorem unitCol_adj_mul (α : B.Pt) :
    (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)))ᴴ *
      (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))) = 1 := by
  have e := B.unitIdx α
  have : Unique (B.idx (𝟙_ C) α α) := e.unique
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst hij
  simp [Matrix.mul_apply]

/-- **The separability morphism read at a point** of a neutral object: the separability expression of the
readings of the product, the unit and the crossing. -/
theorem read_sepMorW {X : C} (hX : B.neutral X) (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X)
    (α : B.Pt) : B.read (sepMorW d m η c) α α = sepExpr (B.mulAt m α) (B.unitAt η α) (B.crossAt c α) := by
  have hXX := B.neutral_tensor hX hX
  have c1 := B.cmpL_iso hX X α α
  have c3 := B.cmpL_iso hX (X ⊗ X) α α
  have c4 := B.cmpL_iso hXX X α α
  have c5 := B.cmpL_iso B.neutral_unit X α α
  unfold sepMorW
  simp only [B.read_comp]
  rw [B.read_whiskerRight _ X B.neutral_unit hXX, B.read_whiskerLeft X _ hX, B.read_assocL X hX hX,
    ← d.adjoint_leftUnitor, B.read_adjoint, B.read_leftUnitor, B.read_comp, B.read_comp, B.read_adjoint,
    read_mul_eq hX m α, read_cross_eq hX hX c α, read_unit_eq η α]
  have hL : ∀ (ru : Matrix (B.idx X α α) (B.idx (𝟙_ C) α α) ℂ),
      (ru ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) *
        (Matrix.of (fun (x : B.idx X α α) (p : B.idx (𝟙_ C) α α × B.idx X α α) =>
          if p.2 = x then (1 : ℂ) else 0))ᴴ =
      insertLeftUnit (ru * Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))) :=
    fun ru => kron_mul_unitCol ru _ rfl
  simp only [sepExpr, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    BlockReading.iso_cancel c1, BlockReading.iso_cancel c3, BlockReading.iso_cancel c4,
    BlockReading.iso_cancel c5, BlockReading.kron_mul_kron_assoc, Matrix.mul_one, c1]
  congr 3
  rw [show ((B.mulAt m α)ᴴ * (B.unitAt η α *
        (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)))ᴴ)) ⊗ₖ
        (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ) =
      ((B.mulAt m α)ᴴ ⊗ₖ (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) *
        ((B.unitAt η α * (Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ)))ᴴ) ⊗ₖ
          (1 : Matrix (B.idx X α α) (B.idx X α α) ℂ)) by rw [← mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hL, Matrix.mul_assoc, unitCol_adj_mul, Matrix.mul_one]

end BlockReading

/-- **The lift of a graded block of the vacuum, read at the matching cut** (Section 15 and Lemma 15.17): the lifted
product and unit of `B_a = A.blockAlgebra a` on a member of the symmetric neutral family, natural for its passages
through the letters, on a neutral object, with a letter reaching every point from the cut `E`, read at the points of
`E` through unitary coordinates onto the coordinates of `B_a` as the product, the unit and the super flip of `B_a`. -/
structure BlockCutLift (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (E : Set B.Pt) (A : SuperCutAlgebra) (a : Fin A.superBlocks.r) where
  /-- The lifted block, a member of the symmetric neutral family. -/
  mem : N.ι
  mul : N.obj mem ⊗ N.obj mem ⟶ N.obj mem
  unit : 𝟙_ C ⟶ N.obj mem
  mul_actual : mul ∈ act.actual
  unit_actual : unit ∈ act.actual
  /-- The lifted product is natural for the passages through the letters. -/
  letter_mul : ∀ b, (mul ▷ letter b) ≫ (N.letterPassage mem b).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage mem b).map) ≫ (α_ _ _ _).inv ≫
      ((N.letterPassage mem b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul)
  /-- The lifted unit is natural for the passages through the letters. -/
  letter_unit : ∀ b, (λ_ _).inv ≫ (unit ▷ letter b) ≫ (N.letterPassage mem b).map =
    (ρ_ _).inv ≫ (_ ◁ unit)
  /-- The lift sits on a neutral object. -/
  neutral : B.neutral (N.obj mem)
  /-- A letter reaching every point from the cut. -/
  wire : Λ
  reaches : B.CutReaches (letter wire) E
  /-- Coordinates of the block of the lift at the points of the cut. -/
  U : ∀ α : B.Pt, Matrix (B.idx (N.obj mem) α α) (Fin (A.blockAlgebra a).N) ℂ
  U_iso : ∀ α ∈ E, (U α)ᴴ * U α = 1
  U_coiso : ∀ α ∈ E, U α * (U α)ᴴ = 1
  /-- At the cut the lifted product reads as the product of the block. -/
  read_mul : ∀ α ∈ E, B.mulAt mul α = chartMul (A.blockAlgebra a) (U α)
  /-- At the cut the lifted unit reads as the unit of the block. -/
  read_unit : ∀ α ∈ E, B.unitAt unit α = chartUnit (A.blockAlgebra a) (U α)
  /-- At the cut the self-crossing of the lift reads as the super flip of the parity of the block. -/
  read_cross : ∀ α ∈ E, B.crossAt (N.cross mem mem).map α = chartFlip (A.blockAlgebra a) (U α)

namespace BlockCutLift

open SymPlGH.Evaluation.Odd.Structure.Passage

variable {N : SymmetricNeutralFamily act letter} {B : BlockReading d} {E : Set B.Pt}
  {A : SuperCutAlgebra} {a : Fin A.superBlocks.r} (L : BlockCutLift N B E A a)

/-- The passage of the lifted block through the reaching letter. -/
abbrev P : Passage d (N.obj L.mem) (letter L.wire) := N.letterPassage L.mem L.wire

/-- The multiplication of the lifted block intertwines the passages of the matching cut. -/
theorem hm : Intertwines (L.P.tensorLeft L.P) L.P L.mul :=
  intertwines_of_mul_square (L.letter_mul L.wire)

/-- The unit of the lifted block intertwines the passages of the matching cut. -/
theorem hu : Intertwines (ofUnit (letter L.wire)) L.P L.unit :=
  intertwines_of_unit_square (L.letter_unit L.wire)

/-- The crossing of the lifted block with itself intertwines the passages of the matching cut. -/
theorem hc : Intertwines (L.P.tensorLeft L.P) (L.P.tensorLeft L.P) (N.cross L.mem L.mem).map :=
  N.cross_passage L.mem L.mem L.wire

/-- **The lifted block is associative.** -/
theorem mul_assoc : (L.mul ▷ N.obj L.mem) ≫ L.mul = (α_ _ _ _).hom ≫ (N.obj L.mem ◁ L.mul) ≫ L.mul :=
  B.eq_of_cut (B.neutral_tensor (B.neutral_tensor L.neutral L.neutral) L.neutral) L.neutral
    ((L.hm.whiskerRight L.P).comp L.hm)
    ((Intertwines.assoc_hom L.P L.P L.P).comp ((Intertwines.whiskerLeft L.P L.hm).comp L.hm))
    L.reaches fun α hα => BlockReading.cut_assoc L.neutral L.mul α (by
      rw [L.read_mul α hα]; exact chart_assoc (L.U_iso α hα))

/-- **The left unit law of the lifted block.** -/
theorem unit_mul : (λ_ _).inv ≫ (L.unit ▷ N.obj L.mem) ≫ L.mul = 𝟙 (N.obj L.mem) :=
  B.eq_of_cut L.neutral L.neutral
    ((Intertwines.leftUnitor_inv L.P).comp ((L.hu.whiskerRight L.P).comp L.hm))
    (Intertwines.id L.P) L.reaches fun α hα => BlockReading.cut_unit_mul L.neutral L.mul L.unit α (by
      rw [L.read_mul α hα, L.read_unit α hα]; exact chart_unit_left (L.U_iso α hα) (L.U_coiso α hα))

/-- **The right unit law of the lifted block.** -/
theorem mul_unit : (ρ_ _).inv ≫ (N.obj L.mem ◁ L.unit) ≫ L.mul = 𝟙 (N.obj L.mem) :=
  B.eq_of_cut L.neutral L.neutral
    ((Intertwines.rightUnitor_inv L.P).comp ((Intertwines.whiskerLeft L.P L.hu).comp L.hm))
    (Intertwines.id L.P) L.reaches fun α hα => BlockReading.cut_mul_unit L.neutral L.mul L.unit α (by
      rw [L.read_mul α hα, L.read_unit α hα]; exact chart_unit_right (L.U_iso α hα) (L.U_coiso α hα))

/-- **The loop of the lifted product** (Section 15): `μ^† μ = τ(1) = d_B^{1/2}`. -/
theorem loop : d.adjoint L.mul ≫ L.mul = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • 𝟙 (N.obj L.mem) :=
  B.eq_of_cut L.neutral L.neutral (L.hm.adjoint.comp L.hm) ((Intertwines.id L.P).smul _) L.reaches
    fun α hα => by
      rw [B.read_comp, B.read_adjoint, B.read_smul, B.read_id, BlockReading.read_mul_eq L.neutral,
        conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (B.cmpL (N.obj L.mem) (N.obj L.mem) α α)ᴴ, B.cmpL_iso L.neutral _ α α,
        Matrix.one_mul, L.read_mul α hα,
        chart_loop (L.U_iso α hα) (L.U_coiso α hα) (A.blockAlgebra_gradedSimple a) (A.blockAlgebra_standard a),
        FinSuperStarAlgebra.τ_u_eq_loopValue]

/-- **The squared norm of the lifted unit** (Section 15): `η η^† = τ(1) = d_B^{1/2}`. -/
theorem unitNorm : L.unit ≫ d.adjoint L.unit = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • 𝟙 (𝟙_ C) :=
  B.eq_of_cut B.neutral_unit B.neutral_unit (L.hu.comp L.hu.adjoint)
    ((Intertwines.id (ofUnit (letter L.wire))).smul _) L.reaches fun α hα =>
      BlockReading.cut_unit_norm L.unit α _ (by
        rw [L.read_unit α hα, chart_unitNorm (L.U_iso α hα), FinSuperStarAlgebra.τ_u_eq_loopValue])

/-- **The separability equation of the lifted block** (Lemma 15.17: the algebra of a selected piece is
graded-simple in every verifying component, read in the fibre through the block charts of Lemma 15.17 and the
graded product chart of Lemma 15.21): with the self-crossing of the lift, the separability morphism is a
multiple of the projection onto the unit, the block being graded-simple at the cut. -/
theorem sep : ∃ c : ℂ, sepMorW d L.mul L.unit (N.cross L.mem L.mem).map = c • (d.adjoint L.unit ≫ L.unit) := by
  obtain ⟨c, hcB⟩ := FinSuperStarAlgebra.gradedSimple_iff_sep.mp (A.blockAlgebra_gradedSimple a)
  refine ⟨c, B.eq_of_cut L.neutral L.neutral
    ((Intertwines.leftUnitor_inv L.P).comp (((L.hu.comp L.hm.adjoint).whiskerRight L.P).comp
      ((Intertwines.assoc_hom L.P L.P L.P).comp ((Intertwines.whiskerLeft L.P (L.hc.comp L.hm)).comp L.hm))))
    ((L.hu.adjoint.comp L.hu).smul c) L.reaches fun α hα => ?_⟩
  rw [BlockReading.read_sepMorW L.neutral, L.read_mul α hα, L.read_unit α hα, L.read_cross α hα,
    chart_sep_eq (L.U_iso α hα) (L.U_coiso α hα) hcB, B.read_smul, B.read_comp, B.read_adjoint,
    BlockReading.read_unit_eq L.unit α, L.read_unit α hα, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (Matrix.of _), BlockReading.unitCol_adj_mul, Matrix.one_mul]

end BlockCutLift

end SymPlGH.Evaluation.Odd.Codes
