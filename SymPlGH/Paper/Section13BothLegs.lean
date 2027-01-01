module

public import SymPlGH.Paper.Section13LabelWirePasses
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrierCable

/-!
# Lemma 14.27 (both legs)

Let a wire `V` (colours `I`) pass a wire or string `X` by a passage `h` with the entries
`h_{x'x}` (the blocks `passageBlock h x' x`, projections on `X`). The map of both legs is
`T^X = (h ⊗ 1)(1 ⊗ h)` (`successiveCablePassage h h`); for a matrix `Z` of `V` it acts as
`T^X (Z ⊗ ξ) = ∑_{x', z'} T_Z(x', z') ξ ⊗ e_{x'} e_{z'}^*` with
`T_Z(x', z') = ∑_{x, z} Z(x, z) h_{x'x} h_{z'z}` (`bothLegsEntry`). Then:

* (i) `bothLegsEntry_mul`: `T_{Z Z'}(x', z') = ∑_v T_Z(x', v) T_{Z'}(v, z')`;
* (ii) `bothLegs_cableString`: for a string of two wires, `T^{X X'} = (1 ⊗ T^{X'})(T^X ⊗ 1)`;
* (iii) `bothLegs_natural`: if `f : X → X'` commutes with the passages of `V`, then
  `T^{X'} (1 ⊗ f) = (f ⊗ 1) T^X`;
* (iv) `bothLegs_restrict_natural`: a map between strings that commutes with the passages of `V`
  commutes with the passages of the label wire of `V` of Corollary 13.8(a), the restrictions
  `(1 ⊗ B^*) T^X (B ⊗ 1)` of `T^X` through the chart `B` of the atoms (`restrictToAtoms`).

A map `f : X → X'` commutes with the passages `h`, `h'` of `V` through `X`, `X'` when
`h' (1 ⊗ f) = (f ⊗ 1) h` (`CommutesWithPassages`), equivalently when `f` intertwines their entries
(`commutesWithPassages_iff_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.BothLegs

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **A map commutes with the passages**: `h' (1 ⊗ f) = (f ⊗ 1) h` for the passages `h`, `h'` of the
wire `V` (colours `I`) through `X`, `X'` and a map `f : X → X'`. -/
def CommutesWithPassages {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (h : Matrix (X × I) (I × X) ℂ) (h' : Matrix (X' × I) (I × X') ℂ) (f : Matrix X' X ℂ) : Prop :=
  h' * ((1 : Matrix I I ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix I I ℂ)) * h

/-- A map commutes with two passages exactly when it intertwines their entries. -/
theorem commutesWithPassages_iff_blocks {U X X' : Type} [Fintype U] [DecidableEq U] [Fintype X]
    [DecidableEq X] [Fintype X'] [DecidableEq X'] (h : Matrix (X × U) (U × X) ℂ)
    (h' : Matrix (X' × U) (U × X') ℂ) (f : Matrix X' X ℂ) :
    h' * ((1 : Matrix U U ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix U U ℂ)) * h ↔
      ∀ a b, passageBlock h' a b * f = f * passageBlock h a b := by
  have left : ∀ y' a b y, (h' * ((1 : Matrix U U ℂ) ⊗ₖ f)) (y', a) (b, y) =
      (passageBlock h' a b * f) y' y := by
    intro y' a b y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      passageBlock]
    rw [Finset.sum_comm]
    simp
  have right : ∀ y' a b y, ((f ⊗ₖ (1 : Matrix U U ℂ)) * h) (y', a) (b, y) =
      (f * passageBlock h a b) y' y := by
    intro y' a b y
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      passageBlock]
  constructor
  · intro e a b
    ext y' y
    rw [← left, ← right, e]
  · intro e
    ext ⟨y', a⟩ ⟨b, y⟩
    rw [left, right, e]

/-- The entry `T_Z(x', z') = ∑_{x, z} Z(x, z) h_{x'x} h_{z'z}` of the map of both legs applied to a
matrix `Z` of the wire. -/
def bothLegsEntry {X : Type} [Fintype X] [DecidableEq X] (h : Matrix (X × I) (I × X) ℂ)
    (Z : Matrix I I ℂ) (x' z' : I) : Matrix X X ℂ :=
  ∑ x, ∑ z, Z x z • passageBlock (successiveCablePassage h h) (x', z') (x, z)

/-- `T^X (Z ⊗ ξ) = ∑_{x', z'} T_Z(x', z') ξ ⊗ e_{x'} e_{z'}^*`: the map of both legs, applied to the
matrix `Z` and the vector `ξ`, has at `(η, (x', z'))` the entry `(T_Z(x', z') ξ)(η)`. -/
theorem bothLegsEntry_apply {X : Type} [Fintype X] [DecidableEq X] (h : Matrix (X × I) (I × X) ℂ)
    (Z : Matrix I I ℂ) (ξ : X → ℂ) (η : X) (x' z' : I) :
    (successiveCablePassage h h *ᵥ (fun p : (I × I) × X => Z p.1.1 p.1.2 * ξ p.2)) (η, (x', z')) =
      (bothLegsEntry h Z x' z' *ᵥ ξ) η := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bothLegsEntry, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, passageBlock, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, x1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- **Lemma 14.27(i)**: for the entries of a magic unitary `h` (block projections, orthogonal along
rows and columns, with row and column sums `1`) and two matrices `Z`, `Z'` of the wire,
`T_{Z Z'}(x', z') = ∑_v T_Z(x', v) T_{Z'}(v, z')`. -/
theorem bothLegsEntry_mul {X : Type} [Fintype X] [DecidableEq X] {h : Matrix (X × I) (I × X) ℂ}
    (blocks : CheckerboardBlockProjections h) (Z Z' : Matrix I I ℂ) (x' z' : I) :
    bothLegsEntry h (Z * Z') x' z' = ∑ v, bothLegsEntry h Z x' v * bothLegsEntry h Z' v z' := by
  -- `∑_v h_{v y} h_{v y'} = δ_{y y'}`
  have key : ∀ y y', ∑ v, passageBlock h v y * passageBlock h v y' =
      if y = y' then 1 else 0 := by
    intro y y'
    simp_rw [blocks.rowProduct]
    split_ifs with e
    · exact blocks.columnSum y
    · simp
  simp only [bothLegsEntry, passageBlock_successiveCablePassage]
  set B := passageBlock h with hB
  have FG : ∀ v, (∑ x, ∑ y, Z x y • (B x' x * B v y)) * (∑ y', ∑ z, Z' y' z • (B v y' * B z' z)) =
      ∑ y', ∑ z, ∑ x, ∑ y, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) := by
    intro v
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.mul_assoc]
  simp_rw [FG]
  have inner : ∀ x y y' z, ∑ v, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) =
      (Z x y * Z' y' z) • (B x' x * (if y = y' then 1 else 0) * B z' z) := by
    intro x y y' z
    rw [← key, ← Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.mul_assoc]
  have pick : ∀ x y' z, ∑ y, (Z x y * Z' y' z) • (B x' x * (if y = y' then 1 else 0) * B z' z) =
      (Z x y' * Z' y' z) • (B x' x * B z' z) := by
    intro x y' z
    rw [Finset.sum_eq_single y']
    · simp
    · intro y _ hy; simp [hy]
    · intro hy; exact absurd (Finset.mem_univ y') hy
  symm
  calc ∑ v, ∑ y', ∑ z, ∑ x, ∑ y, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z)))
      = ∑ y', ∑ v, ∑ z, ∑ x, ∑ y, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) :=
        Finset.sum_comm
    _ = ∑ y', ∑ z, ∑ v, ∑ x, ∑ y, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ z, ∑ x, ∑ v, ∑ y, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ z, ∑ x, ∑ y, ∑ v, (Z x y * Z' y' z) • (B x' x * (B v y * (B v y' * B z' z))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ z, ∑ x, (Z x y' * Z' y' z) • (B x' x * B z' z) := by
        simp_rw [inner, pick]
    _ = ∑ x, ∑ z, ∑ y', (Z x y' * Z' y' z) • (B x' x * B z' z) := by
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ x, ∑ z, (Z * Z' : Matrix I I ℂ) x z • (B x' x * B z' z) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]

/-- **Lemma 14.27(ii)**: the wire passes a string one wire after the other, so for a string of two
wires the map of both legs is `T^{X X'} = (1 ⊗ T^{X'})(T^X ⊗ 1)`. -/
theorem bothLegs_cableString {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (h : Matrix (X × I) (I × X) ℂ) (h' : Matrix (X' × I) (I × X') ℂ) :
    successiveCablePassage (successiveCarrierPassage h h') (successiveCarrierPassage h h') =
      successiveCarrierPassage (successiveCablePassage h h) (successiveCablePassage h' h') :=
  Evaluation.Odd.Codes.successiveCable_successiveCarrier h h' h h'

/-- **Lemma 14.27(iii)**: if `f : X → X'` commutes with the passages of the wire, then
`T^{X'} (1 ⊗ f) = (f ⊗ 1) T^X`. -/
theorem bothLegs_natural {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {h : Matrix (X × I) (I × X) ℂ} {h' : Matrix (X' × I) (I × X') ℂ} {f : Matrix X' X ℂ}
    (hf : CommutesWithPassages h h' f) :
    successiveCablePassage h' h' * ((1 : Matrix (I × I) (I × I) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (I × I) (I × I) ℂ)) * successiveCablePassage h h := by
  have hb := (commutesWithPassages_iff_blocks h h' f).mp hf
  refine (commutesWithPassages_iff_blocks _ _ f).mpr fun a b => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc,
    hb, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

/-- **Lemma 14.27, its last assertion**: a map `f` between strings that commutes with the passages of the wire
commutes with the passages of its label wire that Corollary 13.8(a) provides, the restrictions of
the maps of both legs to the atoms of a split model `D` (any atom `root` for the chart). -/
theorem bothLegs_restrict_natural {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)
    (root : Fin D.blockCount) {h : Matrix (X × I) (I × X) ℂ} {h' : Matrix (X' × I) (I × X') ℂ}
    {f : Matrix X' X ℂ} (hf : CommutesWithPassages h h' f) :
    LabelWirePasses.restrictToAtoms D root (successiveCablePassage h' h') *
        ((1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ)) *
        LabelWirePasses.restrictToAtoms D root (successiveCablePassage h h) := by
  have T := bothLegs_natural hf
  set B := D.uniformAtomChart root
  simp only [LabelWirePasses.restrictToAtoms]
  have e1 : (B ⊗ₖ (1 : Matrix X' X' ℂ)) * ((1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ) ⊗ₖ f) =
      ((1 : Matrix (I × I) (I × I) ℂ) ⊗ₖ f) * (B ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : ((1 : Matrix X' X' ℂ) ⊗ₖ Bᴴ) * (f ⊗ₖ (1 : Matrix (I × I) (I × I) ℂ)) =
      (f ⊗ₖ (1 : Matrix (Fin D.blockCount) (Fin D.blockCount) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (successiveCablePassage h' h'), T,
    ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]
  rfl

end SymPlGH.Paper.BothLegs
