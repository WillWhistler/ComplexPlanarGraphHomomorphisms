module

public import SymPlGH.Paper.Section13CableOfPassage
public import SymPlGH.Paper.Section13LabelPassageBank
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Problem.Marked.MarkedConjugate
public import SymPlGH.Paper.Section13TransportedCommutant
public import SymPlGH.Paper.Section13LabelWireCode
public import SymPlGH.Core.UniformSplitAtomChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labels of a label wire pass every wire the label wire passes

Let the label wire `W` have the label set `I` and the code `D` of the theorem on the labels of a
wire (multiplicity one, one block size), with the atom chart `B` (the normalized minimal
projections of the commutant `𝒜` of the range of the least expectation, as vectors of `W ⊗ W`),
and let `T : W ⊗ W ⊗ X → X ⊗ W ⊗ W` be the passage of `W` through a wire `X` applied to both
factors.

`restricted_passage`: if `T` is unitary, keeps the range of the projection `Π` onto `𝒜`, respects
the product of matrices and carries the identity matrix across, then its restriction
`f = (1 ⊗ Bᴴ) T (B ⊗ 1)` is a passage of the label wire of `W` through `X` (block projections), with
`T (B ⊗ 1) = (1 ⊗ B) f`; and if moreover `T` and the passage `h` of `W` read the vector `1` alike
(`(1 ⊗ ev) T = h (ev ⊗ 1)`), the basis vector of the label whose projection fixes `1` passes
unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWirePasses

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.CableOfPassage
open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

section Atoms

variable {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) (root : Fin D.blockCount)

theorem atomChart_apply (x z : I) (a : Fin D.blockCount) :
    D.uniformAtomChart root (x, z) a = (D.atomColumnLength root)⁻¹ * D.codeAtom a x z := rfl

theorem atomLength_sq :
    D.atomColumnLength root * D.atomColumnLength root = (D.size root : ℂ) := by
  change (Real.sqrt (D.size root : ℝ) : ℂ) * (Real.sqrt (D.size root : ℝ) : ℂ) = _
  rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [Fintype X] [DecidableEq X] in
theorem matrixProduct_kronecker_apply {G : Type} [Fintype G] (K L : Matrix (I × I) G ℂ)
    (x z : I) (b c : G) :
    (matrixProduct I * (K ⊗ₖ L)) (x, z) (b, c) = ∑ y, K (x, y) b * L (y, z) c := by
  simp only [matrixProduct, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x₁ _ h => by simp [Ne.symm h]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y (fun x₃ _ h => by simp [Ne.symm h]) (by simp),
    Finset.sum_eq_single z (fun x₄ _ h => by simp [Ne.symm h]) (by simp)]
  simp

/-- The product of two atoms of the chart: `e_b e_c = α⁻¹ [b = c] e_b`. -/
theorem matrixProduct_atoms :
    matrixProduct I * (D.uniformAtomChart root ⊗ₖ D.uniformAtomChart root) =
      (D.atomColumnLength root)⁻¹ • (D.uniformAtomChart root * (coordinateCopy (C := Fin D.blockCount))ᴴ) := by
  ext ⟨x, z⟩ ⟨b, c⟩
  rw [matrixProduct_kronecker_apply]
  have prod := congrFun (congrFun (D.codeAtom_mul b c) x) z
  simp only [Matrix.mul_apply] at prod
  have rhs : ((D.atomColumnLength root)⁻¹ • (D.uniformAtomChart root *
      (coordinateCopy (C := Fin D.blockCount))ᴴ)) (x, z) (b, c) =
      (D.atomColumnLength root)⁻¹ * (if b = c then D.uniformAtomChart root (x, z) b else 0) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      coordinateCopy]
    congr 1
    by_cases h : b = c
    · subst h
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro a _
      have : ¬ ((b, c) = (a, a)) := fun e => h ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm)
      simp [this]
  rw [rhs]
  simp only [atomChart_apply]
  calc ∑ y, (D.atomColumnLength root)⁻¹ * D.codeAtom b x y *
        ((D.atomColumnLength root)⁻¹ * D.codeAtom c y z)
      = (D.atomColumnLength root)⁻¹ * ((D.atomColumnLength root)⁻¹ *
          ∑ y, D.codeAtom b x y * D.codeAtom c y z) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [prod]
        by_cases h : b = c
        · subst h; simp
        · simp [h]

/-- The identity matrix in the atom chart: `1 = α ∑_a e_a`. -/
theorem identityColumn_atoms :
    identityColumn I = D.atomColumnLength root •
      (D.uniformAtomChart root * (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin D.blockCount) Unit ℂ)) := by
  ext ⟨x, z⟩ u
  have total := congrFun (congrFun D.codeAtom_sum x) z
  simp only [Matrix.sum_apply] at total
  simp only [identityColumn, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    atomChart_apply, mul_one, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (D.atomColumnLength_ne_zero root), one_mul, total, Matrix.one_apply]

omit [Fintype X] [DecidableEq X] in
theorem applyOnes_mul_apply {G : Type} (K : Matrix (I × I) G ℂ) (x : I) (a : G) :
    (applyOnes I * K) x a = ∑ y, K (x, y) a := by
  simp only [applyOnes, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single x (fun x₁ _ h => by simp [Ne.symm h]) (by simp)]
  simp

/-- Applying the atoms to the vector `1`: `e_a 1 = α⁻¹ [a = root] 1` for the atom `root` fixing `1`. -/
theorem applyOnes_atoms (vac : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    applyOnes I * D.uniformAtomChart root =
      Matrix.of fun _ a => (D.atomColumnLength root)⁻¹ * if a = root then 1 else 0 := by
  ext x a
  have h := congrFun (vac a) x
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h
  rw [applyOnes_mul_apply]
  simp only [atomChart_apply, Matrix.of_apply]
  rw [← Finset.mul_sum, h]
  by_cases e : a = root <;> simp [e]

end Atoms

section Restriction

omit [Fintype I] [DecidableEq I] in
/-- A matrix natural for the vector `1` of a label set carries `1` across: its rows sum to the
identity. -/
theorem rowSum_of_unitNatural {C : Type} [Fintype C] [DecidableEq C]
    (g : Matrix (X × C) (C × X) ℂ)
    (h : MatrixPassNatural (unitExchange X) g (Matrix.of fun (_ : C) (_ : Unit) => (1 : ℂ))) :
    ∀ a, ∑ x, passageBlock g a x = 1 := by
  intro a
  ext y y'
  have e := congrFun (congrFun h (y, a)) ((), y')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, unitExchange, mul_one, one_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Fintype.sum_unique] at e
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  rw [← e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single y']
  · simp
  · intro z _ hz; simp [hz]
  · simp

variable {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) (root : Fin D.blockCount)
  (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
  (T : Matrix (X × (I × I)) ((I × I) × X) ℂ)

/-- The restriction of the passage of the matrices of `W` to the atoms of the label wire. -/
def restrictToAtoms : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ (D.uniformAtomChart root)ᴴ) * T *
    (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ))

include one uniform in
/-- **The restriction is a passage of the label wire**: `T (B ⊗ 1) = (1 ⊗ B) f`, and `f` has block
projections, when `T` is unitary, keeps the range of the projection onto the commutant, respects
the product of matrices and carries the identity matrix across. -/
theorem restricted_passage (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1)
    (transport : T * (D.commutantChannel ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ D.commutantChannel) * T)
    (product : MatrixPassNatural (successiveCablePassage T T) T (matrixProduct I))
    (identity : MatrixPassNatural (unitExchange X) T (identityColumn I)) :
    T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * restrictToAtoms D root T ∧
      CheckerboardBlockProjections (restrictToAtoms D root T) := by
  set B := D.uniformAtomChart root
  set f := restrictToAtoms D root T with hf
  set Q := D.commutantChannel
  set α := D.atomColumnLength root
  have αne : α ≠ 0 := D.atomColumnLength_ne_zero root
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root one uniform
  have bProj : B * Bᴴ = Q := D.uniformAtomChart_projection root one uniform
  have qB : Q * B = B := by rw [← bProj, Matrix.mul_assoc, bIso, Matrix.mul_one]
  have bQ : Bᴴ * Q = Bᴴ := by rw [← bProj, ← Matrix.mul_assoc, bIso, Matrix.one_mul]
  have fdef : f = ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) * T * (B ⊗ₖ (1 : Matrix X X ℂ)) := rfl
  -- `B` and `Bᴴ` are natural between `f` and `T`
  have bNat : MatrixPassNatural f T B := by
    change T * (B ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ B) * f
    rw [fdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      bProj, ← transport, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, qB]
  have bhNat : MatrixPassNatural T f Bᴴ := by
    change f * (Bᴴ ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) * T
    rw [fdef, Matrix.mul_assoc _ (B ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, bProj,
      Matrix.mul_assoc, transport, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, bQ]
  -- unitarity
  have fH : fᴴ = (Bᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ * ((1 : Matrix X X ℂ) ⊗ₖ B) := by
    rw [fdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have fIso : fᴴ * f = 1 := by
    calc fᴴ * f = (Bᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (Tᴴ * ((((1 : Matrix X X ℂ) ⊗ₖ B) *
          ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ)) * T)) * (B ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [fH, fdef]; simp only [Matrix.mul_assoc]
      _ = (Bᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (Tᴴ * T) * ((Q ⊗ₖ (1 : Matrix X X ℂ)) *
          (B ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bProj, ← transport]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [iso, Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, qB, bIso,
            Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one]
  have fCo : f * fᴴ = 1 := by
    calc f * fᴴ = ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) * (T * (((B ⊗ₖ (1 : Matrix X X ℂ)) *
          (Bᴴ ⊗ₖ (1 : Matrix X X ℂ))) * Tᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ B) := by
          rw [fH, fdef]; simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ Q)) * (T * Tᴴ) *
          ((1 : Matrix X X ℂ) ⊗ₖ B) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bProj, ← Matrix.mul_assoc T, transport]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [coiso, Matrix.mul_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, bQ, bIso,
            Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one]
  -- the copying tensor of the label wire
  have copyKey : α • (Bᴴ * (matrixProduct I * (B ⊗ₖ B))) =
      (coordinateCopy (C := Fin D.blockCount))ᴴ := by
    rw [matrixProduct_atoms, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ αne, one_smul]
  have copyNat : MatrixPassNatural (successiveCablePassage f f) f
      (coordinateCopy (C := Fin D.blockCount))ᴴ := by
    have h := (bhNat.mul (product.mul (bNat.kronecker bNat))).smul α
    rwa [copyKey] at h
  -- the vector `1` of the label wire
  have unitKey : α⁻¹ • (Bᴴ * identityColumn I) =
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin D.blockCount) Unit ℂ) := by
    rw [identityColumn_atoms D root, Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ αne, one_smul]
  have unitNat : MatrixPassNatural (unitExchange X) f
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin D.blockCount) Unit ℂ) := by
    have h := (bhNat.mul identity).smul α⁻¹
    rwa [unitKey] at h
  exact ⟨bNat, checkerboardBlockProjections_of_copyNatural f fIso fCo copyNat
    (rowSum_of_unitNatural f unitNat)⟩

include one uniform in
/-- **The basis vector of the label whose projection fixes `1` passes unchanged** by the restricted
passage, when `T` reads the vector `1` as the passage `h` of the wire does,
`(1 ⊗ ev) T = h (ev ⊗ 1)`, and the rows of `h` sum to the identity. -/
theorem restricted_root [Nonempty I] (h : Matrix (X × I) (I × X) ℂ) (hRows : ∀ i, ∑ x, passageBlock h i x = 1)
    (vac : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (tB : T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * restrictToAtoms D root T)
    (blocks : CheckerboardBlockProjections (restrictToAtoms D root T))
    (ev : ((1 : Matrix X X ℂ) ⊗ₖ applyOnes I) * T = h * (applyOnes I ⊗ₖ (1 : Matrix X X ℂ))) :
    ∀ k, passageBlock (restrictToAtoms D root T) k root = if k = root then 1 else 0 := by
  set f := restrictToAtoms D root T
  set α := D.atomColumnLength root
  have αne : α⁻¹ ≠ 0 := inv_ne_zero (D.atomColumnLength_ne_zero root)
  have evB := applyOnes_atoms D root vac
  -- `(1 ⊗ ev B) f = h (ev B ⊗ 1)`
  have key : ((1 : Matrix X X ℂ) ⊗ₖ (applyOnes I * D.uniformAtomChart root)) * f =
      h * ((applyOnes I * D.uniformAtomChart root) ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.one_mul (1 : Matrix X X ℂ), Matrix.mul_kronecker_mul, Matrix.mul_assoc, ← tB,
      ← Matrix.mul_assoc, ev, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- the row of the root: `f_{root, a} = [a = root]`
  have row : ∀ a, passageBlock f root a = if a = root then 1 else 0 := by
    intro a
    obtain ⟨i₀⟩ := ‹Nonempty I›
    ext y y'
    have e := congrFun (congrFun key (y, i₀)) (a, y')
    rw [evB] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    have hsum := congrFun (congrFun (hRows i₀) y) y'
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at hsum
    change f (y, root) (a, y') = _
    by_cases ha : a = root
    · subst ha
      simp only [ite_true] at e ⊢
      rw [← Finset.sum_mul, hsum] at e
      rw [Matrix.one_apply]
      exact mul_left_cancel₀ αne (e.trans (mul_comm _ _))
    · simp only [ha, ite_false, Finset.sum_const_zero, Matrix.zero_apply] at e ⊢
      exact (mul_eq_zero.mp e).resolve_left αne
  intro k
  by_cases hk : k = root
  · subst hk
    simp only [row k, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    have column := blocks.columnProduct root k root
    simp only [row root, ↓reduceIte, Matrix.mul_one, hk] at column
    exact column

end Restriction

section Cable

variable {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) (root : Fin D.blockCount)
  (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)

include one uniform in
/-- **The labels pass where the code is transported to itself.** For a passage `h` of `W` through
`X` (block projections) whose cable keeps the projection onto the commutant,
`T (Π ⊗ 1) Tᴴ = 1 ⊗ Π`, the restriction of the cable to the atoms is a passage of the label wire
through `X`, and the basis vector of the label whose projection fixes `1` passes unchanged. -/
theorem labels_pass_of_transport [Nonempty I] (h : Matrix (X × I) (I × X) ℂ)
    (hb : CheckerboardBlockProjections h)
    (vac : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (transported : successiveCablePassage h h * (D.commutantChannel ⊗ₖ (1 : Matrix X X ℂ)) *
      (successiveCablePassage h h)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ D.commutantChannel) :
    let T := successiveCablePassage h h
    T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * restrictToAtoms D root T ∧
      CheckerboardBlockProjections (restrictToAtoms D root T) ∧
      ∀ k, passageBlock (restrictToAtoms D root T) k root = if k = root then 1 else 0 := by
  intro T
  obtain ⟨iso, coiso⟩ := successiveCable_unitary hb
  have transport : T * (D.commutantChannel ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ D.commutantChannel) * T := by
    rw [← transported, Matrix.mul_assoc _ Tᴴ, iso, Matrix.mul_one]
  obtain ⟨tB, blocks⟩ := restricted_passage D root one uniform T iso coiso transport
    (successiveCable_productNatural hb) (successiveCable_identityColumn hb)
  exact ⟨tB, blocks, restricted_root D root one uniform T h hb.rowSum vac tB blocks
    (successiveCable_applyOnes hb)⟩

end Cable

end SymPlGH.Paper.LabelWirePasses

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Paper.CableOfPassage SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R P.field.complexEmbedding u p X} {side : Bool}
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}

/-- **The restricted passage is realisable**, from the packet and the label wire of `W` (the
matrices of `W` read through the atom chart) to the label wire and the packet. -/
theorem LabelPacketPassage.restrictToAtoms_mem_bank [Nonempty X] (W : LabelPacketPassage A side J)
    (Mi : BankAdjointData R) (iso : Jᴴ * J = 1) {E : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I E) (root : Fin D.blockCount)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank (neutralChannelWord side)
      (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J)) :
    restrictToAtoms D root (successiveCablePassage W.operator W.operator) ∈
      R.currentCodeMapBank (Fin.append (neutralChannelWord side) u) (Fin.append u (neutralChannelWord side))
        (Fin.append 0 p) (Fin.append p 0)
        (orderedProductChart (orderedProductChart J J * D.uniformAtomChart root) A.chart)
        (orderedProductChart A.chart (orderedProductChart J J * D.uniformAtomChart root)) := by
  set T := successiveCablePassage W.operator W.operator
  set B := D.uniformAtomChart root
  have pairIso := orderedProductChart_isometry J J iso iso
  have bIso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root one uniform
  have projection : B * Bᴴ ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side)
      0 0 (orderedProductChart J J) (orderedProductChart J J) := by
    rw [D.uniformAtomChart_projection root one uniform]; exact code
  have back := Mi.adjoint_mem (W.cable_mem_bank Mi iso)
  have restricted := R.currentCodeMapBank_restrictCarrier A.isometry (by convert pairIso) B Tᴴ
    A.one_mem_bank projection back
  have adjoint : restrictBetweenCurrentCharts B B Tᴴ = (restrictToAtoms D root T)ᴴ := by
    rw [restrictBetweenCurrentCharts, restrictToAtoms, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  rw [adjoint] at restricted
  simpa only [Matrix.conjTranspose_conjTranspose] using Mi.adjoint_mem restricted

/-- **The mirror data of a framed palette.** For the palette of framed product tables whose entries
have a common period, and a coefficient field closed under complex conjugation, the mirror
placement of the palette and the conjugation of the field make the adjoint of every realisable map
realisable (the conjugate of a gadget, Lemma 6.6 of the paper). -/
theorem FramedProductData.exists_bankAdjointData {P₀ : Presentation l r} {R₀ : ResiduePalette P₀}
    (D : FramedProductData P₀ R₀) (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z)) :
    Nonempty (BankAdjointData D.residuePalette) := by
  obtain ⟨M, edge, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  obtain ⟨conj, compatible⟩ := conjugation
  exact ⟨⟨M, edge, left, right, conj, compatible⟩⟩


section LabelPasses

variable {b' : ℕ} {u' : Fin b' → Bool}

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair

theorem vector_identity_fixed {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) :
    D.commutantChannel *ᵥ entries (1 : Matrix I I ℂ) = entries (1 : Matrix I I ℂ) := by
  have total : (∑ a, entries (D.codeAtom a)) = entries (1 : Matrix I I ℂ) := by
    funext q
    simpa only [Finset.sum_apply, entries, Matrix.sum_apply] using
      congrArg (fun M : Matrix I I ℂ => M q.1 q.2) D.codeAtom_sum
  rw [← total, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun a _ => D.commutantChannel_fixes_atom a

/-- **The labels pass every wire the label wire passes** (the label-wire case of the corollary on
the labels of a wire). Let the label wire `W` have an isometric real chart `J` on one leg of the
degree class `0`, with finitely many lines at four legs, and let `W` pass a packet `A` by a
realisable passage `W.operator`. Then for the least expectation `E` of the theorem on the labels of
a wire, with its split model `D` and the atom `root` whose projection fixes `1`, the passage applied
to both factors of `W ⊗ W` restricts, through the atom chart, to a realisable passage `f` of the
label wire of `W` through the packet, and the basis vector of the label `root` passes unchanged. The
mirror data `Mi` make adjoints of realisable maps realisable. -/
theorem exists_labelCodePassage [Nonempty X] (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (real : ∀ x v, star (J x v) = J x v)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (seed : ∃ A', SupportedAnchoredExpectation (I := I) R word 0 pair A')
    (Mi : BankAdjointData R) (W : LabelPacketPassage A side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) R word 0 pair A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ R.currentCodeMapBank (Fin.append word u) (Fin.append u word) (Fin.append 0 p)
              (Fin.append p 0) (orderedProductChart (pair * D.uniformAtomChart root) A.chart)
              (orderedProductChart A.chart (pair * D.uniformAtomChart root)) := by
  obtain ⟨E, actual, common, transpose, D, one, size, placed, root, vac, _⟩ :=
    exists_supportedFineUniformCode_labels J iso inhabited real finite seed
  have uniform : ∀ a, D.size a = D.size root := fun a => size a root
  refine ⟨E, actual, common, D, one, size, placed, root, vac, ?_⟩
  intro T f
  set Q := D.commutantChannel
  have proj : IsOrthProjection Q := ⟨D.commutantChannel_idempotent.eq, D.commutantChannel_hermitian⟩
  have rays := W.finitePowerRays_transportedProjection Mi iso finite placed
  have hB := successiveCable_conj_projection (I := I) W.blocks proj (vector_identity_fixed D)
    (by exact rays)
  obtain ⟨conj, proj', _, traceEq⟩ := hB
  set Q' := transportedProjection (mirrorCable T) Q
  have bankQ' : Q' ∈ bank := W.transportedProjection_mem_bank Mi iso placed
  have choi := adjacentChoiOperator_four Q'
  obtain ⟨herm, idem, kraus, ident, unif⟩ := SymPlGH.Paper.TransportedCommutant.transportedCommutant_expectation
    D one size W.blocks proj' conj actual.uniform _ choi
  have nI : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have nd : D.blockCount ≠ 0 := by
    intro z; exact (Fin.elim0 (z ▸ root))
  have mem := (choi_and_ratio_mem_bank (side := side) real (Θ := adjacentChoiOperator
    (adjacentChoiOperator (adjacentChoiOperator Q'))) choi bankQ' nI nd).2
  have anchored : SupportedAnchoredExpectation (I := I) R word 0 pair
      (((Fintype.card I : ℂ) / (D.blockCount : ℂ)) • adjacentChoiOperator
        (adjacentChoiOperator (adjacentChoiOperator Q'))) :=
    ⟨mem, herm, idem, kraus, ident, unif⟩
  have equal : Q' = Q := SymPlGH.Paper.TransportedCommutant.transportedCommutant_eq_of_absorbs
    D one size W.blocks proj' conj traceEq transpose _ choi (common _ anchored).1
  rw [equal] at conj
  obtain ⟨tB, blocks, rootRow⟩ := labels_pass_of_transport D root one uniform W.operator W.blocks vac conj
  exact ⟨tB, blocks, rootRow, W.restrictToAtoms_mem_bank Mi iso D root one uniform placed⟩


section Framed

variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **The labels of a label wire pass every packet the label wire passes**, in the setting of the
paper: the palette of framed product tables whose entries have a common period, with a coefficient
field closed under complex conjugation. These are the facts behind the conjugate of a gadget
(Lemma 6.6 of the paper); they supply the mirror data of `exists_labelCodePassage`. -/
theorem FramedProductData.exists_labelCodePassage [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I) (real : ∀ x v, star (J x v) = J x v)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (seed : ∃ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A')
    (W : LabelPacketPassage A₀ side J) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' → E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
              (Fin.append p' 0) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root))  := by
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData entryPeriod positive periodic conjugation
  exact SymPlGH.TwoSorted.exists_labelCodePassage iso inhabited real finite seed Mi W

end Framed

end LabelPasses

end SymPlGH.TwoSorted
