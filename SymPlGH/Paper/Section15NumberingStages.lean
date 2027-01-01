module

public import SymPlGH.Paper.Section15NumberingTowerPairs
public import SymPlGH.Paper.Section15CentreTowerStages

/-!
# The equality elements of the centre tower are central projections passed by the strands

For a tower of extensions of a reference by a passed algebra `N` (`CentreTowerData`), with a symmetric
self-passage `σ` for which the product of `N` is commutative, every copy `i` of the algebra at the stage `n` has
a **position** `pos n i : N → X_n` (`PosMap`): the newest copy sits beside the unit of the previous stage, and the
older copies are lifted along the column maps of the extensions. The wire of the copy `i` is the cup between the
position and a free leg (`wire_eq`). Hence, at every stage, for all copies `i, j`:

* `equal_central`: **the equality element `equal i j` is central**, `L(e) = R(e)`;
* `equal_proj`: its left multiplication is a self-adjoint idempotent;
* `equal_transparent`, `equal_letter`: it is passed unchanged by the algebra and by every letter;
* `equal_symm`: `equal i j = equal j i`.

The position of the newest copy is a named input (`NewCopy`): a position of the extension beside the unit of the
reference whose wire is the new wire and which every letter passes as it passes the algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Letters

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- **A central element passed unchanged by a letter passes the letter as an element of the regular algebra**:
the letter passes its left multiplication. -/
theorem passesCarrier_of_transparent (ℓ : ReferenceLetter m η) {e : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (hT : MatrixPassNatural unitCarrierPassage ℓ.c e)
    (hc : frobeniusLeftAction m e = frobeniusRightAction m e) :
    PassesCarrier m η ℓ.c (frobeniusLeftAction m e) := by
  have hR : frobRight m (frobeniusLeftAction m e * η) = frobeniusLeftAction m e := by
    rw [frobeniusLeftAction_at_unit m e η 1 laws.rightUnit, Matrix.one_mul, hc]
    ext i j
    rw [rightAction_apply]
    rfl
  rw [ReferenceLetter.passesCarrier_iff_natural ℓ.cu ℓ.cu' hR]
  unfold MatrixPassNatural
  ext ⟨y, x⟩ ⟨x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, leftAction_apply]
  have hu := unitPoint_apply hT
  calc ∑ x'', ℓ.c (y, x) (x'', y') * ∑ k, m x'' (k, x') * e k ()
      = ∑ k, e k () * ∑ t, ℓ.c (y, x) (t, y') * m t (k, x') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k, e k () * ∑ y₁, ∑ s, ∑ t, ℓ.c (y₁, s) (x', y') * ℓ.c (y, t) (k, y₁) * m x (t, s) := by
        simp only [ℓ.passMul_apply]
    _ = ∑ y₁, ∑ s, ∑ t, ℓ.c (y₁, s) (x', y') * m x (t, s) * ∑ k, e k () * ℓ.c (y, t) (k, y₁) := by
        simp only [Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          { toFun := fun ⟨k, y₁, s, t⟩ => ⟨y₁, s, t, k⟩
            invFun := fun ⟨y₁, s, t, k⟩ => ⟨k, y₁, s, t⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl } _ _ (fun ⟨_, _, _, _⟩ => by
              simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
        simp only [hu, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp

end Letters

namespace CentreTowerData

variable (D : CentreTowerData)

/-- The self-passage of the algebra. -/
abbrev σ : Matrix (D.N × D.N) (D.N × D.N) ℂ := selfMat D.self

theorem σ_sq : D.σ * D.σ = 1 := D.self_sq

theorem σ_herm : D.σᴴ = D.σ := by
  have h1 : D.σᴴ * D.σ = 1 := D.self.cu
  calc D.σᴴ = D.σᴴ * (D.σ * D.σ) := by rw [D.σ_sq, Matrix.mul_one]
    _ = D.σ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem σ_comm : D.E₀.mN * D.σ = D.E₀.mN := D.mul_self

theorem σ_natMul : MatrixPassNatural D.σ (successiveCablePassage D.σ D.σ) D.E₀.mNᴴ := D.self.natMul

theorem σ_natUnit : MatrixPassNatural unitCarrierPassage D.σ D.E₀.ηN := D.self.natUnit

/-- **The position of the newest copy** (named input): at every stage, a position of the extension, whose wire is
the new wire and which every letter passes as it passes the algebra. -/
structure NewCopy where
  pos : ∀ {n : ℕ} (A : CentreStage D n),
    PosMap A.E.extMul A.E.extUnit D.E₀.mN D.E₀.ηN (extLetterPass A.ρ D.σ) D.σ
  wire : ∀ {n : ℕ} (A : CentreStage D n), posWire (pos A).γ D.E₀.mN D.E₀.ηN = A.newWire
  letter : ∀ {n : ℕ} (A : CentreStage D n) (a : D.L),
    MatrixPassNatural (D.pass a).cN (extLetterPass (A.c a) (D.pass a).cN) (pos A).γ

variable {D}

namespace NewCopy

variable (NC : D.NewCopy)

/-- **The positions of the copies at a stage.** -/
def copyPos : (n : ℕ) → Fin n → PosMap (D.stage n).m (D.stage n).η D.E₀.mN D.E₀.ηN (D.stage n).ρ D.σ
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (NC.pos (D.stage n)) fun i =>
      (D.stage n).E.liftPos (D.stage n).laws (copyPos n i) D.σ_sq D.σ_herm D.σ_natUnit

theorem copyPos_last (n : ℕ) : NC.copyPos (n + 1) (Fin.last n) = NC.pos (D.stage n) := by
  unfold copyPos; exact Fin.lastCases_last

@[simp] theorem copyPos_castSucc (n : ℕ) (i : Fin n) : NC.copyPos (n + 1) i.castSucc =
    (D.stage n).E.liftPos (D.stage n).laws (NC.copyPos n i) D.σ_sq D.σ_herm D.σ_natUnit := by
  conv_lhs => unfold copyPos
  exact Fin.lastCases_castSucc i

/-- **The wire of a copy is the cup between its position and a free leg.** -/
theorem wire_eq : ∀ (n : ℕ) (i : Fin n), (D.stage n).wire i = posWire (NC.copyPos n i).γ D.E₀.mN D.E₀.ηN
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [copyPos_last]
      exact (CentreStage.succ_wire_last _).trans (NC.wire _).symm
    | cast i =>
      rw [copyPos_castSucc, PassedAlgebra.liftPos_γ]
      refine (CentreStage.succ_wire_castSucc _ i).trans ?_
      rw [wire_eq n i]
      exact ((D.stage n).E.posWire_lift _).symm

/-- **Every letter passes a position as it passes the algebra.** -/
theorem copyPos_letter : ∀ (n : ℕ) (i : Fin n) (a : D.L),
    MatrixPassNatural (D.pass a).cN ((D.stage n).c a) (NC.copyPos n i).γ
  | 0, i, _ => i.elim0
  | n + 1, i, a => by
    induction i using Fin.lastCases with
    | last => rw [copyPos_last]; exact NC.letter (D.stage n) a
    | cast i =>
      rw [copyPos_castSucc, PassedAlgebra.liftPos_γ]
      exact ((D.stage n).E.extK_pass (D.pass a).natUnit).mul (copyPos_letter n i a)

end NewCopy

/-- **A good element of a stage**: central, with left multiplication a projection, and passed unchanged by the
algebra and by every letter. -/
def Good {n : ℕ} (A : CentreStage D n) (e : Matrix A.X Unit ℂ) : Prop :=
  frobeniusLeftAction A.m e = frobeniusRightAction A.m e ∧
    (frobeniusLeftAction A.m e)ᴴ = frobeniusLeftAction A.m e ∧
    frobeniusLeftAction A.m e * frobeniusLeftAction A.m e = frobeniusLeftAction A.m e ∧
    MatrixPassNatural unitCarrierPassage A.ρ e ∧
    ∀ a, MatrixPassNatural unitCarrierPassage (A.c a) e

theorem good_extK {n : ℕ} (A : CentreStage D n) {e : Matrix A.X Unit ℂ} (h : Good A e) :
    Good A.succ (A.E.extK * e) := by
  obtain ⟨hc, hh, hi, hρ, hl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun a => ?_⟩
  · exact A.E.ext_central_extK hρ hc
  · change (frobeniusLeftAction A.E.extMul (A.E.extK * e))ᴴ = frobeniusLeftAction A.E.extMul (A.E.extK * e)
    rw [A.E.ext_leftAction_extK, Matrix.conjTranspose_kronecker, hh, Matrix.conjTranspose_one]
  · change frobeniusLeftAction A.E.extMul (A.E.extK * e) * frobeniusLeftAction A.E.extMul (A.E.extK * e) =
      frobeniusLeftAction A.E.extMul (A.E.extK * e)
    rw [A.E.ext_leftAction_extK, ← Matrix.mul_kronecker_mul, hi, Matrix.mul_one]
  · exact A.E.extK_transparent hρ D.σ_natUnit
  · change MatrixPassNatural unitCarrierPassage (extLetterPass (A.c a) (D.pass a).cN) (A.E.extK * e)
    rw [PassedAlgebra.extK_mul_col]
    exact MatrixPassNatural.joint_transparent_point (A.c a) (D.pass a).cN e A.E.ηN (hl a) (D.pass a).natUnit

theorem good_unit {n : ℕ} (A : CentreStage D n) : Good A.succ A.E.extUnit := by
  have hl : frobeniusLeftAction A.E.extMul A.E.extUnit = 1 := (A.E.ext_laws A.laws).leftUnit
  have hr : frobeniusRightAction A.E.extMul A.E.extUnit = 1 := (A.E.ext_laws A.laws).rightUnit
  refine ⟨?_, ?_, ?_, A.succ.refUnit, fun a => A.succ.unitRef a⟩
  · change frobeniusLeftAction A.E.extMul A.E.extUnit = frobeniusRightAction A.E.extMul A.E.extUnit
    rw [hl, hr]
  · change (frobeniusLeftAction A.E.extMul A.E.extUnit)ᴴ = frobeniusLeftAction A.E.extMul A.E.extUnit
    rw [hl, Matrix.conjTranspose_one]
  · change frobeniusLeftAction A.E.extMul A.E.extUnit * frobeniusLeftAction A.E.extMul A.E.extUnit =
      frobeniusLeftAction A.E.extMul A.E.extUnit
    rw [hl, Matrix.one_mul]

theorem good_wire {n : ℕ} (A : CentreStage D n) (P : PosMap A.m A.η D.E₀.mN D.E₀.ηN A.ρ D.σ)
    (hl : ∀ a, MatrixPassNatural (D.pass a).cN (A.c a) P.γ) : Good A.succ (posWire P.γ D.E₀.mN D.E₀.ηN) := by
  have hp := A.E.posWire_proj A.laws P D.σ_sq D.σ_herm D.σ_comm D.σ_natMul D.σ_natUnit
  refine ⟨A.E.posWire_central A.laws P D.σ_sq D.σ_herm D.σ_comm D.σ_natMul D.σ_natUnit, hp.1, hp.2,
    A.E.posWire_transparent P D.σ_natMul D.σ_natUnit, fun a => ?_⟩
  exact A.E.posWire_transparent_letter P.γ (hl a) (D.pass a).natMul (D.pass a).natUnit

namespace NewCopy

variable (NC : D.NewCopy)

include NC in
/-- **Every equality element of every stage is good**: central, a projection, passed by the algebra and the
letters. -/
theorem equal_good : ∀ (n : ℕ) (i j : Fin n), Good (D.stage n) ((D.stage n).equal i j)
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    change Good (D.stage n).succ ((D.stage n).succ.equal i j)
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [CentreStage.succ_equal_last_last]; exact good_unit _
      | cast j =>
        rw [CentreStage.succ_equal_last_castSucc, NC.wire_eq n j]
        exact good_wire _ _ (NC.copyPos_letter n j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [CentreStage.succ_equal_castSucc_last, NC.wire_eq n i]
        exact good_wire _ _ (NC.copyPos_letter n i)
      | cast j =>
        rw [CentreStage.succ_equal_castSucc_castSucc]
        exact good_extK _ (equal_good n i j)

end NewCopy

/-- **The equality elements are symmetric.** -/
theorem equal_symm : ∀ (n : ℕ) (i j : Fin n), (D.stage n).equal i j = (D.stage n).equal j i
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    change (D.stage n).succ.equal i j = (D.stage n).succ.equal j i
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [CentreStage.succ_equal_last_castSucc, CentreStage.succ_equal_castSucc_last]
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [CentreStage.succ_equal_last_castSucc, CentreStage.succ_equal_castSucc_last]
      | cast j => rw [CentreStage.succ_equal_castSucc_castSucc, CentreStage.succ_equal_castSucc_castSucc,
          equal_symm n i j]

/-- **The position of the newest copy**: beside the unit of the previous stage. -/
def newCopy : D.NewCopy where
  pos A := A.E.newPosMap A.laws D.σ_herm D.σ_comm
  wire A := by
    rw [PassedAlgebra.newPosMap_γ, PassedAlgebra.posWire_newPos]
    rfl
  letter A a := A.E.newPos_letter (A.unitRef a)

/-! ### The equality elements at every stage -/

/-- **An equality element is central.** -/
theorem equal_central (n : ℕ) (i j : Fin n) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) =
      frobeniusRightAction (D.stage n).m ((D.stage n).equal i j) :=
  (D.newCopy.equal_good n i j).1

/-- **Left multiplication by an equality element is self-adjoint.** -/
theorem equal_adj (n : ℕ) (i j : Fin n) :
    (frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j))ᴴ =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) :=
  (D.newCopy.equal_good n i j).2.1

/-- **Left multiplication by an equality element is idempotent.** -/
theorem equal_idem (n : ℕ) (i j : Fin n) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) :=
  (D.newCopy.equal_good n i j).2.2.1

/-- **An equality element is passed unchanged by the algebra.** -/
theorem equal_transparent (n : ℕ) (i j : Fin n) :
    MatrixPassNatural unitCarrierPassage (D.stage n).ρ ((D.stage n).equal i j) :=
  (D.newCopy.equal_good n i j).2.2.2.1

/-- **An equality element is passed unchanged by every letter.** -/
theorem equal_letter (n : ℕ) (i j : Fin n) (a : D.L) :
    MatrixPassNatural unitCarrierPassage ((D.stage n).c a) ((D.stage n).equal i j) :=
  (D.newCopy.equal_good n i j).2.2.2.2 a

/-- **The left multiplications by any two equality elements commute.** -/
theorem equal_comm (n : ℕ) (i j k l : Fin n) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal k l) =
      frobeniusLeftAction (D.stage n).m ((D.stage n).equal k l) *
        frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) := by
  rw [← leftAction_leftAction (D.stage n).laws, ← leftAction_leftAction (D.stage n).laws, D.equal_central n i j,
    rightAction_mul_eq]

/-- **An equality element commutes with the regular algebra.** -/
theorem equal_central_alg (n : ℕ) (i j : Fin n) (T : Matrix (D.stage n).X (D.stage n).X ℂ)
    (hT : T ∈ regularAlg (D.stage n).m (D.stage n).laws) :
    frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) * T =
      T * frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) := by
  rw [← PassedAlgebra.leftAction_of_mem hT, ← leftAction_leftAction (D.stage n).laws,
    ← leftAction_leftAction (D.stage n).laws, D.equal_central n i j, rightAction_mul_eq]

/-- **Left multiplication by an equality element passes every letter** (as an element of the regular
algebra). -/
theorem equal_pass (n : ℕ) (i j : Fin n) (a : D.L) :
    PassesCarrier (D.stage n).m (D.stage n).η ((D.stage n).c a)
      (frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j)) :=
  passesCarrier_of_transparent ((D.stage n).letter a) (D.stage n).laws (D.equal_letter n i j a)
    (D.equal_central n i j)

end CentreTowerData

end SymPlGH.Paper.Section15
