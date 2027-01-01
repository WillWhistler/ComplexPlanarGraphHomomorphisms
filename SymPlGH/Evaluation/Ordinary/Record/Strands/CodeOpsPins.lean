module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderLetters
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreAlg
public import SymPlGH.Evaluation.Ordinary.LineParity
public import SymPlGH.Evaluation.Ordinary.Record.Bridge
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# The code maps are fixed by their literal action

The physical coefficients and the algebraic factors extracted in the compilation are kept fixed, and the code maps
act literally at the opened points of the code letter (Lemma 17.27). In a faithful fibre with
orthonormal opened points of the code letter, a map out of `κ ⊗ X` is determined by its values on the joined opened
points (`eq_of_joined`), a map out of `κ` by its values on the opened points (`eq_of_pv`). So literal code maps
satisfy identities of the palette: the counit after a map whose components resolve the identity is the inverse left
unitor (`counit_after_reader`), so is the counit after the copy (`counit_after_copy`), the passage of two codes is an
involution (`crossKK_mul_self`), and the counit after the passage of the code past a letter is the counit before it,
up to the unitors (`counit_after_crossKY`). A multiple of an algebraic matrix equal to a nonzero algebraic matrix has
an algebraic scalar (`isAlgebraic_of_smul_eq`); so an idempotent multiple of an algebraic matrix is algebraic
(`algebraic_of_idem_ray`), and a map with idempotent fibres is idempotent (`RegularFibre.mul_self_of_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Decision.RealTest (AlgC mem_algC conj_mem_algC)
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Kronecker BigOperators

/-- **A word with a coordinate in a regular fibre has a coordinate in the alphabet**: otherwise its identity would be
zero. -/
theorem RegularFibre.index_nonempty {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (R : RegularFibre F Lab) {W : Word L} {a b : Lab} (i : R.Idx W a b) : Nonempty (Index F.dim W) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : (⟨1, F.one_mem W⟩ : F.homSpan W W) = 0 := Subtype.ext (Matrix.ext fun p => (h.false p).elim)
  have e := R.map_one W a b
  rw [h1, RegularFibre.map_zeroHom] at e
  have e' := congrFun (congrFun e i) i
  simp at e'

/-- **A map whose fibres are idempotent at every pair of labels is idempotent**: the regular fibre is faithful. -/
theorem RegularFibre.mul_self_of_map {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (R : RegularFibre F Lab) {X : Word L} {M : Mat F.dim X X} (hM : M ∈ F.homSpan X X)
    (h : ∀ a b, R.map ⟨M, hM⟩ a b * R.map ⟨M, hM⟩ a b = R.map ⟨M, hM⟩ a b) : M * M = M := by
  have hz : (⟨M * M, F.comp_mem hM hM⟩ : F.homSpan X X) + (-1 : ℂ) • ⟨M, hM⟩ = 0 := R.faithful _ fun a b => by
    have hc : R.map ⟨M * M, F.comp_mem hM hM⟩ a b = R.map ⟨M, hM⟩ a b * R.map ⟨M, hM⟩ a b :=
      R.map_comp ⟨M, hM⟩ ⟨M, hM⟩ a b
    rw [R.map_add, R.map_smul, hc, h a b, neg_one_smul, add_neg_cancel]
  have e : M * M + (-1 : ℂ) • M = 0 := congrArg Subtype.val hz
  rwa [neg_one_smul, add_neg_eq_zero] at e

namespace TypedRecord

/-- A matrix with an algebraic nonzero multiple is a multiple of an algebraic matrix. -/
theorem ray_of_scaled {m n : Type} {M : Matrix m n ℂ} (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * M i j)) :
    ∃ (s : ℂ) (A : Matrix m n ℂ), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ M = s • A := by
  obtain ⟨κ, hκ, hM⟩ := h
  refine ⟨κ⁻¹, κ • M, fun i j => ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact hM i j
  · rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]

namespace CodeLegs

/-! ## Algebraic scalars -/

/-- **A scalar times an algebraic number equal to a nonzero algebraic number is algebraic.** -/
theorem isAlgebraic_of_mul_eq {s β γ : ℂ} (hβ : IsAlgebraic ℚ β) (hγ : IsAlgebraic ℚ γ) (h : s * β = γ)
    (hγ0 : γ ≠ 0) : IsAlgebraic ℚ s := by
  have hβ0 : β ≠ 0 := fun h0 => hγ0 (by rw [← h, h0, mul_zero])
  have e : s = γ * β⁻¹ := by rw [← h, mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
  rw [e]
  exact mem_algC.mp (mul_mem (mem_algC.mpr hγ) (inv_mem (mem_algC.mpr hβ)))

/-- **A multiple of an algebraic matrix equal to a nonzero algebraic matrix has an algebraic scalar.** -/
theorem isAlgebraic_of_smul_eq {m n : Type} {s : ℂ} {M K : Matrix m n ℂ} (hM : ∀ i j, IsAlgebraic ℚ (M i j))
    (hK : ∀ i j, IsAlgebraic ℚ (K i j)) (h : s • M = K) (hK0 : K ≠ 0) : IsAlgebraic ℚ s := by
  obtain ⟨i, j, hij⟩ : ∃ i j, K i j ≠ 0 := by
    by_contra hc
    exact hK0 (Matrix.ext fun i j => not_not.mp fun h => hc ⟨i, j, h⟩)
  refine isAlgebraic_of_mul_eq (hM i j) (hK i j) ?_ hij
  rw [← h, Matrix.smul_apply, smul_eq_mul]

/-- A permutation matrix is not zero when its index is inhabited. -/
theorem ofEquiv_ne_zero {X Y : Type} [DecidableEq Y] (e : X ≃ Y) (x : X) : (ofEquiv e : Matrix Y X ℂ) ≠ 0 := by
  intro h
  have h' := congrFun (congrFun h (e x)) x
  simp at h'

/-- A multiple of an algebraic matrix has algebraic entries when its scalar is algebraic. -/
theorem smul_algebraic {m n : Type} {s : ℂ} {A : Matrix m n ℂ} (hs : IsAlgebraic ℚ s)
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (i : m) (j : n) : IsAlgebraic ℚ ((s • A) i j) := by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mem_algC.mp (mul_mem (mem_algC.mpr hs) (mem_algC.mpr (hA i j)))

/-- **An idempotent multiple of an algebraic matrix is algebraic**: from `s • A` idempotent and nonzero,
`s • (A * A) = A`, which fixes the scalar. -/
theorem algebraic_of_idem_ray {m : Type} [Fintype m] {M A : Matrix m m ℂ} {s : ℂ} (hA : ∀ i j, IsAlgebraic ℚ (A i j))
    (hMA : M = s • A) (hidem : M * M = M) (i j : m) : IsAlgebraic ℚ (M i j) := by
  by_cases hM0 : M = 0
  · rw [hM0, Matrix.zero_apply]
    exact isAlgebraic_zero
  have hs : s ≠ 0 := by
    rintro rfl
    exact hM0 (by rw [hMA, zero_smul])
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hM0 (by rw [hMA, smul_zero])
  have e : s • (A * A) = A := by
    rw [hMA, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hidem
    have h2 := congrArg (s⁻¹ • ·) hidem
    simp only [smul_smul] at h2
    rwa [← mul_assoc, inv_mul_cancel₀ hs, one_mul, one_smul] at h2
  rw [hMA]
  exact smul_algebraic (isAlgebraic_of_smul_eq (AlgEntries.mul hA hA) hA e hA0) hA i j

/-- **Every diagram of generators that are multiples of algebraic matrices reads as a multiple of an algebraic
matrix.** -/
theorem diagram_read_ray {L : Type} (F : Alphabet L)
    (hgen : ∀ {X Y : Word L} (g : F.Gen X Y),
      ∃ (s : ℂ) (A : Mat F.dim X Y), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ F.read g = s • A) :
    ∀ {X Y : Word L} (D : Diagram F.Gen X Y),
      ∃ (s : ℂ) (A : Mat F.dim X Y), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ F.read' D = s • A
  | _, _, .gen g => hgen g
  | _, _, .id _ => ⟨1, 1, AlgEntries.one, (one_smul _ _).symm⟩
  | _, _, .assoc _ _ _ => ⟨1, _, ofEquiv_algebraic _, (one_smul _ _).symm⟩
  | _, _, .unitL _ => ⟨1, _, ofEquiv_algebraic _, (one_smul _ _).symm⟩
  | _, _, .unitR _ => ⟨1, _, ofEquiv_algebraic _, (one_smul _ _).symm⟩
  | _, _, .comp D E => by
    obtain ⟨s, A, hA, hD⟩ := diagram_read_ray F hgen D
    obtain ⟨s', A', hA', hE⟩ := diagram_read_ray F hgen E
    refine ⟨s' * s, A' * A, AlgEntries.mul hA' hA, ?_⟩
    change F.read' E * F.read' D = _
    rw [hD, hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | _, _, .tensor D E => by
    obtain ⟨s, A, hA, hD⟩ := diagram_read_ray F hgen D
    obtain ⟨s', A', hA', hE⟩ := diagram_read_ray F hgen E
    refine ⟨s * s', A ⊗ₖ A', AlgEntries.kronecker hA hA', ?_⟩
    change F.read' D ⊗ₖ F.read' E = _
    rw [hD, hE, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  | _, _, .adjoint D => by
    obtain ⟨s, A, hA, hD⟩ := diagram_read_ray F hgen D
    refine ⟨star s, Aᴴ, fun i j => ?_, ?_⟩
    · rw [Matrix.conjTranspose_apply]
      exact mem_algC.mp (conj_mem_algC (mem_algC.mpr (hA j i)))
    · change (F.read' D)ᴴ = _
      rw [hD, Matrix.conjTranspose_smul]

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} (C : CodeFibre Φ D)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **A ray-realized map of an alphabet whose generators are multiples of algebraic matrices is a multiple of a
ray-realized algebraic matrix.** -/
theorem rreal_ray {F' : Alphabet (Option ι)}
    (hgen : ∀ {X Y : Word (Option ι)} (g : F'.Gen X Y),
      ∃ (s : ℂ) (A : Mat F'.dim X Y), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ F'.read g = s • A)
    {X Y : Word (Option ι)} {M : Mat F'.dim X Y} (hM : RReal M) :
    ∃ (s : ℂ) (A : Mat F'.dim X Y), RReal A ∧ (∀ i j, IsAlgebraic ℚ (A i j)) ∧ M = s • A := by
  obtain ⟨c, Dg, rfl⟩ := hM
  obtain ⟨s, A, hA, hD⟩ := diagram_read_ray F' hgen Dg
  by_cases hs : s = 0
  · refine ⟨0, F'.read' Dg, RReal.of_diagram Dg, fun i j => ?_, ?_⟩
    · rw [hD, hs, zero_smul, Matrix.zero_apply]
      exact isAlgebraic_zero
    · rw [hD, hs, zero_smul, smul_zero, zero_smul]
  · refine ⟨c * s, A, (RReal.of_diagram Dg).smul s⁻¹ |>.congr ?_, hA, ?_⟩
    · rw [hD, smul_smul, inv_mul_cancel₀ hs, one_smul]
    · rw [hD, smul_smul]

/-! ## Maps out of the code letter -/

/-- **Two maps out of `κ ⊗ X` agreeing on the joined opened points are equal.** -/
theorem eq_of_joined {X Y : Word (Option ι)} (f g : F.homSpan (.tensor codeLetter X) Y)
    (h : ∀ (a c : J₀) (i : Fin D) (η : Φ.Idx X a c → ℂ),
      Φ.map f a c *ᵥ (Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
          (I₂ := fun m => Φ.Idx X m c) a (C.pv a i) η) =
        Φ.map g a c *ᵥ (Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
          (I₂ := fun m => Φ.Idx X m c) a (C.pv a i) η)) : f = g :=
  Φ.eq_of_map_eq f g fun a c => Matrix.ext_iff_mulVec.mpr fun v => by
    rw [codeLeft_expand (C := C) a c v, Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => h a c i _

/-- **Two maps out of `κ` agreeing on the opened points are equal.** -/
theorem eq_of_pv {Y : Word (Option ι)} (f g : F.homSpan codeLetter Y)
    (h : ∀ (a : J₀) (i : Fin D), Φ.map f a a *ᵥ C.pv a i = Φ.map g a a *ᵥ C.pv a i) : f = g :=
  Φ.eq_of_map_eq f g fun a c => by
    by_cases hac : a = c
    · subst hac
      refine Matrix.ext_iff_mulVec.mpr fun v => ?_
      rw [pv_complete (C := C) a v]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, h]
    · have := C.neutral a c hac
      ext i j
      exact (IsEmpty.false j).elim

/-- **Two maps out of `κ ⊗ κ` agreeing on the joined pairs of opened points are equal.** -/
theorem eq_of_pv_pairs {Y : Word (Option ι)} (f g : F.homSpan (.tensor codeLetter codeLetter) Y)
    (h : ∀ (a : J₀) (i j : Fin D),
      Φ.map f a a *ᵥ (Φ.J codeLetter codeLetter a a *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
          (I₂ := fun m => Φ.Idx codeLetter m a) a (C.pv a i) (C.pv a j)) =
        Φ.map g a a *ᵥ (Φ.J codeLetter codeLetter a a *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
          (I₂ := fun m => Φ.Idx codeLetter m a) a (C.pv a i) (C.pv a j))) : f = g := by
  refine eq_of_joined C f g fun a c i η => ?_
  by_cases hac : a = c
  · subst hac
    rw [pv_complete (C := C) a η, relTensorVec_sum_right']
    simp only [relTensorVec_smul_right', Matrix.mulVec_sum, Matrix.mulVec_smul, h]
  · have := C.neutral a c hac
    have h0 : relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m c) a
        (C.pv a i) η = 0 := by
      funext ⟨b, k₁, k₂⟩
      simp only [relTensorVec, Pi.zero_apply]
      split_ifs with hb
      · subst hb
        exact (IsEmpty.false k₂).elim
      · rfl
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ## Identities of the literal code maps -/

variable (O : CodeOps F)

/-- The counit beside a word, on a joined opened point: the unit point beside the vector. -/
theorem counit_tensor_joined (hO : OpsLiteral C O) {Y : Word (Option ι)}
    (hK : (O.counit ⊗ₖ (1 : Mat F.dim Y Y)) ∈ F.homSpan (.tensor codeLetter Y) (.tensor .empty Y)) (a c : J₀)
    (i : Fin D) (η : Φ.Idx Y a c → ℂ) :
    Φ.map ⟨_, hK⟩ a c *ᵥ (Φ.J codeLetter Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
        (I₂ := fun m => Φ.Idx Y m c) a (C.pv a i) η) =
      Φ.J .empty Y a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (.empty : Word (Option ι)) a m)
        (I₂ := fun m => Φ.Idx Y m c) a (Pi.single (Φ.unitPt a) 1) η := by
  have e := Φ.j_natural O.counitH ⟨1, F.one_mem Y⟩ a c a (C.pv a i) η
  rw [hO.counit a i, Φ.map_one, Matrix.one_mulVec] at e
  exact e

/-- **The counit after a map whose components resolve the identity is the inverse left unitor.** -/
theorem counit_after_reader (hO : OpsLiteral C O) {Y : Word (Option ι)} {M : Mat F.dim Y (.tensor codeLetter Y)}
    (hM : M ∈ F.homSpan _ _) (hsum : ∀ a c, ∑ i, codeCompOf C ⟨M, hM⟩ a c i = 1) :
    (O.counit ⊗ₖ (1 : Mat F.dim Y Y)) * M = ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit).symm := by
  have hK : (O.counit ⊗ₖ (1 : Mat F.dim Y Y)) ∈ F.homSpan (.tensor codeLetter Y) (.tensor .empty Y) :=
    F.tensor_mem O.counit_real.mem (F.one_mem Y)
  have e := Φ.eq_of_map_eq ⟨_, F.comp_mem hM hK⟩ ⟨_, mem_unitL_symm Y⟩ fun a c =>
    Matrix.ext_iff_mulVec.mpr fun ξ => by
      have hs : ∑ i, codeComp C a c i (Φ.map ⟨M, hM⟩ a c *ᵥ ξ) = ξ := by
        simp only [← codeCompOf_mulVec]
        rw [← Matrix.sum_mulVec, hsum a c, Matrix.one_mulVec]
      rw [map_mul_mulVec hM hK, unitL_symm_mulVec, codeLeft_expand (C := C) a c (Φ.map ⟨M, hM⟩ a c *ᵥ ξ),
        Matrix.mulVec_sum]
      simp only [counit_tensor_joined C O hO hK]
      rw [← Matrix.mulVec_sum, ← relTensorVec_sum_right', hs]
  exact congrArg Subtype.val e

/-- **The counit after the copy is the inverse left unitor.** -/
theorem counit_after_copy (hO : OpsLiteral C O) :
    (O.counit ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * O.copy =
      ofEquiv (Equiv.uniqueProd (Index F.dim (codeLetter : Word (Option ι))) Unit).symm := by
  have hK : (O.counit ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) ∈
      F.homSpan (.tensor codeLetter codeLetter) (.tensor .empty codeLetter) :=
    F.tensor_mem O.counit_real.mem (F.one_mem _)
  have e := eq_of_pv C ⟨_, F.comp_mem O.copy_real.mem hK⟩ ⟨_, mem_unitL_symm codeLetter⟩ fun a i => by
    have hc : Φ.map ⟨O.copy, O.copy_real.mem⟩ a a *ᵥ C.pv a i = Φ.J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m a) a (C.pv a i)
          (C.pv a i) := hO.copy a i
    rw [map_mul_mulVec O.copy_real.mem hK, unitL_symm_mulVec, hc, counit_tensor_joined C O hO hK]
  exact congrArg Subtype.val e

/-- **The passage of two codes is an involution.** -/
theorem crossKK_mul_self (hO : OpsLiteral C O) : O.crossKK * O.crossKK = 1 := by
  have e := eq_of_pv_pairs C ⟨_, F.comp_mem O.crossKK_real.mem O.crossKK_real.mem⟩ ⟨1, F.one_mem _⟩ fun a i j => by
    have h1 : ∀ i j : Fin D, Φ.map ⟨O.crossKK, O.crossKK_real.mem⟩ a a *ᵥ (Φ.J codeLetter codeLetter a a *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx codeLetter m a) a (C.pv a i)
          (C.pv a j)) = Φ.J codeLetter codeLetter a a *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
          (I₂ := fun m => Φ.Idx codeLetter m a) a (C.pv a j) (C.pv a i) := fun i j => hO.crossKK a i j
    rw [map_mul_mulVec O.crossKK_real.mem O.crossKK_real.mem, Φ.map_one, Matrix.one_mulVec, h1, h1]
  exact congrArg Subtype.val e

/-- **The counit after the passage of the code past a letter is the counit before it**, up to the unitors. -/
theorem counit_after_crossKY (hO : OpsLiteral C O) (y : ι) :
    ((1 : Mat F.dim (.letter (some y)) (.letter (some y))) ⊗ₖ O.counit) * O.crossKY y =
      ofEquiv (Equiv.prodUnique (Index F.dim (.letter (some y) : Word (Option ι))) Unit).symm *
        (ofEquiv (Equiv.uniqueProd (Index F.dim (.letter (some y) : Word (Option ι))) Unit) *
          (O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y))))) := by
  have hK1 : ((1 : Mat F.dim (.letter (some y)) (.letter (some y))) ⊗ₖ O.counit) ∈
      F.homSpan (.tensor (.letter (some y)) codeLetter) (.tensor (.letter (some y)) .empty) :=
    F.tensor_mem (F.one_mem _) O.counit_real.mem
  have hK2 : (O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y)))) ∈
      F.homSpan (.tensor codeLetter (.letter (some y))) (.tensor .empty (.letter (some y))) :=
    F.tensor_mem O.counit_real.mem (F.one_mem _)
  have hL : (ofEquiv (Equiv.uniqueProd (Index F.dim (.letter (some y) : Word (Option ι))) Unit) :
      Mat F.dim (.tensor .empty (.letter (some y))) (.letter (some y))) ∈ F.homSpan _ _ :=
    F.read_mem (.unitL (.letter (some y) : Word (Option ι)))
  have hLK := F.comp_mem hK2 hL
  have e := eq_of_joined C ⟨_, F.comp_mem (O.crossKY_real y).mem hK1⟩
    ⟨_, F.comp_mem hLK (mem_unitR_symm (.letter (some y)))⟩ fun a c i η => by
      have hy : Φ.map ⟨O.crossKY y, (O.crossKY_real y).mem⟩ a c *ᵥ (Φ.J codeLetter (.letter (some y)) a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx (.letter (some y)) m c) a
            (C.pv a i) η) = Φ.J (.letter (some y)) codeLetter a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m) (I₂ := fun m => Φ.Idx codeLetter m c) c η
            (C.pv c i) := hO.crossKY y a c i η
      have e1 : Φ.map ⟨_, hK1⟩ a c *ᵥ (Φ.J (.letter (some y)) codeLetter a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m) (I₂ := fun m => Φ.Idx codeLetter m c) c η
            (C.pv c i)) = Φ.J (.letter (some y)) .empty a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (.letter (some y)) a m)
            (I₂ := fun m => Φ.Idx (.empty : Word (Option ι)) m c) c η (Pi.single (Φ.unitPt c) 1) := by
        have h := Φ.j_natural ⟨1, F.one_mem (.letter (some y))⟩ O.counitH a c c η (C.pv c i)
        rw [hO.counit c i, Φ.map_one, Matrix.one_mulVec] at h
        exact h
      rw [map_mul_mulVec (O.crossKY_real y).mem hK1, map_mul_mulVec hLK (mem_unitR_symm (.letter (some y))),
        map_mul_mulVec hK2 hL, hy, e1, counit_tensor_joined C O hO hK2, Φ.J_unitL, unitR_symm_mulVec]
  exact congrArg Subtype.val e

/-! ## The literal code maps are algebraic -/

/-- **Literal code maps that are multiples of algebraic matrices are algebraic** (Lemma 17.26): given an algebraic map
whose components along the opened points resolve the identity on a word with a coordinate, the counit after it is
the inverse left unitor, which makes the scalar of the counit algebraic; then the counit after the copy, the
involution of the passage of two codes and the counit after the passage of the code past a letter make the scalars of
the other code maps algebraic. -/
theorem opsLiteral_algebraic (hO : OpsLiteral C O)
    (hcounit : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * O.counit i j))
    (hcopy : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * O.copy i j))
    (hKK : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * O.crossKK i j))
    (hKY : ∀ y, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * O.crossKY y i j))
    {Y : Word (Option ι)} {M : Mat F.dim Y (.tensor codeLetter Y)} (hM : M ∈ F.homSpan _ _)
    (hMalg : ∀ i j, IsAlgebraic ℚ (M i j)) (hsum : ∀ a c, ∑ i, codeCompOf C ⟨M, hM⟩ a c i = 1)
    (j₀ : Index F.dim Y) (u₀ : Index F.dim (codeLetter : Word (Option ι))) :
    (∀ i j, IsAlgebraic ℚ (O.counit i j)) ∧ (∀ i j, IsAlgebraic ℚ (O.copy i j)) ∧
      (∀ i j, IsAlgebraic ℚ (O.crossKK i j)) ∧ ∀ y i j, IsAlgebraic ℚ (O.crossKY y i j) := by
  classical
  -- the counit
  obtain ⟨s₁, A₁, hA₁, hc₁⟩ := ray_of_scaled hcounit
  have hid := counit_after_reader C O hO hM hsum
  have hlam := ofEquiv_ne_zero (Equiv.uniqueProd (Index F.dim Y) Unit).symm j₀
  have hcz : O.counit ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_kronecker, Matrix.zero_mul] at hid
    exact hlam hid.symm
  have hs₁ : IsAlgebraic ℚ s₁ := by
    rw [hc₁, Matrix.smul_kronecker, Matrix.smul_mul] at hid
    exact isAlgebraic_of_smul_eq (AlgEntries.mul (AlgEntries.kronecker hA₁ AlgEntries.one) hMalg)
      (ofEquiv_algebraic _) hid hlam
  have hcounit' : ∀ i j, IsAlgebraic ℚ (O.counit i j) := by
    rw [hc₁]
    exact smul_algebraic hs₁ hA₁
  -- the copy
  obtain ⟨s₂, A₂, hA₂, hc₂⟩ := ray_of_scaled hcopy
  have hs₂ : IsAlgebraic ℚ s₂ := by
    have h := counit_after_copy C O hO
    rw [hc₂, Matrix.mul_smul] at h
    exact isAlgebraic_of_smul_eq (AlgEntries.mul (AlgEntries.kronecker hcounit' AlgEntries.one) hA₂)
      (ofEquiv_algebraic _) h (ofEquiv_ne_zero _ u₀)
  -- the passage of two codes
  obtain ⟨s₃, A₃, hA₃, hc₃⟩ := ray_of_scaled hKK
  have hs₃ : IsAlgebraic ℚ s₃ := by
    have h := crossKK_mul_self C O hO
    rw [hc₃, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two] at h
    have : Nonempty (Index F.dim (.tensor codeLetter codeLetter : Word (Option ι))) := ⟨(u₀, u₀)⟩
    exact IsAlgebraic.of_pow two_pos (isAlgebraic_of_smul_eq (AlgEntries.mul hA₃ hA₃) AlgEntries.one h
      one_ne_zero)
  refine ⟨hcounit', by rw [hc₂]; exact smul_algebraic hs₂ hA₂, by rw [hc₃]; exact smul_algebraic hs₃ hA₃, ?_⟩
  -- the passage of the code past a letter
  intro y
  by_cases hy : Nonempty (Index F.dim (.letter (some y) : Word (Option ι)))
  · obtain ⟨t₀⟩ := hy
    obtain ⟨s₄, A₄, hA₄, hc₄⟩ := ray_of_scaled (hKY y)
    have h := counit_after_crossKY C O hO y
    have hne : O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y))) ≠ 0 := by
      obtain ⟨u, k, hk⟩ : ∃ u k, O.counit u k ≠ 0 := by
        by_contra hc
        exact hcz (Matrix.ext fun u k => not_not.mp fun h => hc ⟨u, k, h⟩)
      intro h0
      have e := congrFun (congrFun h0 (u, t₀)) (k, t₀)
      simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at e
      exact hk e
    have hK : ofEquiv (Equiv.uniqueProd (Index F.dim (.letter (some y) : Word (Option ι))) Unit).symm *
        (ofEquiv (Equiv.prodUnique (Index F.dim (.letter (some y) : Word (Option ι))) Unit) *
          (ofEquiv (Equiv.prodUnique (Index F.dim (.letter (some y) : Word (Option ι))) Unit).symm *
            (ofEquiv (Equiv.uniqueProd (Index F.dim (.letter (some y) : Word (Option ι))) Unit) *
              (O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y))))))) =
        O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y))) := by
      rw [← Matrix.mul_assoc (ofEquiv (Equiv.prodUnique (Index F.dim (.letter (some y) : Word (Option ι))) Unit)),
        ofEquiv_mul_symm, Matrix.one_mul, ← Matrix.mul_assoc, ofEquiv_symm_mul_self', Matrix.one_mul]
    have hKne : ofEquiv (Equiv.prodUnique (Index F.dim (.letter (some y) : Word (Option ι))) Unit).symm *
        (ofEquiv (Equiv.uniqueProd (Index F.dim (.letter (some y) : Word (Option ι))) Unit) *
          (O.counit ⊗ₖ (1 : Mat F.dim (.letter (some y)) (.letter (some y))))) ≠ 0 := by
      intro h0
      rw [h0, Matrix.mul_zero, Matrix.mul_zero] at hK
      exact hne hK.symm
    rw [hc₄, Matrix.mul_smul] at h
    have hs₄ := isAlgebraic_of_smul_eq (AlgEntries.mul (AlgEntries.kronecker AlgEntries.one hcounit') hA₄)
      (AlgEntries.mul (ofEquiv_algebraic _) (AlgEntries.mul (ofEquiv_algebraic _)
        (AlgEntries.kronecker hcounit' AlgEntries.one))) h hKne
    rw [hc₄]
    exact smul_algebraic hs₄ hA₄
  · intro i
    exact (hy ⟨i.1⟩).elim

end CodeLegs

end TypedRecord

end SymPlGH.Evaluation.Ordinary
