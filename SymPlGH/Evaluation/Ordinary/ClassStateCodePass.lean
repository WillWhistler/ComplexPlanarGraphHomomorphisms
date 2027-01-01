module

public import SymPlGH.Evaluation.Ordinary.ClassFieldPassage
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening
public import SymPlGH.Evaluation.Symmetric.GradeAssembly

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code passes the state extras

See Section 17. Let `t` be a state of the even pair
`Y = A A` and `W = c (1 ⊗ t)` its passage by the strand, with blocks `W_y`. When every `W_y` lies in
the code `D`, the code passes `t`: the passage of the pair carrying the code past the
state is the state on the other side (`state_code_passes`), in the matrix form
`passK Y (1 ⊗ t) = (t ⊗ 1) passK ∅` of the extension of the first opening (`codePassK`).

The argument of the text uses the second expectation, of `W' = c* (t ⊗ I)`. Its blocks are the
transposes of the blocks of `W` (`pairCable_star`: the conjugate of the cable is the cable with the
pair indices of input and output exchanged, since the four-cycle is invariant under the
reversal of both of its port pairs, `four_rev`). So `W'_i ∈ D` follows from `W_i ∈ D` and
`Dᵗ = D` (`code_transpose_mem`), without a second channel. Then for `X ∈ D`, by commutativity of
`D` (`code_mul_comm`) and `c c* = 1` (`pairCable_coisometry`), the cabled passage of
`vec X ⊗ t` is `t ⊗ vec X` (`pair_passes_vec`). The columns of `P_K` are vectors of elements of
`D`, which gives the passage form.

For the odd field state of an ordinary sheet this is `fieldState_code_passes`.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open CategoryTheory MonoidalCategory
open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Code

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The code is commutative. -/
theorem code_mul_comm {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) (hY : Y ∈ C.code) :
    X * Y = Y * X := by
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨c, h1, h2⟩ := C.exists_mul_atom hX a
    rw [h1, h2]
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul, hy, hz]
  | smul r y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul, hy]

/-- The code is transpose-closed once its atoms are. -/
theorem code_transpose_mem (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ C.code) : Xᵀ ∈ C.code := by
  induction hX using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact transpose a
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ r hy

/-- The columns of the code projection are vectors of elements of the code. -/
theorem codePK_column_mem (q : Fin n × Fin n) :
    (Matrix.of fun i j => codePK C (i, j) q) ∈ C.code := by
  have e : (Matrix.of fun i j => codePK C (i, j) q) =
      ∑ a, (star (C.P a q.1 q.2) / ((Real.sqrt C.d : ℝ) : ℂ) ^ 2) • C.P a := by
    ext i j
    simp only [codePK, codeIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_div₀, Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (C.atom_mem a)

end Code

section Cable

variable {n : ℕ} (D : TriangleData n)

/-- The four-cycle is invariant under the reversal of both port pairs. -/
theorem four_rev (p q r s : Fin n) : fourCycle D (p, q) (r, s) = fourCycle D (s, r) (q, p) := by
  simp only [fourCycle]
  rw [D.symmetric p q, D.symmetric r s, D.symmetric p r, D.symmetric q s]
  ring

/-- **The conjugate of the pair cable** is the pair cable with the pair indices of its input and
output exchanged. -/
theorem pairCable_star (a₁ a₂ x e i₁ i₂ : Fin n) :
    star (pairCable D ((a₁, a₂), x) (e, (i₁, i₂))) = pairCable D ((i₁, i₂), x) (e, (a₁, a₂)) := by
  simp only [pairCable, star_sum, star_mul', four_conj_rot]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [four_rev D a₁ e f i₁, four_rev D a₂ f x i₂]

/-- The pair cable is a coisometry. -/
theorem pairCable_coisometry : pairCable D * (pairCable D)ᴴ = 1 :=
  (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp (pairCable_unitary D)

/-- The block `W_y` of the passage of a state, as an operator on the strand. -/
def stateBlock (t : Fin n × Fin n → ℂ) (y : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => stateW D t (y, i) j

/-- **The cabled passage of `vec X ⊗ t`** is `t ⊗ vec X`, for `X` in a commutative
transpose-closed code containing the blocks of the passage of `t` Lemma 17.7. -/
theorem pair_passes_vec (C : CodeAtoms (Fin n)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    {t : Fin n × Fin n → ℂ} (hW : ∀ y, stateBlock D t y ∈ C.code)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) (y : Fin n × Fin n) (x₁' x₂' : Fin n) :
    ∑ x₁, ∑ x₂, ∑ y', (∑ y'', pairCable D (y, x₁') (x₁, y'') * pairCable D (y'', x₂') (x₂, y')) *
        X x₁ x₂ * t y' = t y * X x₁' x₂' := by
  -- the inner sum over the state is the block `W_{y''}`
  have step1 : ∀ x₁, ∑ x₂, ∑ y', (∑ y'', pairCable D (y, x₁') (x₁, y'') *
        pairCable D (y'', x₂') (x₂, y')) * X x₁ x₂ * t y' =
      ∑ y'', pairCable D (y, x₁') (x₁, y'') * (X * (stateBlock D t y'')ᵀ) x₁ x₂' := by
    intro x₁
    simp only [stateBlock, stateW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    refine Finset.sum_congr rfl fun y'' _ => ?_
    ring
  have comm : ∀ y'', X * (stateBlock D t y'')ᵀ = (stateBlock D t y'')ᵀ * X := fun y'' =>
    code_mul_comm C hX (code_transpose_mem C transpose (hW y''))
  simp only [step1, comm]
  -- the passage of the blocks of `W` is `t ⊗ I`
  have inner : ∀ z, ∑ x₁, ∑ y'', pairCable D (y, x₁') (x₁, y'') * stateW D t (y'', z) x₁ =
      if x₁' = z then t y else 0 := by
    intro z
    have e : ∀ x₁ y'', stateW D t (y'', z) x₁ =
        ∑ y', star (pairCable D (y', z) (x₁, y'')) * t y' := by
      intro x₁ y''
      obtain ⟨y''₁, y''₂⟩ := y''
      simp only [stateW]
      refine Finset.sum_congr rfl fun y' _ => ?_
      obtain ⟨y'₁, y'₂⟩ := y'
      rw [pairCable_star]
    simp only [e, Finset.mul_sum]
    have swap : ∀ x₁, ∑ y'', ∑ y', pairCable D (y, x₁') (x₁, y'') *
          (star (pairCable D (y', z) (x₁, y'')) * t y') =
        ∑ y', t y' * (∑ y'', pairCable D (y, x₁') (x₁, y'') * star (pairCable D (y', z) (x₁, y''))) := by
      intro x₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    simp only [swap]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h : ∀ y', ∑ x₁, ∑ y'', pairCable D (y, x₁') (x₁, y'') * star (pairCable D (y', z) (x₁, y'')) =
        if y = y' ∧ x₁' = z then 1 else 0 := by
      intro y'
      have h := congrFun (congrFun (pairCable_coisometry D) (y, x₁')) (y', z)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq] using h
    simp only [h, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc ∑ x₁, ∑ y'', pairCable D (y, x₁') (x₁, y'') * ((stateBlock D t y'')ᵀ * X) x₁ x₂'
      = ∑ z, (∑ x₁, ∑ y'', pairCable D (y, x₁') (x₁, y'') * stateW D t (y'', z) x₁) * X z x₂' := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, stateBlock, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = t y * X x₁' x₂' := by
        simp only [inner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Cable

section Passage

variable {F₁ : Alphabet Unit}

/-- The passage matrix of the code past a word: the braiding of the code range with the word,
read as a matrix Lemma 17.7 and Theorem 13.16. -/
def codePassK (Φ : TypedFamily F₁) (Kin : CodeOpeningInput Φ.passage) (W : Word Unit) :
    Mat F₁.dim (.tensor pair W) (.tensor W pair) :=
  Obj.read (β_ (codeRange Φ Kin) (CodeOpeningData.strictWord Φ W)).hom.hom.f

/-- The passage matrix of the code is the passage of the pair cut down by `P_K`. -/
theorem codePassK_eq (Φ : TypedFamily F₁) (Kin : CodeOpeningInput Φ.passage) (W : Word Unit) :
    codePassK Φ Kin W =
      Φ.passage.c pair W * (Kin.code ⊗ₖ (1 : Matrix (Index F₁.dim W) (Index F₁.dim W) ℂ)) := by
  let _ := Φ.braidedObj
  change Obj.read (((codeRange Φ Kin).obj.p ⊗ₘ (CodeOpeningData.strictWord Φ W).obj.p) ≫
    (β_ (codeRange Φ Kin).obj.X (CodeOpeningData.strictWord Φ W).obj.X).hom) = _
  rw [Obj.read_comp, Obj.read_tensorHom]
  change Φ.passage.c pair W * (Kin.code ⊗ₖ Obj.read (CodeOpeningData.wordP W)) = _
  rw [CodeOpeningData.wordP_eq, Obj.read_id]
  rfl

end Passage

section State

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- A state of the even pair as a matrix of the code alphabet. -/
def pairStateMat (t : Fin n × Fin n → ℂ) : Mat (codeAlphabet D (codePK C)).dim .empty pair :=
  Matrix.of fun x _ => t x

/-- **The code passes a state of the even pair** (Lemma 17.7): if the blocks of the passage of
`t` lie in the code and the code is transpose-closed, then for every typed family on the code
alphabet whose passage of the pair is the cabled four-cycle and every code input with projection
`P_K`, `passK Y (1 ⊗ t) = (t ⊗ 1) passK ∅`. -/
theorem state_code_passes (Φ : TypedFamily (codeAlphabet D (codePK C)))
    (hc : Φ.passage.c pair pair =
      crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair pair)
    (hc₀ : Φ.passage.c pair .empty =
      crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair .empty)
    (Kin : CodeOpeningInput Φ.passage) (hK : Kin.code = codePK C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    {t : Fin n × Fin n → ℂ} (hW : ∀ y, stateBlock D t y ∈ C.code) :
    codePassK Φ Kin pair *
        ((1 : Matrix (Index (codeAlphabet D (codePK C)).dim pair)
          (Index (codeAlphabet D (codePK C)).dim pair) ℂ) ⊗ₖ pairStateMat D C t) =
      (pairStateMat D C t ⊗ₖ (1 : Matrix (Index (codeAlphabet D (codePK C)).dim pair)
          (Index (codeAlphabet D (codePK C)).dim pair) ℂ)) * codePassK Φ Kin .empty := by
  rw [codePassK_eq, codePassK_eq, hc, hc₀, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  ext ⟨y, x₁', x₂'⟩ ⟨q, u⟩
  have lhs : (crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair pair *
      (Kin.code ⊗ₖ pairStateMat D C t)) (y, (x₁', x₂')) (q, u) =
      ∑ x₁, ∑ x₂, ∑ y', (∑ y'', pairCable D (y, x₁') (x₁, y'') * pairCable D (y'', x₂') (x₂, y')) *
        (Matrix.of fun i j => codePK C (i, j) q) x₁ x₂ * t y' := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pairStateMat,
      Matrix.of_apply, hK]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
    rw [crossing_tensor_left_apply]
    simp only [Fintype.sum_prod_type]
    change (∑ a, ∑ b, pairCable D (y, x₁') (x₁, (a, b)) * pairCable D ((a, b), x₂') (x₂, (y₁, y₂))) *
      (codePK C (x₁, x₂) q * t (y₁, y₂)) = _
    ring
  rw [lhs]
  refine (pair_passes_vec D C transpose hW (codePK_column_mem C q) y x₁' x₂').trans ?_
  have hr : ∀ (u₁ : Index (codeAlphabet D (codePK C)).dim .empty)
      (a b : Index (codeAlphabet D (codePK C)).dim pair)
      (u₂ : Index (codeAlphabet D (codePK C)).dim .empty),
      crossing (codeAlphabet D (codePK C)) (codeCross D (codePK C)) pair .empty (u₁, a) (b, u₂) =
        if a = b then 1 else 0 := fun u₁ a b u₂ =>
    crossing_right_empty_apply _ _ pair u₁ a b u₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pairStateMat,
    Matrix.of_apply, Matrix.one_apply, hr, Prod.mk.injEq, ite_and, hK, Fintype.sum_unique]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  left
  change codePK C (x₁', x₂') q = codePK C (x₁', x₂') q * (1 : Matrix Unit Unit ℂ) () u
  simp [Matrix.one_apply]

end State

section Field

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **(Lemma 17.7) for the odd field state of an ordinary sheet**: for every typed family on the code
alphabet of the sheet whose passage of the pair is the cabled four-cycle and every code input with
projection `P_K`, the code passes the normalised field state of every odd residue `r < h` with
`W(r) ≠ 0`. -/
theorem fieldState_code_passes (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M)
    (scale : L.scale = 1)
    (Φ : TypedFamily (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))))
    (hc : Φ.passage.c pair pair = crossing (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))))
        (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
        pair pair)
    (hc₀ : Φ.passage.c pair .empty = crossing (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))))
        (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
        pair .empty)
    (Kin : CodeOpeningInput Φ.passage) (hK : Kin.code = codePK (codeAtomsOf (liftCodeModel L frt)))
    {r : ℕ} (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) :
    codePassK Φ Kin pair *
        ((1 : Matrix (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair)
          (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair) ℂ) ⊗ₖ
          pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
            (fieldT L r)) =
      (pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) (fieldT L r) ⊗ₖ
        (1 : Matrix (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair)
          (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair) ℂ)) *
        codePassK Φ Kin .empty :=
  state_code_passes _ _ Φ hc hc₀ Kin hK (transpose_mem_code (liftCodeModel L frt))
    (fun y => fieldPassage_kraus_mem_code L hdiag scale frt (liftCodeModel L frt) hr hrh hW y)

/-- The typed family of the code alphabet of an ordinary sheet: the cabled four-cycle with the
genuine duality. -/
def liftTypedFamily (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) :
    TypedFamily (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))) :=
  ⟨atomPassage (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt)),
    codeDuals (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))⟩

/-- **(Lemma 17.7) for the odd field state, on the first opening of an ordinary sheet**: the code of
`liftCodeOpeningInput` passes the normalised field state. -/
theorem fieldState_code_passes_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) pair *
        ((1 : Matrix (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair)
          (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair) ℂ) ⊗ₖ
          pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
            (fieldT L r)) =
      (pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) (fieldT L r) ⊗ₖ
        (1 : Matrix (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair)
          (Index (codeAlphabet (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt)))).dim pair) ℂ)) *
        codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) .empty :=
  fieldState_code_passes L hdiag frt scale (liftTypedFamily L hdiag scale frt) rfl rfl
    (liftCodeOpeningInput L hdiag scale frt) rfl hr hrh hW

end Field

end SymPlGH.Evaluation.Ordinary
