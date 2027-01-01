module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# A new code on a sub-algebra of a new code, rescaled (Lemma 15.17)

Lemma 15.17 (the code realized in the opened word of its letters), Lemma 15.17 (the opening as
the sum over the position pairs of its transported lifts: one copy), Lemma 15.17 (the comparison
code on the physical pair).

Let `L` be a new code given at its left letters (`LeftOpenedCode`) and `Q` a projection of its space carrying a special
dagger Frobenius product `m₁` with unit `η₁` (`SubCodeData`) which are the product and the unit of `L` cut to `Q` and
rescaled by a nonzero `κ` of the field: `m₁ = κ Q m (Q ⊗ Q)`, `η₁ = κ⁻¹ Q η`. When the half-passages of `L` and the
passages of the outer codes through `L` keep `Q`, `Q` lies under the projection of `L`, and the range `emb Q embᴴ` at
the opened word is a member natural for the outer codes, the sub-code in orthonormal algebraic coordinates `v` of `Q`
(`v vᴴ = Q`) is a new code given at its left letters (`LeftOpenedCode.subCode`): its isometry is `emb v`, its product
and unit at the opened word are those of `L` scaled by `κ` and `κ⁻¹`, its half-passages are those of `L` read through
`v` (`FrobCode.compressPass`) and its half-passages at the opened word are those of `L`.

The passages of the outer codes through the sub-code are those through `L` read through `v` (`oldMix_subCode`), and
the readers natural for a passage of `L` are natural for its compression (`reader_compressPass`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces Word
open scoped Kronecker

/-! ### Blocks of passages read through an isometry -/

section Blocks

variable {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] {k : ℕ}

/-- **The blocks of a passage read through `v`**: `(1 ⊗ vᴴ) T (v ⊗ 1)` has the blocks `∑ v̄_ib v_jd T_ij`. -/
theorem passageBlock_compress (v : Matrix H (Fin k) ℂ) (T : Matrix (Y × H) (H × Y) ℂ) (b d : Fin k) :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) b d =
      ∑ i, ∑ j, (starRingEnd ℂ (v i b) * v j d) • passageBlock T i j := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_mul]
  have e : ∀ (x : H) (x₁ : Y), (∑ x₂ : Y, ∑ x₃ : H, if y = x₂ then if x₁ = z then
      star (v x₃ b) * T (x₂, x₃) (x, x₁) * v x d else 0 else 0) =
      if x₁ = z then ∑ x₃ : H, star (v x₃ b) * T (y, x₃) (x, x₁) * v x d else 0 := by
    intro x x₁
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def]
  ring

/-- **Readers natural for a passage are natural for its reading through `v`**: if the passage `M` of the outer code
keeps `Q = v vᴴ` and the readers `R` are natural for `T` against `Mᴴ`, they are natural for `(1 ⊗ vᴴ) T (v ⊗ 1)`
against the reading `(vᴴ ⊗ 1) M (1 ⊗ v)` of `M`. -/
theorem reader_compressPass {X : Type} [Fintype X] [DecidableEq X] (v : Matrix H (Fin k) ℂ) (Q : Matrix H H ℂ)
    (hiso : vᴴ * v = 1) (hv : v * vᴴ = Q) (T : Matrix (Y × H) (H × Y) ℂ) (M : Matrix (H × X) (X × H) ℂ)
    (hM : MatrixPassNatural Mᴴ Mᴴ Q) (R : X → Matrix Y Y ℂ)
    (h : ∀ (b d : H) (y : X), passageBlock T b d * R y =
      ∑ b', ∑ y', passageBlock Mᴴ b' d y' y • (R y' * passageBlock T b b')) (b d : Fin k) (y : X) :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) b d * R y =
      ∑ b', ∑ y', passageBlock ((vᴴ ⊗ₖ (1 : Matrix X X ℂ)) * M * ((1 : Matrix X X ℂ) ⊗ₖ v))ᴴ b' d y' y •
        (R y' * passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) b b') := by
  have hadj : ((vᴴ ⊗ₖ (1 : Matrix X X ℂ)) * M * ((1 : Matrix X X ℂ) ⊗ₖ v))ᴴ =
      ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * Mᴴ * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [matrixPassNatural_iff_block] at hM
  have hQv : Q * v = v := by rw [← hv, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have hQ : ∀ l k', ∑ b', v l b' * starRingEnd ℂ (v k' b') = Q l k' := fun l k' => by
    rw [← hv, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  have hb : ∀ (l j : H) (y' : X), ∑ k', Q l k' * passageBlock Mᴴ k' j y' y =
      ∑ w, Q w j * passageBlock Mᴴ l w y' y := by
    intro l j y'
    have e := congrFun (congrFun (hM l j) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
    exact e.symm
  have hcoef : ∀ (l : H) (y' : X), ∑ k', ∑ j, Q l k' * v j d * passageBlock Mᴴ k' j y' y =
      ∑ w, v w d * passageBlock Mᴴ l w y' y := by
    intro l y'
    calc ∑ k', ∑ j, Q l k' * v j d * passageBlock Mᴴ k' j y' y
        = ∑ j, v j d * ∑ k', Q l k' * passageBlock Mᴴ k' j y' y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          ring
      _ = ∑ j, v j d * ∑ w, Q w j * passageBlock Mᴴ l w y' y := by simp only [hb]
      _ = ∑ w, passageBlock Mᴴ l w y' y * ∑ j, Q w j * v j d := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ w, v w d * passageBlock Mᴴ l w y' y := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Matrix.mul_apply, hQv, mul_comm]
  rw [hadj]
  simp only [passageBlock_compress, Matrix.sum_mul, smul_mul_assoc, h, Finset.smul_sum, smul_smul, Matrix.mul_sum,
    mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  trans ∑ i, ∑ l, ∑ y', (starRingEnd ℂ (v i b) * ∑ w, v w d * passageBlock Mᴴ l w y' y) •
    (R y' * passageBlock T i l)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_congr rfl fun (y' : X) _ => Finset.sum_smul (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · symm
    have a : ∀ b' : Fin k, (∑ y' : X, ∑ i : H, ∑ l : H,
        ((∑ k', ∑ j, starRingEnd ℂ (v k' b') * v j d * passageBlock Mᴴ k' j y' y) *
          (starRingEnd ℂ (v i b) * v l b')) • (R y' * passageBlock T i l)) =
        ∑ i : H, ∑ l : H, ∑ y' : X, ((∑ k', ∑ j, starRingEnd ℂ (v k' b') * v j d * passageBlock Mᴴ k' j y' y) *
          (starRingEnd ℂ (v i b) * v l b')) • (R y' * passageBlock T i l) := fun b' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun b' _ => a b', Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Finset.sum_smul, ← hcoef l y']
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp only [← hQ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The mates of passages read through `v` are mates.** -/
theorem compress_mate (v : Matrix H (Fin k) ℂ) {T Td : Matrix (Y × H) (H × Y) ℂ}
    (h : ∀ (y₂ : Y) (h' h : H) (y : Y), Td (y₂, h') (h, y) = starRingEnd ℂ (T (y₂, h) (h', y)))
    (y₂ : Y) (b' b : Fin k) (y : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * Td * (v ⊗ₖ (1 : Matrix Y Y ℂ))) (y₂, b') (b, y) =
      starRingEnd ℂ ((((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ))) (y₂, b) (b', y)) := by
  have e₁ := congrFun (congrFun (passageBlock_compress v Td b' b) y₂) y
  have e₂ := congrFun (congrFun (passageBlock_compress v T b b') y₂) y
  simp only [passageBlock] at e₁ e₂
  rw [e₁, e₂]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [passageBlock, h]
  ring

/-- **A projection kept by a passage read at an opened word is kept by the passage at the opened word**: for an isometry
`E` whose range is kept by the passage `A`, if the passage `(1 ⊗ E)ᴴ A (E ⊗ 1)` keeps `Q`, then `A` keeps `E Q Eᴴ`. -/
theorem passRange_sub {O : Type} [Fintype O] [DecidableEq O] (E : Matrix O H ℂ) (hE : Eᴴ * E = 1)
    (Q : Matrix H H ℂ) (A : Matrix (Y × O) (O × Y) ℂ)
    (hA : A * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ)) * A)
    (hQ : (((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * A * (E ⊗ₖ (1 : Matrix Y Y ℂ))) * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Q) * (((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ * A * (E ⊗ₖ (1 : Matrix Y Y ℂ)))) :
    A * ((E * Q * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Q * Eᴴ)) * A := by
  have r : ∀ {U V W : Type} [Fintype V] (M : Matrix U V ℂ) (N : Matrix V W ℂ),
      (M * N) ⊗ₖ (1 : Matrix Y Y ℂ) = (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (N ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro U V W _ M N
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have l : ∀ {U V W : Type} [Fintype V] (M : Matrix U V ℂ) (N : Matrix V W ℂ),
      (1 : Matrix Y Y ℂ) ⊗ₖ (M * N) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * ((1 : Matrix Y Y ℂ) ⊗ₖ N) := by
    intro U V W _ M N
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have adj : ((1 : Matrix Y Y ℂ) ⊗ₖ E)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [adj] at hQ
  have e1 : E * Q * Eᴴ = E * Eᴴ * (E * Q * Eᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  have e2 : E * Q * Eᴴ = E * Q * Eᴴ * (E * Eᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  calc A * ((E * Q * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))
      = A * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((E * Q * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc A ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)), ← r, ← e1]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * ((((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * A * (E ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (Q ⊗ₖ (1 : Matrix Y Y ℂ))) * (Eᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hA, l, r, r]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Q * Eᴴ)) * (A * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hQ, l, l, r]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Q * Eᴴ)) * A := by
        rw [hA, ← Matrix.mul_assoc, ← l, ← e2]

end Blocks

/-! ### Reference points crossing a sub-code -/

section Flip

variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X] {k : ℕ}

/-- **A reference point crossing a code literally crosses its sub-code literally**: if the passage `M` of the outer
code satisfies `M (s ⊗ P) = (P ⊗ s)` (flipped) and `P v = v` for an isometry `v`, its reading `(vᴴ ⊗ 1) M (1 ⊗ v)`
satisfies the same with the identity of `Fin k`. -/
theorem flip_compress (v : Matrix H (Fin k) ℂ) (hiso : vᴴ * v = 1) (P : Matrix H H ℂ) (hPv : P * v = v)
    (M : Matrix (H × X) (X × H) ℂ) (s : Matrix X Unit ℂ)
    (h : M * (s ⊗ₖ P) = (P ⊗ₖ s).submatrix id (Equiv.prodComm _ _)) :
    (vᴴ ⊗ₖ (1 : Matrix X X ℂ)) * M * ((1 : Matrix X X ℂ) ⊗ₖ v) * (s ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ s).submatrix id (Equiv.prodComm _ _) := by
  have e1 : ((1 : Matrix X X ℂ) ⊗ₖ v) * (s ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (s ⊗ₖ P) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ v) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hPv]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc (vᴴ ⊗ₖ (1 : Matrix X X ℂ)) M, h]
  ext ⟨c, x⟩ ⟨u, c'⟩
  cases u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.submatrix_apply, id,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique,
    Finset.sum_singleton]
  have hv1 : ∑ j, star (v j c) * v j c' = (1 : Matrix (Fin k) (Fin k) ℂ) c c' := by
    rw [← hiso, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  have hP : ∀ x₃, ∑ x₂, P x₃ x₂ * v x₂ c' = v x₃ c' := fun x₃ => by rw [← Matrix.mul_apply, hPv]
  calc _ = (∑ x₃, star (v x₃ c) * ∑ x₂, P x₃ x₂ * v x₂ c') * s x default := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = _ := by
        simp only [hP]
        rw [hv1, Matrix.one_apply]
        split_ifs <;> simp

end Flip

/-! ### The sub-code of a new code -/

section SubCode

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- **The passage of the outer codes through a code realized at `emb v` is the one through `emb` read through `v`.** -/
theorem oldMix_mul (K K' : FrobCode) (w : List (Fin (Charged.dLetters period))) (emb : Matrix (openedIdx S w) K.H ℂ)
    (v : Matrix K.H K'.H ℂ) (o : Bool) :
    oldMix S K' w (emb * v) o = (vᴴ ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) * oldMix S K w emb o *
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ v) := by
  unfold oldMix
  have r : (emb * v) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) =
      (emb ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) * (v ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have l : (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ (emb * v) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ emb) * ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ v) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [r, l, conjTranspose_mul, conjTranspose_kronecker v, conjTranspose_one]
  simp only [Matrix.mul_assoc]

/-- **The data of a sub-code of a new code** (Lemma 15.17): a projection `Q` of the space of `L` under its
projection, a special dagger Frobenius product `m₁` with unit `η₁` supported on `Q` which are the product and the unit
of `L` cut to `Q` and rescaled by a nonzero `κ` of the field, orthonormal algebraic coordinates `v` of `Q`; the
half-passages of `L` and the passages of the outer codes through `L` keep `Q`; and the range `emb Q embᴴ` at the
opened word is a member natural for the outer codes. -/
structure SubCodeData (L : LeftOpenedCode S) (k : ℕ) where
  Q : Matrix L.code.H L.code.H ℂ
  m₁ : Matrix L.code.H (L.code.H × L.code.H) ℂ
  η₁ : Matrix L.code.H Unit ℂ
  idem : Q * Q = Q
  adj : Qᴴ = Q
  supp : SupportedUnitalProduct Q m₁ η₁
  frob : SpecialDaggerFrobeniusMatrix m₁ η₁ Q
  κ : ℂ
  κ_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = κ
  hm : m₁ = κ • (Q * L.code.m * (Q ⊗ₖ Q))
  hη : η₁ = κ⁻¹ • (Q * L.code.η)
  hQP : L.code.P * Q = Q
  v : Matrix L.code.H (Fin k) ℂ
  v_iso : vᴴ * v = 1
  v_range : v * vᴴ = Q
  v_algebraic : ∀ i a, IsAlgebraic ℚ (v i a)
  passKeep : ∀ g, MatrixPassNatural (L.passW g) (L.passW g) Q
  mixKeep : ∀ o, MatrixPassNatural (oldMix S L.code L.word L.emb o)ᴴ (oldMix S L.code L.word L.emb o)ᴴ Q
  full : L.emb * Q * L.embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period L.word))
    (shores (openedKeptWord D period L.word)) (currents (openedKeptWord D period L.word))
    (currents (openedKeptWord D period L.word)) (openedKeptChart S L.word) (openedKeptChart S L.word)
  oldQ : CodeFamily.Carrier.Hom (oldCarrier S L.word) (oldCarrier S L.word) (L.emb * Q * L.embᴴ)

namespace SubCodeData

variable {L : LeftOpenedCode S} {k : ℕ} (Dg : SubCodeData L k)

/-- **The sub-code on the space of `L`**: projection `Q`, product `m₁`, unit `η₁`. -/
def code₁ : FrobCode where
  H := L.code.H
  P := Dg.Q
  m := Dg.m₁
  η := Dg.η₁
  idem := Dg.idem
  adj := Dg.adj
  supp := Dg.supp
  frob := Dg.frob

/-- **The sub-code in the coordinates `v` of its range.** -/
def code : FrobCode := Dg.code₁.compress Dg.v Dg.v_iso Dg.v_range

/-- The half-passages of the sub-code: those of `L` read through `v`. -/
def passW (g : Charged.KeptGrade period) : Matrix (Fin q × Dg.code.H) (Dg.code.H × Fin q) ℂ :=
  Dg.code₁.compressPass Dg.v (L.passW g)

/-- The projection `Q` fixes the range isometry `v`. -/
theorem Qv : Dg.Q * Dg.v = Dg.v := by rw [← Dg.v_range, Matrix.mul_assoc, Dg.v_iso, Matrix.mul_one]

/-- The adjoint `vᴴ` absorbs `Q`. -/
theorem vQ : Dg.vᴴ * Dg.Q = Dg.vᴴ := by rw [← Dg.v_range, ← Matrix.mul_assoc, Dg.v_iso, Matrix.one_mul]

/-- The code projection fixes `v`. -/
theorem Pv : L.code.P * Dg.v = Dg.v := by rw [← Dg.Qv, ← Matrix.mul_assoc, Dg.hQP]

/-- The embedding of the sub-code times its adjoint is the compressed projection `emb Q embᴴ`. -/
theorem emb_ee : (L.emb * Dg.v) * (L.emb * Dg.v)ᴴ = L.emb * Dg.Q * L.embᴴ := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dg.v, Dg.v_range, ← Matrix.mul_assoc]

/-- The embedding of the sub-code times its adjoint, with the identity inserted, is `emb Q embᴴ`. -/
theorem emb_ee1 : (L.emb * Dg.v) * (1 : Matrix (Fin k) (Fin k) ℂ) * (L.emb * Dg.v)ᴴ = L.emb * Dg.Q * L.embᴴ := by
  rw [Matrix.mul_one, Dg.emb_ee]

/-- The embedding of the sub-code is an isometry. -/
theorem embIso : (L.emb * Dg.v)ᴴ * (L.emb * Dg.v) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L.embᴴ, L.embIso, Matrix.one_mul, Dg.v_iso]

/-- The passages of the outer codes through the sub-code are those through `L` read through `v`. -/
theorem oldMix_eq (o : Bool) : oldMix S Dg.code L.word (L.emb * Dg.v) o =
    (Dg.vᴴ ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) * oldMix S L.code L.word L.emb o *
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ Dg.v) :=
  oldMix_mul L.code Dg.code L.word L.emb Dg.v o

/-- The rescaling constant `κ` is algebraic over `ℚ`. -/
theorem κ_algebraic : IsAlgebraic ℚ Dg.κ := by
  obtain ⟨t, -, ht⟩ := Dg.κ_field
  rw [← ht]
  exact isAlgebraic_complexEmbedding_record D.presentation.field t

/-- Every entry of the projection `Q` is algebraic over `ℚ`. -/
theorem Q_algebraic : ∀ i j, IsAlgebraic ℚ (Dg.Q i j) := by
  rw [← Dg.v_range]
  exact AlgEntries.mul Dg.v_algebraic (AlgEntries.conjTranspose Dg.v_algebraic)

/-- The passage `passW` of the sub-code satisfies the Frobenius passage laws. -/
theorem passW_laws (g : Charged.KeptGrade period) : FrobPassLaws Dg.code (Dg.passW g) :=
  Dg.code₁.compressPass_laws Dg.v Dg.v_iso Dg.v_range (Dg.passKeep g)
    (by
      show (L.passW g)ᴴ * L.passW g * (Dg.Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
        Dg.Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
      rw [(L.passW_laws g).iso, Matrix.one_mul])
    (by
      show L.passW g * (L.passW g)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Dg.Q) =
        (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Dg.Q
      rw [(L.passW_laws g).coiso, Matrix.one_mul])
    (by
      show MatrixPassNatural (successiveCablePassage (L.passW g) (L.passW g)) (L.passW g) Dg.m₁
      rw [Dg.hm, Matrix.mul_assoc]
      exact ((Dg.passKeep g).mul ((L.passW_laws g).mul.mul
        (MatrixPassNatural.kronecker (Dg.passKeep g) (Dg.passKeep g)))).smul Dg.κ)
    (by
      show MatrixPassNatural (unitCarrierPassage (H := Fin q)) (L.passW g) Dg.η₁
      rw [Dg.hη]
      exact ((Dg.passKeep g).mul (L.passW_laws g).unit).smul Dg.κ⁻¹)

end SubCodeData

/-- **The sub-code of a new code is a new code** (Lemma 15.17): the sub-code in the coordinates `v` of its range,
realized at the opened word of `L` by `emb v`, with the product and the unit of `L` at the opened word scaled by `κ`
and `κ⁻¹`, the half-passages of `L` read through `v` and the half-passages of `L` at the opened word. -/
def LeftOpenedCode.subCode (L : LeftOpenedCode S) {k : ℕ} (Dg : SubCodeData L k) : LeftOpenedCode S where
  code := Dg.code
  word := L.word
  kept := L.kept
  emb := L.emb * Dg.v
  embIso := Dg.embIso
  embAlgebraic := AlgEntries.mul L.embAlgebraic Dg.v_algebraic
  full := by
    have h := Dg.full
    rw [← Dg.emb_ee] at h
    exact h
  proj := by
    have h := Dg.full
    rw [← Dg.emb_ee1] at h
    exact h
  unitW := Dg.κ⁻¹ • L.unitW
  unitMem := by
    obtain ⟨t, ht, htk⟩ := Dg.κ_field
    have e : Dg.κ⁻¹ = D.presentation.field.complexEmbedding t⁻¹ := by rw [map_inv₀, htk]
    rw [e]
    exact currentCodeMapBank_smul (Lp) L.unitMem (inv_ne_zero ht)
  unitEq := by
    show (L.emb * Dg.v)ᴴ * (Dg.κ⁻¹ • L.unitW) = Dg.vᴴ * Dg.η₁
    rw [Dg.hη, conjTranspose_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, L.unitEq,
      ← Matrix.mul_assoc, Dg.vQ]
  mulW := Dg.κ • L.mulW
  mulMem := by
    obtain ⟨t, ht, htk⟩ := Dg.κ_field
    rw [← htk]
    exact currentCodeMapBank_smul (Lp) L.mulMem ht
  mulEq := by
    show (L.emb * Dg.v)ᴴ * (Dg.κ • L.mulW) * ((L.emb * Dg.v) ⊗ₖ (L.emb * Dg.v)) = Dg.vᴴ * Dg.m₁ * (Dg.v ⊗ₖ Dg.v)
    rw [Dg.hm, conjTranspose_mul, Matrix.mul_kronecker_mul]
    calc Dg.vᴴ * L.embᴴ * (Dg.κ • L.mulW) * ((L.emb ⊗ₖ L.emb) * (Dg.v ⊗ₖ Dg.v))
        = Dg.κ • (Dg.vᴴ * (L.embᴴ * L.mulW * (L.emb ⊗ₖ L.emb)) * (Dg.v ⊗ₖ Dg.v)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Dg.vᴴ * (Dg.κ • (Dg.Q * L.code.m * (Dg.Q ⊗ₖ Dg.Q))) * (Dg.v ⊗ₖ Dg.v) := by
          rw [L.mulEq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_kronecker_mul, Dg.Qv, ← Matrix.mul_assoc Dg.vᴴ Dg.Q, Dg.vQ]
  passW := Dg.passW
  passW_laws := Dg.passW_laws
  passA a ha h := L.passA a ha h
  passMem := L.passMem
  passEq a ha h := (Dg.code₁.compressPass_emb Dg.v L.emb (L.passA a ha h)).trans
    (congrArg (Dg.code₁.compressPass Dg.v) (L.passEq a ha h))
  passRange a ha h := by
    have e := passRange_sub L.emb L.embIso Dg.Q (L.passA a ha h) (L.passRange a ha h)
      (by rw [L.passEq a ha h]; exact Dg.passKeep _)
    rw [← Dg.emb_ee] at e
    exact e
  mateW m y₂ h' h y := compress_mate Dg.v (L.mateW m) y₂ h' h y
  readerNew x hx hsh b d y := by
    have e := reader_compressPass Dg.v Dg.Q Dg.v_iso Dg.v_range (L.passW _) _ (Dg.mixKeep _)
      (fun y => (S.rd x).proj y) (fun b d y => L.readerNew x hx hsh b d y) b d y
    rw [← Dg.oldMix_eq] at e
    exact e
  readerNewR x hx hsh b d y := by
    have e := reader_compressPass Dg.v Dg.Q Dg.v_iso Dg.v_range (L.passW _) _ (Dg.mixKeep _)
      (fun y => srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y *
        (srcMat D (Charged.keptGradeOf period x hx))ᴴ)
      (fun b d y => L.readerNewR x hx hsh b d y) b d y
    rw [← Dg.oldMix_eq] at e
    exact e
  oldE := by
    have h := Dg.oldQ
    rw [← Dg.emb_ee] at h
    exact h
  oldP := by
    have h := Dg.oldQ
    rw [← Dg.emb_ee1] at h
    exact h
  oldMul := L.oldMul.smul Dg.κ
  oldUnit := L.oldUnit.smul Dg.κ⁻¹
  oldPass a ha h := L.oldPass a ha h
  P_algebraic := Dg.code₁.compress_P_algebraic Dg.v Dg.v_iso Dg.v_range
  m_algebraic := Dg.code₁.compress_m_algebraic Dg.v Dg.v_iso Dg.v_range Dg.v_algebraic (by
    show ∀ i p, IsAlgebraic ℚ (Dg.m₁ i p)
    rw [Dg.hm]
    intro i p
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Dg.κ_algebraic.mul (AlgEntries.mul (AlgEntries.mul Dg.Q_algebraic L.m_algebraic)
      (AlgEntries.kronecker Dg.Q_algebraic Dg.Q_algebraic) i p))
  η_algebraic := Dg.code₁.compress_η_algebraic Dg.v Dg.v_iso Dg.v_range Dg.v_algebraic (by
    show ∀ i u, IsAlgebraic ℚ (Dg.η₁ i u)
    rw [Dg.hη]
    intro i u
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Dg.κ_algebraic.inv.mul (AlgEntries.mul Dg.Q_algebraic L.η_algebraic i u))
  passW_algebraic g := AlgEntries.mul (AlgEntries.mul (AlgEntries.kronecker AlgEntries.one
    (AlgEntries.conjTranspose Dg.v_algebraic)) (L.passW_algebraic g)) (AlgEntries.kronecker Dg.v_algebraic
    AlgEntries.one)
  flipL := by
    have e := flip_compress Dg.v Dg.v_iso L.code.P Dg.Pv _ _ L.flipL
    rw [← Dg.oldMix_eq] at e
    exact e
  flipR := by
    have e := flip_compress Dg.v Dg.v_iso L.code.P Dg.Pv _ _ L.flipR
    rw [← Dg.oldMix_eq] at e
    exact e

end SubCode

end SymPlGH.Evaluation.Odd.Record
