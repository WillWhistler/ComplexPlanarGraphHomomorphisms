module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords
public import SymPlGH.Paper.Section15StepsSymmetryCalculusPair
public import SymPlGH.Decision.Spaces.Pair.ListAlgebra
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtBends
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Signed coordinates of a calculus of words cut by `e`, in matrices

Theorem 13.32(a) read in matrices. For a calculus `Cc` of words with the numbering adjoined, cut by `e`
(`NumberedCalculus.NCalc`), with the passages of its letters (`LetterPassages`) and a unitary super fibre `ω` of the
ranges of its central words (Lemma 15.44(iii)):

* `ncFrame Cc`, `ncCalc K`: the frame of the words (the concatenation, the balanced tensor of maps) and the calculus
  at the cut (the maps of `Cc`, the identities `idw`, the crossings of two words, the trace `tr e` of the cut);
* `scLetterW`, `letterPar`: unitary coordinates of the fibre of every letter in which its parity is diagonal;
* `ncSignedCoords`: **signed coordinates of the calculus at the cut**: the coordinates of a word are the products of
  the coordinates of its letters, the reading of a map is its fibre in these coordinates, extended linearly to all
  matrices; faithful, even, functorial, compatible with adjoints and with the balanced tensor (the Kronecker
  product), reading the crossings as the signed exchanges and the closures as the traces.

Paper: Theorem 13.32(a); Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry OrderedCoordinateMatrix
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open scoped Matrix Kronecker ComplexOrder

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-! ### Linear algebra -/

section Linear

/-- **A linear map on a subspace, extended to the whole space** through a complement. -/
def extendL {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (p : Submodule ℂ M)
    (g : p →ₗ[ℂ] N) : M →ₗ[ℂ] N :=
  g ∘ₗ Submodule.projectionOnto p (Submodule.exists_isCompl p).choose (Submodule.exists_isCompl p).choose_spec

theorem extendL_apply {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (p : Submodule ℂ M)
    (g : p →ₗ[ℂ] N) {x : M} (hx : x ∈ p) : extendL p g x = g ⟨x, hx⟩ := by
  unfold extendL
  rw [LinearMap.comp_apply]
  exact congrArg g (Submodule.projectionOnto_apply_left _ ⟨x, hx⟩)

theorem scZmod2_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

/-- `(-1)^{p+q} = (-1)^p (-1)^q` for `p, q ∈ ℤ/2`. -/
theorem neg_one_pow_val_add (p q : ZMod 2) :
    (-1 : ℂ) ^ (p + q).val = (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ q.val := by
  rcases scZmod2_cases p with rfl | rfl <;> rcases scZmod2_cases q with rfl | rfl <;>
    simp [zmod2_val_one, zmod2_one_add_one]

theorem neg_one_pow_val_sq (p : ZMod 2) : (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val = 1 := by
  rcases scZmod2_cases p with rfl | rfl <;> simp [zmod2_val_one]

/-- The sign of the exchange of two homogeneous vectors from their parities. -/
theorem half_sign (x y : ZMod 2) :
    (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ x.val + (-1 : ℂ) ^ y.val - (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val) =
      (-1 : ℂ) ^ (x * y).val := by
  rcases scZmod2_cases x with rfl | rfl <;> rcases scZmod2_cases y with rfl | rfl <;>
    simp [zmod2_val_one] <;> norm_num

/-- **A self-adjoint involution is a diagonal parity in unitary coordinates.** -/
theorem exists_unitary_parity {n : Type} [Fintype n] [DecidableEq n] {γ : Matrix n n ℂ} (hh : γᴴ = γ)
    (hi : γ * γ = 1) : ∃ (W : Matrix n n ℂ) (par : n → ZMod 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      W * γ * Wᴴ = parityOpS par := by
  have hH : γ.IsHermitian := hh
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUu' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hsp : star U * γ * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [hU, Unitary.coe_star, star_star] using this
  have hsq : diagonal (RCLike.ofReal ∘ hH.eigenvalues) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      (1 : Matrix n n ℂ) := by
    rw [← hsp]
    calc star U * γ * U * (star U * γ * U) = star U * (γ * (U * star U) * γ) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUu', Matrix.mul_one, hi, Matrix.mul_one, hUu]
  have hev : ∀ i, (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) = 1 := fun i => by
    have := congrFun (congrFun hsq i) i
    simpa [Matrix.diagonal_mul_diagonal] using this
  let par : n → ZMod 2 := fun i => if hH.eigenvalues i = 1 then 0 else 1
  refine ⟨star U, par, ?_, ?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose, star_star, hUu']
  · rw [← Matrix.star_eq_conjTranspose, star_star, hUu]
  · rw [← Matrix.star_eq_conjTranspose, star_star, hsp]
    unfold parityOpS
    congr 1
    funext i
    have h := hev i
    have hr : hH.eigenvalues i * hH.eigenvalues i = 1 := by exact_mod_cast h
    have h2 : hH.eigenvalues i = 1 ∨ hH.eigenvalues i = -1 := by
      rcases mul_self_eq_one_iff.mp hr with h | h
      · exact Or.inl h
      · exact Or.inr h
    simp only [Function.comp_apply, par]
    rcases h2 with h2 | h2
    · rw [if_pos h2, h2]; simp
    · have : hH.eigenvalues i ≠ 1 := by rw [h2]; norm_num
      rw [if_neg this, h2]; simp [zmod2_val_one]

/-- The signed exchange in unitary coordinates of two diagonal parities: `(B ⊗ A)·flip(A^*P_aA, B^*P_bB)·(A ⊗ B)^*`
is the signed exchange of the parities. -/
theorem superFlipFin_conj {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m n : ℕ}
    (A : Matrix a (Fin m) ℂ) (B : Matrix b (Fin n) ℂ) (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1)
    (pa : a → ZMod 2) (pb : b → ZMod 2) :
    (B ⊗ₖ A) * superFlipFin (Aᴴ * parityOpS pa * A) (Bᴴ * parityOpS pb * B) * (A ⊗ₖ B)ᴴ = superSwap pa pb := by
  have hswap : (B ⊗ₖ A) * ofEquiv (Equiv.prodComm (Fin m) (Fin n)) =
      ofEquiv (Equiv.prodComm a b) * (A ⊗ₖ B) := by
    rw [mul_ofEquiv]
    ext ⟨v, u⟩ ⟨i, j⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.mul_apply, ofEquiv, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
    · simp [mul_comm]
    · intro y _ hy; simp [Prod.ext_iff, hy.symm]
    · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Prod.ext_iff, Ne.symm hy]
    · simp
  have hk1 : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.2, hB.2, Matrix.one_kronecker_one]
  have hc : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ),
      (A ⊗ₖ B) * (X ⊗ₖ Y) * (A ⊗ₖ B)ᴴ = (A * X * Aᴴ) ⊗ₖ (B * Y * Bᴴ) := by
    intro X Y
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have eA : A * (Aᴴ * parityOpS pa * A) * Aᴴ = parityOpS pa := by
    calc A * (Aᴴ * parityOpS pa * A) * Aᴴ = (A * Aᴴ) * parityOpS pa * (A * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA.2, Matrix.one_mul, Matrix.mul_one]
  have eB : B * (Bᴴ * parityOpS pb * B) * Bᴴ = parityOpS pb := by
    calc B * (Bᴴ * parityOpS pb * B) * Bᴴ = (B * Bᴴ) * parityOpS pb * (B * Bᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, Matrix.one_mul, Matrix.mul_one]
  have e1 : A * 1 * Aᴴ = 1 := by rw [Matrix.mul_one, hA.2]
  have e2 : B * 1 * Bᴴ = 1 := by rw [Matrix.mul_one, hB.2]
  unfold superFlipFin
  rw [← Matrix.mul_assoc, hswap, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (A ⊗ₖ B),
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [show (A ⊗ₖ B) * ((1 + (Aᴴ * parityOpS pa * A) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (Bᴴ * parityOpS pb * B) -
      (Aᴴ * parityOpS pa * A) ⊗ₖ (Bᴴ * parityOpS pb * B)) * (A ⊗ₖ B)ᴴ) =
      1 + parityOpS pa ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix a a ℂ) ⊗ₖ parityOpS pb -
        parityOpS pa ⊗ₖ parityOpS pb by
    rw [← Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, hk1]
    rw [hc, hc, hc, eA, eB, e1, e2]]
  ext ⟨v, u⟩ ⟨u', v'⟩
  simp only [Matrix.smul_apply, Matrix.mul_apply, ofEquiv, Matrix.of_apply, Fintype.sum_prod_type,
    Equiv.prodComm_apply, Prod.swap_prod_mk, superSwap, smul_eq_mul]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp only [Prod.mk.injEq, and_self, if_true, one_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, parityOpS,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : u = u' <;> by_cases h2 : v = v'
    · subst h1 h2
      simp only [and_self, if_true, mul_one, one_mul]
      have := half_sign (pa u) (pb v)
      linear_combination this
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  · intro y _ hy; simp [Prod.ext_iff, hy.symm]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Prod.ext_iff, Ne.symm hy]
  · simp

end Linear

/-! ### The frame and the calculus of the words -/

variable (Cc : NCalc)

/-- **The frame of the words**: the words in the letters, with the coordinates `𝒩 ⊗ X_{U₁} ⊗ ⋯`, the concatenation
and the balanced tensor of maps. -/
abbrev ncFrame : MatFrame.{0} where
  Obj := List Cc.D.ι
  L U := wordSpace Cc.D U
  prod U V := U ++ V
  prodMap f g := bTens Cc.D f g

variable {Cc} (K : LetterPassages Cc) (hK : K.NaturalGen)

/-- **The calculus of the words at the cut**: the maps of `Cc`, the identities `idw`, the crossings of two words
(the cabled passages of their letters), and the trace `tr e` of the cut. -/
def ncCalc : CutCalc (ncFrame Cc) where
  maps U V := mors Cc U V
  idm U := idw Cc.D U
  cross U V := ((listRealization Cc).cross (K.centralLetters hK) U V).1
  cutTrace := Matrix.trace (ecut Cc.D)

/-! ### The coordinates of the fibre -/

variable (ω : UnitarySuperFibre (CentralRanges (K.centralLetters hK))
  (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))))

/-- The parity of the fibre of a letter. -/
abbrev letterγ (a : Cc.D.ι) : Matrix (Fin (ListRealization.nn ω [a])) (Fin (ListRealization.nn ω [a])) ℂ :=
  ω.γ (wordRange (K.centralLetters hK) (treeOf [a]))

theorem exists_letter (a : Cc.D.ι) :
    ∃ (W : Matrix (Fin (ListRealization.nn ω [a])) (Fin (ListRealization.nn ω [a])) ℂ)
      (par : Fin (ListRealization.nn ω [a]) → ZMod 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        W * letterγ K hK ω a * Wᴴ = parityOpS par :=
  exists_unitary_parity (ω.selfAdjoint _) (ω.involution _)

/-- **Unitary coordinates of the fibre of a letter** in which its parity is diagonal. -/
def scLetterW (a : Cc.D.ι) : Matrix (Fin (ListRealization.nn ω [a])) (Fin (ListRealization.nn ω [a])) ℂ :=
  (exists_letter K hK ω a).choose

/-- **The parities of the coordinates of a letter.** -/
def letterPar (a : Cc.D.ι) : Fin (ListRealization.nn ω [a]) → ZMod 2 :=
  (exists_letter K hK ω a).choose_spec.choose

theorem scLetterW_unitary (a : Cc.D.ι) :
    (scLetterW K hK ω a)ᴴ * scLetterW K hK ω a = 1 ∧ scLetterW K hK ω a * (scLetterW K hK ω a)ᴴ = 1 :=
  ⟨(exists_letter K hK ω a).choose_spec.choose_spec.1, (exists_letter K hK ω a).choose_spec.choose_spec.2.1⟩

theorem scLetterW_parity (a : Cc.D.ι) :
    scLetterW K hK ω a * letterγ K hK ω a * (scLetterW K hK ω a)ᴴ = parityOpS (letterPar K hK ω a) :=
  (exists_letter K hK ω a).choose_spec.choose_spec.2.2

/-- The coordinates of a letter. -/
abbrev letterS (a : Cc.D.ι) : Type := Fin (ListRealization.nn ω [a])

/-- **The coordinates of the words**: the products of the coordinates of their letters. -/
abbrev wordCoords : WordCoordinates (letterS K hK ω) where
  W := wordOf (letterS K hK ω)
  nil := Equiv.refl _
  cons _ _ := Equiv.refl _

/-- The parity of a coordinate of a word: the sum of the parities of its letters. -/
def wordPar : ∀ U : List Cc.D.ι, wordOf (letterS K hK ω) U → ZMod 2
  | [] => fun _ => 0
  | a :: U => fun s => letterPar K hK ω a s.1 + wordPar U s.2

/-- The coordinates of the fibre of a word. -/
abbrev scWordW (U : List Cc.D.ι) : Matrix (wordOf (letterS K hK ω) U) (Fin (ListRealization.nn ω U)) ℂ :=
  (listRealization Cc).Wword ω (wordCoords K hK ω) (scLetterW K hK ω) U

theorem scWordW_unitary (U : List Cc.D.ι) :
    (scWordW K hK ω U)ᴴ * scWordW K hK ω U = 1 ∧ scWordW K hK ω U * (scWordW K hK ω U)ᴴ = 1 :=
  (listRealization Cc).Wword_unitary ω (wordCoords K hK ω) (scLetterW_unitary K hK ω) U


/-! ### Parities of words -/

theorem parityOpS_kron {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (pa : a → ZMod 2)
    (pb : b → ZMod 2) : parityOpS pa ⊗ₖ parityOpS pb = parityOpS (fun s : a × b => pa s.1 + pb s.2) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [parityOpS, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : i = i' <;> by_cases h2 : j = j'
  · subst h1 h2; simp [neg_one_pow_val_add]
  · simp [h2]
  · simp [h1]
  · simp [h1]

theorem parityOpS_zero {a : Type} [Fintype a] [DecidableEq a] : parityOpS (fun _ : a => (0 : ZMod 2)) = 1 := by
  unfold parityOpS; simp

/-- The tensor identification `Kmat` intertwines the parities. -/
theorem γ_Kmat (U V : List Cc.D.ι) :
    ω.γ (wordRange (K.centralLetters hK) (treeOf (U ++ V))) * (listRealization Cc).Kmat ω U V =
      (listRealization Cc).Kmat ω U V * (ω.γ (wordRange (K.centralLetters hK) (treeOf U)) ⊗ₖ
        ω.γ (wordRange (K.centralLetters hK) (treeOf V))) := by
  unfold ListRealization.Kmat
  rw [← Matrix.mul_assoc, ← ω.even, Matrix.mul_assoc, ω.J_even, Matrix.mul_assoc]

theorem scWordW_cons (a : Cc.D.ι) (U : List Cc.D.ι) :
    scWordW K hK ω ([a] ++ U) = (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U) * ((listRealization Cc).Kmat ω [a] U)ᴴ :=
  rfl

/-- **The parity of the fibre of a word is diagonal** in the coordinates of its letters. -/
theorem scWordW_parity : ∀ U : List Cc.D.ι,
    scWordW K hK ω U * ω.γ (wordRange (K.centralLetters hK) (treeOf U)) * (scWordW K hK ω U)ᴴ =
      parityOpS (wordPar K hK ω U)
  | [] => by
    have h1 : ω.γ (wordRange (K.centralLetters hK) (treeOf ([] : List Cc.D.ι))) = 1 := ω.unit_even
    rw [h1, Matrix.mul_one, (scWordW_unitary K hK ω []).2]
    exact parityOpS_zero.symm
  | a :: U => by
    have ih := scWordW_parity U
    have hk := (listRealization Cc).Kmat_unitary ω [a] U
    have hg : ω.γ (wordRange (K.centralLetters hK) (treeOf ([a] ++ U))) * (listRealization Cc).Kmat ω [a] U =
        (listRealization Cc).Kmat ω [a] U * (letterγ K hK ω a ⊗ₖ
          ω.γ (wordRange (K.centralLetters hK) (treeOf U))) := γ_Kmat K hK ω [a] U
    have hmid : ((listRealization Cc).Kmat ω [a] U)ᴴ * ω.γ (wordRange (K.centralLetters hK) (treeOf ([a] ++ U))) *
        (listRealization Cc).Kmat ω [a] U = letterγ K hK ω a ⊗ₖ ω.γ (wordRange (K.centralLetters hK) (treeOf U)) := by
      rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hk.1, Matrix.one_mul]
    have key : (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U) * ((listRealization Cc).Kmat ω [a] U)ᴴ *
        ω.γ (wordRange (K.centralLetters hK) (treeOf ([a] ++ U))) *
        ((scLetterW K hK ω a ⊗ₖ scWordW K hK ω U) * ((listRealization Cc).Kmat ω [a] U)ᴴ)ᴴ =
        parityOpS (fun s : letterS K hK ω a × wordOf (letterS K hK ω) U =>
          letterPar K hK ω a s.1 + wordPar K hK ω U s.2) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have e : (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U) * ((listRealization Cc).Kmat ω [a] U)ᴴ *
            ω.γ (wordRange (K.centralLetters hK) (treeOf ([a] ++ U))) *
            ((listRealization Cc).Kmat ω [a] U * (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U)ᴴ) =
          (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U) * (((listRealization Cc).Kmat ω [a] U)ᴴ *
              ω.γ (wordRange (K.centralLetters hK) (treeOf ([a] ++ U))) * (listRealization Cc).Kmat ω [a] U) *
              (scLetterW K hK ω a ⊗ₖ scWordW K hK ω U)ᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e, hmid, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        scLetterW_parity, ih, parityOpS_kron]
    exact key

/-- The parity of a joined word is the sum of the parities of its parts. -/
theorem wordPar_append : ∀ (U V : List Cc.D.ι) (s : wordOf (letterS K hK ω) (U ++ V)),
    wordPar K hK ω (U ++ V) s = wordPar K hK ω U ((wordCoords K hK ω).appendEquiv U V s).1 +
      wordPar K hK ω V ((wordCoords K hK ω).appendEquiv U V s).2
  | [], V, s => by
    show wordPar K hK ω V s = 0 + wordPar K hK ω V s
    rw [zero_add]
  | a :: U, V, s => by
    have ih := wordPar_append U V s.2
    show letterPar K hK ω a s.1 + wordPar K hK ω (U ++ V) s.2 =
      (letterPar K hK ω a s.1 + wordPar K hK ω U ((wordCoords K hK ω).appendEquiv U V s.2).1) +
        wordPar K hK ω V ((wordCoords K hK ω).appendEquiv U V s.2).2
    rw [ih, add_assoc]

/-! ### The crossing of two words -/

/-- **The reading of the crossing of two words** is the super flip conjugated by the identifications. -/
theorem psi_cross_words (U V : List Cc.D.ι) :
    (listRealization Cc).psi ω ((listRealization Cc).cross (K.centralLetters hK) U V) =
      (listRealization Cc).Kmat ω V U * superFlipFin (ω.γ (wordRange (K.centralLetters hK) (treeOf U)))
        (ω.γ (wordRange (K.centralLetters hK) (treeOf V))) * ((listRealization Cc).Kmat ω U V)ᴴ := by
  rw [ListRealization.psi, ListRealization.lift_cross, ω.map_comp, ω.map_comp, ← ListRealization.adjoint_cT,
    ω.map_adjoint]
  have hb : ω.map (β_ (wordRange (K.centralLetters hK) (treeOf U)) (wordRange (K.centralLetters hK) (treeOf V))).hom =
      ω.J (wordRange (K.centralLetters hK) (treeOf V)) (wordRange (K.centralLetters hK) (treeOf U)) *
        superFlipFin (ω.γ (wordRange (K.centralLetters hK) (treeOf U)))
          (ω.γ (wordRange (K.centralLetters hK) (treeOf V))) *
          (ω.J (wordRange (K.centralLetters hK) (treeOf U)) (wordRange (K.centralLetters hK) (treeOf V)))ᴴ := by
    rw [← ω.braiding, Matrix.mul_assoc, (ω.j_unitary _ _).2, Matrix.mul_one]
  rw [hb]
  unfold ListRealization.Kmat
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem γ_eq_wordW (U : List Cc.D.ι) :
    ω.γ (wordRange (K.centralLetters hK) (treeOf U)) =
      (scWordW K hK ω U)ᴴ * parityOpS (wordPar K hK ω U) * scWordW K hK ω U := by
  rw [← scWordW_parity]
  have h := (scWordW_unitary K hK ω U).1
  calc ω.γ (wordRange (K.centralLetters hK) (treeOf U))
      = ((scWordW K hK ω U)ᴴ * scWordW K hK ω U) * ω.γ (wordRange (K.centralLetters hK) (treeOf U)) *
          ((scWordW K hK ω U)ᴴ * scWordW K hK ω U) := by rw [h, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The coordinate reading of the crossing of two words is the signed exchange.** -/
theorem Phi_cross_words (U V : List Cc.D.ι) :
    (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω)
        ((listRealization Cc).cross (K.centralLetters hK) U V) =
      (superSwap (wordPar K hK ω U) (wordPar K hK ω V)).submatrix ((wordCoords K hK ω).appendEquiv V U)
        ((wordCoords K hK ω).appendEquiv U V) := by
  have hVU := (listRealization Cc).Wword_append ω (wordCoords K hK ω) (Wa := scLetterW K hK ω) V U
  have hUV := (listRealization Cc).Wword_append ω (wordCoords K hK ω) (Wa := scLetterW K hK ω) U V
  have k1 := ((listRealization Cc).Kmat_unitary ω V U).1
  have k2 := ((listRealization Cc).Kmat_unitary ω U V).1
  rw [ListRealization.Phi, psi_cross_words, hVU, hUV, γ_eq_wordW K hK ω U, γ_eq_wordW K hK ω V]
  rw [← superFlipFin_conj (scWordW K hK ω U) (scWordW K hK ω V) (scWordW_unitary K hK ω U) (scWordW_unitary K hK ω V)
    (wordPar K hK ω U) (wordPar K hK ω V)]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_submatrix]
  calc (scWordW K hK ω V ⊗ₖ scWordW K hK ω U).submatrix ((wordCoords K hK ω).appendEquiv V U) id *
        ((listRealization Cc).Kmat ω V U)ᴴ *
        ((listRealization Cc).Kmat ω V U * superFlipFin ((scWordW K hK ω U)ᴴ * parityOpS (wordPar K hK ω U) *
          scWordW K hK ω U) ((scWordW K hK ω V)ᴴ * parityOpS (wordPar K hK ω V) * scWordW K hK ω V) *
          ((listRealization Cc).Kmat ω U V)ᴴ) *
        ((listRealization Cc).Kmat ω U V * ((scWordW K hK ω U ⊗ₖ scWordW K hK ω V)ᴴ).submatrix id
          ((wordCoords K hK ω).appendEquiv U V))
      = (scWordW K hK ω V ⊗ₖ scWordW K hK ω U).submatrix ((wordCoords K hK ω).appendEquiv V U) id *
          (((listRealization Cc).Kmat ω V U)ᴴ * (listRealization Cc).Kmat ω V U) *
          superFlipFin ((scWordW K hK ω U)ᴴ * parityOpS (wordPar K hK ω U) * scWordW K hK ω U)
            ((scWordW K hK ω V)ᴴ * parityOpS (wordPar K hK ω V) * scWordW K hK ω V) *
          (((listRealization Cc).Kmat ω U V)ᴴ * (listRealization Cc).Kmat ω U V) *
          ((scWordW K hK ω U ⊗ₖ scWordW K hK ω V)ᴴ).submatrix id ((wordCoords K hK ω).appendEquiv U V) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [k1, k2, Matrix.mul_one, Matrix.mul_one]
        exact ListRealization.submatrix_mul_mul_submatrix _ _ _ _ _

/-! ### The reading of all matrices -/

/-- **The reading of the matrices of two words**: the coordinate reading of the maps of the calculus, extended
linearly to all matrices. -/
def omegaL (U V : List Cc.D.ι) :
    Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ →ₗ[ℂ] Matrix (wordOf (letterS K hK ω) V) (wordOf (letterS K hK ω) U) ℂ :=
  extendL (mors Cc U V) ((listRealization Cc).PhiL ω (wordCoords K hK ω) (scLetterW K hK ω) U V)

omit K hK in
/-- A map of the calculus as a map of the words. -/
def homOf {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} (hf : f ∈ mors Cc U V) :
    (listRealization Cc).obj U ⟶ (listRealization Cc).obj V :=
  ⟨f, hf⟩

omit K hK in
@[simp] theorem homOf_val {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ}
    (hf : f ∈ mors Cc U V) : (homOf hf).1 = f := rfl

theorem omegaL_apply {U V : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ} (hf : f ∈ mors Cc U V) :
    omegaL K hK ω U V f = (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) (homOf hf) :=
  extendL_apply _ _ hf

theorem Phi_eq {U V : List Cc.D.ι} (F : (listRealization Cc).obj U ⟶ (listRealization Cc).obj V) :
    (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) F =
      scWordW K hK ω V * (listRealization Cc).psi ω F * (scWordW K hK ω U)ᴴ := rfl


/-! ### Closures are traces -/

/-- **Closures by cups are traces of matrices** (the hypothesis of the trace clause; at the printed family, *closures
are traces*): a conjugate pair for the full range of every word, whose closures of the lift of every map `f` of the
word, on the right and on the left, are scalars `c` with `tr f = c · tr e`. -/
structure WordClosures where
  pair : ∀ U : List Cc.D.ι, ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK)))
    (wordRange (K.centralLetters hK) (treeOf U))
  right : ∀ (U : List Cc.D.ι) (f : (listRealization Cc).obj U ⟶ (listRealization Cc).obj U), ∃ c : ℂ,
    (pair U).s ≫ ((listRealization Cc).lift (K.centralLetters hK) f ▷ (pair U).dual) ≫
        (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint (pair U).s = c • 𝟙 _ ∧
      Matrix.trace f.1 = c * Matrix.trace (ecut Cc.D)
  left : ∀ (U : List Cc.D.ι) (f : (listRealization Cc).obj U ⟶ (listRealization Cc).obj U), ∃ c : ℂ,
    (pair U).r ≫ ((pair U).dual ◁ (listRealization Cc).lift (K.centralLetters hK) f) ≫
        (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint (pair U).r = c • 𝟙 _ ∧
      Matrix.trace f.1 = c * Matrix.trace (ecut Cc.D)

/-- Every map of the full range of a word is the lift of a map of the calculus. -/
theorem exists_lift_eq {U : List Cc.D.ι}
    (g : wordRange (K.centralLetters hK) (treeOf U) ⟶ wordRange (K.centralLetters hK) (treeOf U)) :
    ∃ f : (listRealization Cc).obj U ⟶ (listRealization Cc).obj U,
      (listRealization Cc).lift (K.centralLetters hK) f = g := by
  refine ⟨eqToHom ((listRealization Cc).real_treeOf U).symm ≫ und g ≫ eqToHom ((listRealization Cc).real_treeOf U),
    ext_und ?_⟩
  show eqToHom ((listRealization Cc).real_treeOf U) ≫ (eqToHom ((listRealization Cc).real_treeOf U).symm ≫ und g ≫
    eqToHom ((listRealization Cc).real_treeOf U)) ≫ eqToHom ((listRealization Cc).real_treeOf U).symm = und g
  simp
  erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

include ω in
/-- Scalars of the unit are determined by the fibre. -/
theorem smul_id_unit_inj {a b : ℂ}
    (h : a • 𝟙 (𝟙_ (CentralRanges (K.centralLetters hK))) = b • 𝟙 (𝟙_ (CentralRanges (K.centralLetters hK)))) :
    a = b := by
  have h1 := congrArg ω.map h
  rw [map_smul, map_smul, ω.map_id] at h1
  have := congrFun (congrFun h1 ω.unitIdx) ω.unitIdx
  simpa using this

omit K hK in
/-- The trace of the cut is the trace of the identity of the empty word. -/
theorem trace_ecut_eq : Matrix.trace (ecut Cc.D) = Matrix.trace (idw Cc.D []) := by
  rw [idw, Matrix.trace_kronecker]
  simp [projW]

omit K hK in
/-- **The trace of the cut is not zero** when `e ≠ 0`. -/
theorem trace_ecut_ne_zero (he : Cc.D.e ≠ 0) : Matrix.trace (ecut Cc.D) ≠ 0 := by
  rw [trace_ecut_eq]
  intro h
  apply id_unit_ne_zero (Cc := Cc) he
  apply Subtype.ext
  have e : (idw Cc.D [])ᴴ * idw Cc.D [] = idw Cc.D [] := by rw [idw_herm, idw_idem]
  rw [← e] at h
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h

variable {K hK} in
/-- **The closure of a map of a word is the trace of its reading** (Theorem 13.32(a)(ii)): `tr f = tr e · tr ψ(f)`. -/
theorem trace_eq_psi (Q : WordClosures K hK) (he : Cc.D.e ≠ 0) {U : List Cc.D.ι}
    (f : (listRealization Cc).obj U ⟶ (listRealization Cc).obj U) :
    Matrix.trace f.1 = Matrix.trace (ecut Cc.D) * Matrix.trace ((listRealization Cc).psi ω f) := by
  set P := Q.pair U
  have h1 : (λ_ (wordRange (K.centralLetters hK) (treeOf U))).inv ≫ (P.s ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint P.r) ≫ (ρ_ _).hom = 𝟙 _ := by
    have z := congrArg (fun t => (λ_ (wordRange (K.centralLetters hK) (treeOf U))).inv ≫ t ≫
      (ρ_ (wordRange (K.centralLetters hK) (treeOf U))).hom) P.zag
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at z
    exact z
  have h2 : (λ_ P.dual).inv ≫ (P.r ▷ P.dual) ≫ (α_ _ _ _).hom ≫
      (P.dual ◁ (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint P.s) ≫
        (ρ_ _).hom = 𝟙 _ := by
    have z := congrArg (fun t => (λ_ P.dual).inv ≫ t ≫ (ρ_ P.dual).hom) P.dualPair.zag
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, ConjugatePair.dualPair_s,
      ConjugatePair.dualPair_r, ConjugatePair.dualPair_dual] at z
    exact z
  have h3 : ∀ g : wordRange (K.centralLetters hK) (treeOf U) ⟶ wordRange (K.centralLetters hK) (treeOf U),
      P.r ≫ (P.dual ◁ g) ≫ (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint P.r =
        P.s ≫ (g ▷ P.dual) ≫ (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))).adjoint P.s := by
    intro g
    obtain ⟨f', rfl⟩ := exists_lift_eq K hK g
    obtain ⟨c1, hc1, ht1⟩ := Q.right U f'
    obtain ⟨c2, hc2, ht2⟩ := Q.left U f'
    have hc : c2 = c1 := mul_right_cancel₀ (trace_ecut_ne_zero he) (ht2.symm.trans ht1)
    rw [hc2, hc1, hc]
  obtain ⟨c, hc, htr⟩ := Q.right U f
  have key := ω.closure_pair_eq_trace P.r P.s h1 h2 h3 ((listRealization Cc).lift (K.centralLetters hK) f)
  rw [hc] at key
  have hcc := smul_id_unit_inj K hK ω key
  rw [htr, hcc, mul_comm]
  rfl


/-! ### The signed coordinates -/

omit K hK in
/-- The trace of a matrix conjugated by unitary coordinates. -/
theorem trace_conj_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (A : Matrix n n ℂ) : Matrix.trace (W * A * Wᴴ) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

section Fields

variable {U V W : List Cc.D.ι}

theorem omega_faithful (f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ) (hf : f ∈ mors Cc U V)
    (h0 : omegaL K hK ω U V f = 0) : f = 0 := by
  rw [omegaL_apply K hK ω hf] at h0
  have h00 : (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω)
      (0 : (listRealization Cc).obj U ⟶ (listRealization Cc).obj V) = 0 := by
    rw [← ListRealization.PhiL_apply, map_zero]
  have := (listRealization Cc).Phi_injective ω (wordCoords K hK ω) (scLetterW_unitary K hK ω)
    (h0.trans h00.symm)
  exact congrArg Subtype.val this

theorem Phi_even (F : (listRealization Cc).obj U ⟶ (listRealization Cc).obj V) :
    (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) F * parityOpS (wordPar K hK ω U) =
      parityOpS (wordPar K hK ω V) * (listRealization Cc).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) F := by
  rw [Phi_eq, ← scWordW_parity K hK ω U, ← scWordW_parity K hK ω V]
  have hU := (scWordW_unitary K hK ω U).1
  have hV := (scWordW_unitary K hK ω V).1
  have hev := ω.even ((listRealization Cc).lift (K.centralLetters hK) F)
  have e1 : scWordW K hK ω V * (listRealization Cc).psi ω F * (scWordW K hK ω U)ᴴ *
        (scWordW K hK ω U * ω.γ (wordRange (K.centralLetters hK) (treeOf U)) * (scWordW K hK ω U)ᴴ) =
      scWordW K hK ω V * ((listRealization Cc).psi ω F *
        ω.γ (wordRange (K.centralLetters hK) (treeOf U))) * (scWordW K hK ω U)ᴴ := by
    calc _ = scWordW K hK ω V * (listRealization Cc).psi ω F *
          ((scWordW K hK ω U)ᴴ * scWordW K hK ω U) * ω.γ (wordRange (K.centralLetters hK) (treeOf U)) *
            (scWordW K hK ω U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : scWordW K hK ω V * ω.γ (wordRange (K.centralLetters hK) (treeOf V)) * (scWordW K hK ω V)ᴴ *
        (scWordW K hK ω V * (listRealization Cc).psi ω F * (scWordW K hK ω U)ᴴ) =
      scWordW K hK ω V * (ω.γ (wordRange (K.centralLetters hK) (treeOf V)) *
        (listRealization Cc).psi ω F) * (scWordW K hK ω U)ᴴ := by
    calc _ = scWordW K hK ω V * ω.γ (wordRange (K.centralLetters hK) (treeOf V)) *
          ((scWordW K hK ω V)ᴴ * scWordW K hK ω V) * (listRealization Cc).psi ω F *
            (scWordW K hK ω U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, e2, ListRealization.psi, hev]

theorem omega_even (f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ) (hf : f ∈ mors Cc U V) :
    omegaL K hK ω U V f * parityOpS (wordPar K hK ω U) = parityOpS (wordPar K hK ω V) * omegaL K hK ω U V f := by
  rw [omegaL_apply K hK ω hf]
  exact Phi_even (K := K) (hK := hK) (ω := ω) (F := homOf hf)

theorem omega_comp (f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ)
    (g : Matrix (wordSpace Cc.D W) (wordSpace Cc.D V) ℂ) (hf : f ∈ mors Cc U V) (hg : g ∈ mors Cc V W) :
    omegaL K hK ω U W (g * f) = omegaL K hK ω V W g * omegaL K hK ω U V f := by
  rw [omegaL_apply K hK ω hf, omegaL_apply K hK ω hg, omegaL_apply K hK ω (IsMor.comp hf hg)]
  exact (listRealization Cc).Phi_comp ω (wordCoords K hK ω) (scLetterW_unitary K hK ω) (homOf hf) (homOf hg)

theorem omega_id (U : List Cc.D.ι) : omegaL K hK ω U U (idw Cc.D U) = 1 := by
  rw [omegaL_apply K hK ω (IsMor.idw U)]
  exact (listRealization Cc).Phi_id ω (wordCoords K hK ω) (scLetterW_unitary K hK ω) U

theorem omega_adj (f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ) (hf : f ∈ mors Cc U V) :
    omegaL K hK ω V U fᴴ = (omegaL K hK ω U V f)ᴴ := by
  rw [omegaL_apply K hK ω hf, omegaL_apply K hK ω (IsMor.adj hf)]
  exact (listRealization Cc).Phi_adjoint ω (wordCoords K hK ω) (Wa := scLetterW K hK ω) (homOf hf)

theorem omega_prod {U' V' : List Cc.D.ι} (f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ)
    (g : Matrix (wordSpace Cc.D V') (wordSpace Cc.D U') ℂ) (hf : f ∈ mors Cc U V) (hg : g ∈ mors Cc U' V') :
    omegaL K hK ω (U ++ U') (V ++ V') (bTens Cc.D f g) =
      (omegaL K hK ω U V f ⊗ₖ omegaL K hK ω U' V' g).submatrix ((wordCoords K hK ω).appendEquiv V V')
        ((wordCoords K hK ω).appendEquiv U U') := by
  rw [omegaL_apply K hK ω hf, omegaL_apply K hK ω hg, omegaL_apply K hK ω (IsMor.bTens hf hg)]
  have h := (listRealization Cc).Phi_tensor ω (wordCoords K hK ω) (Wa := scLetterW K hK ω) (homOf hf) (homOf hg)
  refine Eq.trans ?_ h
  congr 1
  apply Subtype.ext
  have hb := isMor_props (IsMor.bTens hf hg)
  rw [Obj.ncomp_val, Obj.ncomp_val, Obj.tensorHom_val]
  change bTens Cc.D f g = idw Cc.D (V ++ V') * bTens Cc.D f g * idw Cc.D (U ++ U')
  rw [hb.2.1, hb.2.2]

theorem omega_cross (U V : List Cc.D.ι) :
    omegaL K hK ω (U ++ V) (V ++ U) ((listRealization Cc).cross (K.centralLetters hK) U V).1 =
      (superSwap (wordPar K hK ω U) (wordPar K hK ω V)).submatrix ((wordCoords K hK ω).appendEquiv V U)
        ((wordCoords K hK ω).appendEquiv U V) := by
  rw [omegaL_apply K hK ω (U := U ++ V) (V := V ++ U) ((listRealization Cc).cross (K.centralLetters hK) U V).2]
  exact Phi_cross_words K hK ω U V

theorem omega_trace (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) (f : Matrix (wordSpace Cc.D U) (wordSpace Cc.D U) ℂ)
    (hf : f ∈ mors Cc U U) : Matrix.trace f = Matrix.trace (ecut Cc.D) * Matrix.trace (omegaL K hK ω U U f) := by
  rw [omegaL_apply K hK ω hf, Phi_eq, trace_conj_unitary _ (scWordW_unitary K hK ω U).1]
  exact trace_eq_psi ω Q he (homOf hf)

end Fields

/-- A cast of a pair along an equality of its second factor is the cast of the second coordinate. -/
theorem cast_pair_snd {A B B' : Type} (h' : B = B') (h : (A × B) = (A × B')) (s : A × B) :
    cast h s = (s.1, cast h' s.2) := by
  subst h'; rfl

/-- **The splittings of the coordinates of the words are associative**: splitting `(U ++ V) ++ W` twice from the
left and `U ++ (V ++ W)` twice from the right give the same three coordinates. -/
theorem wordAppend_assoc : ∀ (U V W : List Cc.D.ι) (h : (U ++ V) ++ W = U ++ (V ++ W))
    (s : wordOf (letterS K hK ω) ((U ++ V) ++ W)),
    (((wordCoords K hK ω).appendEquiv U (V ++ W) (cast (congrArg (wordOf (letterS K hK ω)) h) s)).1,
        (wordCoords K hK ω).appendEquiv V W
          ((wordCoords K hK ω).appendEquiv U (V ++ W) (cast (congrArg (wordOf (letterS K hK ω)) h) s)).2) =
      (((wordCoords K hK ω).appendEquiv U V ((wordCoords K hK ω).appendEquiv (U ++ V) W s).1).1,
        ((wordCoords K hK ω).appendEquiv U V ((wordCoords K hK ω).appendEquiv (U ++ V) W s).1).2,
        ((wordCoords K hK ω).appendEquiv (U ++ V) W s).2)
  | [], _, _, _, _ => rfl
  | a :: U, V, W, h, s => by
    have ih := wordAppend_assoc U V W (List.append_assoc U V W) s.2
    have hc : cast (congrArg (wordOf (letterS K hK ω)) h) s =
        (s.1, cast (congrArg (wordOf (letterS K hK ω)) (List.append_assoc U V W)) s.2) :=
      cast_pair_snd (A := letterS K hK ω a) (congrArg (wordOf (letterS K hK ω)) (List.append_assoc U V W)) _ s
    have e1 := congrArg Prod.fst ih
    have e2 := congrArg Prod.snd ih
    rw [hc]
    exact Prod.ext (Prod.ext rfl e1) e2

/-- **The splitting with the empty word on the left** is the identification of the coordinates. -/
theorem wordAppend_unitL (I U : List Cc.D.ι) (h : I ++ U = U) (s : wordOf (letterS K hK ω) (I ++ U)) :
    ((wordCoords K hK ω).appendEquiv I U s).2 = cast (congrArg (wordOf (letterS K hK ω)) h) s := by
  cases I with
  | nil => rfl
  | cons a I =>
    exfalso
    have hl := congrArg List.length h
    simp only [List.cons_append, List.length_cons, List.length_append] at hl
    omega

/-- **The splitting with the empty word on the right** is the identification of the coordinates. -/
theorem wordAppend_unitR : ∀ (U I : List Cc.D.ι) (h : U ++ I = U) (s : wordOf (letterS K hK ω) (U ++ I)),
    ((wordCoords K hK ω).appendEquiv U I s).1 = cast (congrArg (wordOf (letterS K hK ω)) h) s
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | a :: U, [], h, s => by
    have e := wordAppend_unitR U [] (List.append_nil U) s.2
    have hc := cast_pair_snd (A := letterS K hK ω a) (congrArg (wordOf (letterS K hK ω)) (List.append_nil U))
      (congrArg (wordOf (letterS K hK ω)) h) s
    exact (show ((wordCoords K hK ω).appendEquiv (a :: U) [] s).1 =
      (s.1, cast (congrArg (wordOf (letterS K hK ω)) (List.append_nil U)) s.2) from Prod.ext rfl e).trans hc.symm
  | _ :: U, _ :: _, h, _ => by
    exfalso
    have hl := congrArg List.length h
    simp only [List.cons_append, List.length_cons, List.length_append] at hl
    omega

/-- **Signed coordinates of the calculus of the words at the cut** (Theorem 13.32(a)): the coordinates of a word are
the products of the coordinates of its letters, in which the parities of the letters are diagonal; the reading of a
map of the calculus is its fibre in these coordinates. -/
def ncSignedCoords (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) : CutSignedCoords (ncCalc K hK) where
  S U := wordOf (letterS K hK ω) U
  par U := wordPar K hK ω U
  split U V := (wordCoords K hK ω).appendEquiv U V
  par_split U V s := wordPar_append K hK ω U V s
  split_assoc := wordAppend_assoc K hK ω
  split_unitL := wordAppend_unitL K hK ω
  split_unitR := wordAppend_unitR K hK ω
  ω U V := omegaL K hK ω U V
  faithful f hf h0 := omega_faithful K hK ω f hf h0
  even f hf := omega_even K hK ω f hf
  comp f g hf hg := omega_comp K hK ω f g hf hg
  id U := omega_id K hK ω U
  adj f hf := omega_adj K hK ω f hf
  prod f g hf hg := omega_prod K hK ω f g hf hg
  cross U V := omega_cross K hK ω U V
  cutTrace_ne := trace_ecut_ne_zero he
  trace f hf := omega_trace K hK ω he Q f hf

/-- The coordinates of the empty word are a point. -/
theorem ncSignedCoords_S_nil (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) :
    (ncSignedCoords K hK ω he Q).S [] = Unit := rfl

/-- The coordinates of the empty word are a point, as an equivalence. -/
def ncSignedCoords_S_nilEquiv (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) :
    (ncSignedCoords K hK ω he Q).S [] ≃ Unit := Equiv.refl _

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
