module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtWords

/-!
# Signed coordinates read through the generation isometries

The proof of Lemma 15.72 (*the calculus of the lifts*): for the generating wire we take the bundle of the generating
wire of Lemma 15.44(iii) with the numbering adjoined, so that its strings contain the products of lifts at any
places. Here: a calculus `KB` of words in letters of any universe (`wordListFrame`) is read through isometries `E W` of
its words into words of the calculus `Cc` of the generating wire (`GenIsometries`), letter by letter. The
coordinates of a letter `B` are those of the range of the even projection `ω(P_B)` (`exists_even_range`), the
coordinates of a word are the products of those of its letters, and the reading of a map `f` is
`V_{W'}^* ω(E_{W'} f E_W^*) V_W`.

* `GenIsometries KB`: the isometries and their laws;
* `Vk`: the coordinates of the range of a word; `Vk_iso`, `Vk_proj`, `Vk_par`, `Vk_append`;
* `transferCoords`: **signed coordinates of `KB`** from those of `Cc` (`ncSignedCoords`).

Paper: the proof of Lemma 15.72 (*the calculus of the lifts*); Theorem 13.32(a).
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

universe u

/-- **The frame of the words in letters of any universe**, with the concatenation and a product of matrices. -/
abbrev wordListFrame {Λ : Type u} (Lf : List Λ → Type) [∀ W, Fintype (Lf W)] [∀ W, DecidableEq (Lf W)]
    (pm : ∀ {U U' V V' : List Λ}, Matrix (Lf U') (Lf U) ℂ → Matrix (Lf V') (Lf V) ℂ →
      Matrix (Lf (U' ++ V')) (Lf (U ++ V)) ℂ) : MatFrame.{u} where
  Obj := List Λ
  L := Lf
  prod U V := U ++ V
  prodMap f g := pm f g

variable {Cc : NCalc} (K : LetterPassages Cc) (hK : K.NaturalGen)
  (ω : UnitarySuperFibre (CentralRanges (K.centralLetters hK))
    (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))))

/-! ### Matrices read on equal words -/

theorem rx_mem {u u' v v' : List Cc.D.ι} (hu : u = u') (hv : v = v')
    {x : Matrix (wordSpace Cc.D v) (wordSpace Cc.D u) ℂ} (hx : x ∈ mors Cc u v) : rx hu hv x ∈ mors Cc u' v' := by
  subst hu; subst hv; exact hx

theorem omegaL_rx {u u' v v' : List Cc.D.ι} (hu : u = u') (hv : v = v')
    (x : Matrix (wordSpace Cc.D v) (wordSpace Cc.D u) ℂ) :
    omegaL K hK ω u' v' (rx hu hv x) = (omegaL K hK ω u v x).submatrix
      (Equiv.cast (congrArg (wordOf (letterS K hK ω)) hv.symm))
      (Equiv.cast (congrArg (wordOf (letterS K hK ω)) hu.symm)) := by
  subst hu; subst hv
  ext i j; rfl

/-! ### Linear algebra of submatrices and parities -/

theorem parityOpS_split {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (e : α ≃ β × γ) (p : α → ZMod 2) (q : β → ZMod 2) (r : γ → ZMod 2)
    (h : ∀ s, p s = q (e s).1 + r (e s).2) :
    parityOpS p = (parityOpS q ⊗ₖ parityOpS r).submatrix e e := by
  rw [parityOpS_kron]
  ext i j
  simp only [parityOpS, Matrix.submatrix_apply, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs with hij
  · subst hij; rw [h]
  · rfl

theorem parityOpS_herm {α : Type} [Fintype α] [DecidableEq α] (p : α → ZMod 2) : (parityOpS p)ᴴ = parityOpS p := by
  unfold parityOpS
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rcases scZmod2_cases (p i) with h | h <;> simp [h, zmod2_val_one]

/-- The signed exchange as the exchange followed by the sign `(-1)^{|s||s'|}`. -/
theorem superSwap_eq {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (pa : a → ZMod 2)
    (pb : b → ZMod 2) :
    superSwap pa pb = ofEquiv (Equiv.prodComm a b) * ((1 / 2 : ℂ) • (1 + parityOpS pa ⊗ₖ (1 : Matrix b b ℂ) +
      (1 : Matrix a a ℂ) ⊗ₖ parityOpS pb - parityOpS pa ⊗ₖ parityOpS pb)) := by
  ext ⟨v, u⟩ ⟨u', v'⟩
  simp only [Matrix.mul_apply, ofEquiv, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodComm_apply,
    Prod.swap_prod_mk, superSwap, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp only [Prod.mk.injEq, and_self, if_true, one_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, parityOpS,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : u = u' <;> by_cases h2 : v = v'
    · subst h1 h2
      simp only [and_self, if_true, mul_one, one_mul]
      have := half_sign (pa u) (pb v)
      linear_combination -this
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  · intro y _ hy; simp [Prod.ext_iff, hy.symm]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Prod.ext_iff, Ne.symm hy]
  · simp

/-- **The signed exchange read through isometries carrying parities**: `(B ⊗ A)^* σ (A ⊗ B) = σ`. -/
theorem superSwap_conj_isometry {a a₀ b b₀ : Type} [Fintype a] [DecidableEq a] [Fintype a₀] [DecidableEq a₀]
    [Fintype b] [DecidableEq b] [Fintype b₀] [DecidableEq b₀] (A : Matrix a₀ a ℂ) (B : Matrix b₀ b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (pa₀ : a₀ → ZMod 2) (pb₀ : b₀ → ZMod 2) (pa : a → ZMod 2)
    (pb : b → ZMod 2) (hpa : parityOpS pa₀ * A = A * parityOpS pa) (hpb : parityOpS pb₀ * B = B * parityOpS pb) :
    (B ⊗ₖ A)ᴴ * superSwap pa₀ pb₀ * (A ⊗ₖ B) = superSwap pa pb := by
  rw [superSwap_eq, superSwap_eq]
  have hswap : (B ⊗ₖ A)ᴴ * ofEquiv (Equiv.prodComm a₀ b₀) = ofEquiv (Equiv.prodComm a b) * (A ⊗ₖ B)ᴴ := by
    rw [mul_ofEquiv]
    ext ⟨v, u⟩ ⟨i, j⟩
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, id,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.mul_apply, ofEquiv, Matrix.of_apply, Fintype.sum_prod_type,
      star_mul']
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
    · simp [mul_comm]
    · intro y _ hy; simp [Prod.ext_iff, hy.symm]
    · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Prod.ext_iff, Ne.symm hy]
    · simp
  have hk : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]
  have hc : ∀ (X : Matrix a₀ a₀ ℂ) (Y : Matrix b₀ b₀ ℂ),
      (A ⊗ₖ B)ᴴ * (X ⊗ₖ Y) * (A ⊗ₖ B) = (Aᴴ * X * A) ⊗ₖ (Bᴴ * Y * B) := by
    intro X Y
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have eA : Aᴴ * parityOpS pa₀ * A = parityOpS pa := by rw [Matrix.mul_assoc, hpa, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  have eB : Bᴴ * parityOpS pb₀ * B = parityOpS pb := by rw [Matrix.mul_assoc, hpb, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  have e1 : Aᴴ * 1 * A = 1 := by rw [Matrix.mul_one, hA]
  have e2 : Bᴴ * 1 * B = 1 := by rw [Matrix.mul_one, hB]
  rw [← Matrix.mul_assoc ((B ⊗ₖ A)ᴴ), hswap, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  rw [← Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_one, hk]
  rw [hc, hc, hc, eA, eB, e1, e2]

/-! ### The isometries of the generation -/

/-- The crossing of two words of the calculus, as a matrix. -/
def crossM (u v : List Cc.D.ι) : Matrix (wordSpace Cc.D (v ++ u)) (wordSpace Cc.D (u ++ v)) ℂ :=
  ((listRealization Cc).cross (K.centralLetters hK) u v).1

theorem crossM_mem (u v : List Cc.D.ι) : crossM K hK u v ∈ mors Cc (u ++ v) (v ++ u) :=
  ((listRealization Cc).cross (K.centralLetters hK) u v).2

variable {Λ : Type u} {Lf : List Λ → Type} [∀ W, Fintype (Lf W)] [∀ W, DecidableEq (Lf W)]
  {pm : ∀ {U U' V V' : List Λ}, Matrix (Lf U') (Lf U) ℂ → Matrix (Lf V') (Lf V) ℂ →
    Matrix (Lf (U' ++ V')) (Lf (U ++ V)) ℂ} (KB : CutCalc (wordListFrame Lf pm))

/-- **The isometries of the generation** (the proof of Lemma 15.72, *the calculus of the lifts*): every word `W` of
`KB` is read through an isometry `E W` into the word `flatW t W` of the generating wire, letter by letter; the maps
of `KB` are read as maps of `Cc`, the products as the balanced tensors, the crossings as the crossings of the words of
the generating wire, and the trace of the cut is the same. -/
structure GenIsometries where
  t : Λ → List Cc.D.ι
  E : ∀ W : List Λ, Matrix (wordSpace Cc.D (flatW t W)) (Lf W) ℂ
  iso : ∀ W, (E W)ᴴ * E W = KB.idm W
  idm_herm : ∀ W, (KB.idm W)ᴴ = KB.idm W
  idm_idem : ∀ W, KB.idm W * KB.idm W = KB.idm W
  idm_mem : ∀ W, KB.idm W ∈ KB.maps W W
  absorb : ∀ {W W' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ), f ∈ KB.maps W W' → KB.idm W' * f = f ∧ f * KB.idm W = f
  mem : ∀ {W W' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ), f ∈ KB.maps W W' →
    E W' * f * (E W)ᴴ ∈ mors Cc (flatW t W) (flatW t W')
  Pl : ∀ B : Λ, Matrix (wordSpace Cc.D (t B)) (wordSpace Cc.D (t B)) ℂ
  Pl_mem : ∀ B, Pl B ∈ mors Cc (t B) (t B)
  Pl_herm : ∀ B, (Pl B)ᴴ = Pl B
  Pl_idem : ∀ B, Pl B * Pl B = Pl B
  nil : E [] * (E [])ᴴ = idw Cc.D []
  cons : ∀ (B : Λ) (W : List Λ), E (B :: W) * (E (B :: W))ᴴ = bTens Cc.D (Pl B) (E W * (E W)ᴴ)
  prod : ∀ {W₁ W₁' W₂ W₂' : List Λ} (f : Matrix (Lf W₁') (Lf W₁) ℂ) (g : Matrix (Lf W₂') (Lf W₂) ℂ),
    f ∈ KB.maps W₁ W₁' → g ∈ KB.maps W₂ W₂' →
    E (W₁' ++ W₂') * pm f g * (E (W₁ ++ W₂))ᴴ =
      rx (flatW_appendW t W₁ W₂).symm (flatW_appendW t W₁' W₂').symm
        (bTens Cc.D (E W₁' * f * (E W₁)ᴴ) (E W₂' * g * (E W₂)ᴴ))
  cross : ∀ W W' : List Λ, E (W' ++ W) * KB.cross W W' * (E (W ++ W'))ᴴ =
    rx (flatW_appendW t W W').symm (flatW_appendW t W' W).symm
      (crossM K hK (flatW t W) (flatW t W') * bTens Cc.D (E W * (E W)ᴴ) (E W' * (E W')ᴴ))
  cutTrace : KB.cutTrace = Matrix.trace (ecut Cc.D)


/-! ### The ranges of the words -/

theorem sub_mul_left {l m n o : Type} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n o ℂ) (e : l → m) :
    M.submatrix e id * N = (M * N).submatrix e id := by
  ext i j; simp [Matrix.mul_apply]

theorem mul_sub_right {l m n o : Type} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n o ℂ) (e : l → o) :
    M * N.submatrix id e = (M * N).submatrix id e := by
  ext i j; simp [Matrix.mul_apply]

section Gen

variable {K hK KB} (G : GenIsometries K hK KB)

theorem GenIsometries.E_idm (W : List Λ) : G.E W * KB.idm W = G.E W := by
  have h : (G.E W * (1 - KB.idm W))ᴴ * (G.E W * (1 - KB.idm W)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, G.idm_herm]
    calc (1 - KB.idm W) * (G.E W)ᴴ * (G.E W * (1 - KB.idm W))
        = (1 - KB.idm W) * ((G.E W)ᴴ * G.E W) * (1 - KB.idm W) := by simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [G.iso, Matrix.sub_mul, Matrix.one_mul, G.idm_idem, sub_self, Matrix.zero_mul]
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp h
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  exact h0.symm

/-- The range projection of a word: `P_W = E_W E_W^*`. -/
def GenIsometries.P (W : List Λ) : Matrix (wordSpace Cc.D (flatW G.t W)) (wordSpace Cc.D (flatW G.t W)) ℂ :=
  G.E W * (G.E W)ᴴ

theorem GenIsometries.P_mem (W : List Λ) : G.P W ∈ mors Cc (flatW G.t W) (flatW G.t W) := by
  have h := G.mem (KB.idm W) (G.idm_mem W)
  rwa [G.E_idm] at h

theorem GenIsometries.P_herm (W : List Λ) : (G.P W)ᴴ = G.P W := by
  rw [GenIsometries.P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem GenIsometries.E_P (W : List Λ) : G.P W * G.E W = G.E W := by
  rw [GenIsometries.P, Matrix.mul_assoc, G.iso, G.E_idm]

theorem GenIsometries.Et_P (W : List Λ) : (G.E W)ᴴ * G.P W = (G.E W)ᴴ := by
  have h := congrArg Matrix.conjTranspose (G.E_P W)
  rwa [Matrix.conjTranspose_mul, G.P_herm] at h

theorem GenIsometries.P_idem (W : List Λ) : G.P W * G.P W = G.P W := by
  have h := G.E_P W
  unfold GenIsometries.P at h ⊢
  rw [← Matrix.mul_assoc, h]

/-- The range projection of a word in the coordinates of the generating wire. -/
def GenIsometries.QP (W : List Λ) :=
  omegaL K hK ω (flatW G.t W) (flatW G.t W) (G.P W)

theorem GenIsometries.QP_herm (W : List Λ) : (G.QP ω W)ᴴ = G.QP ω W := by
  rw [GenIsometries.QP, ← omega_adj K hK ω _ (G.P_mem W), G.P_herm]

theorem GenIsometries.QP_idem (W : List Λ) : G.QP ω W * G.QP ω W = G.QP ω W := by
  rw [GenIsometries.QP, ← omega_comp K hK ω _ _ (G.P_mem W) (G.P_mem W), G.P_idem]

theorem GenIsometries.QP_even (W : List Λ) :
    G.QP ω W * parityOpS (wordPar K hK ω (flatW G.t W)) = parityOpS (wordPar K hK ω (flatW G.t W)) * G.QP ω W :=
  omega_even K hK ω _ (G.P_mem W)

/-- The projection of a letter in the coordinates of the generating wire. -/
def GenIsometries.QL (B : Λ) := omegaL K hK ω (G.t B) (G.t B) (G.Pl B)

theorem GenIsometries.QL_herm (B : Λ) : (G.QL ω B)ᴴ = G.QL ω B := by
  rw [GenIsometries.QL, ← omega_adj K hK ω _ (G.Pl_mem B), G.Pl_herm]

theorem GenIsometries.QL_idem (B : Λ) : G.QL ω B * G.QL ω B = G.QL ω B := by
  rw [GenIsometries.QL, ← omega_comp K hK ω _ _ (G.Pl_mem B) (G.Pl_mem B), G.Pl_idem]

theorem GenIsometries.exists_letterRange (B : Λ) :
    ∃ (rp rn : ℕ) (V : Matrix (wordOf (letterS K hK ω) (G.t B)) (Fin rp ⊕ Fin rn) ℂ), Vᴴ * V = 1 ∧
      V * Vᴴ = G.QL ω B ∧ parityOpS (wordPar K hK ω (G.t B)) * V = V * parityOpS (sumPar rp rn) :=
  exists_even_range (wordPar K hK ω (G.t B)) (G.QL_herm ω B) (G.QL_idem ω B) (omega_even K hK ω _ (G.Pl_mem B))

/-- The even dimension of the range of a letter. -/
def GenIsometries.rp (B : Λ) : ℕ := (G.exists_letterRange ω B).choose

/-- The odd dimension of the range of a letter. -/
def GenIsometries.rn (B : Λ) : ℕ := (G.exists_letterRange ω B).choose_spec.choose

/-- **The coordinates of a letter**: those of the range of its projection, a super space `ℂ^{p|q}`. -/
abbrev GenIsometries.SB (B : Λ) : Type := Fin (G.rp ω B) ⊕ Fin (G.rn ω B)

/-- The isometry of the coordinates of a letter onto the range of its projection. -/
def GenIsometries.VB (B : Λ) : Matrix (wordOf (letterS K hK ω) (G.t B)) (G.SB ω B) ℂ :=
  (G.exists_letterRange ω B).choose_spec.choose_spec.choose

theorem GenIsometries.VB_spec (B : Λ) :
    (G.VB ω B)ᴴ * G.VB ω B = 1 ∧ G.VB ω B * (G.VB ω B)ᴴ = G.QL ω B ∧
      parityOpS (wordPar K hK ω (G.t B)) * G.VB ω B = G.VB ω B * parityOpS (sumPar (G.rp ω B) (G.rn ω B)) :=
  (G.exists_letterRange ω B).choose_spec.choose_spec.choose_spec

/-- The parity of a coordinate of a word: the sum of the parities of its letters. -/
def GenIsometries.bigPar : ∀ W : List Λ, bigWord (G.SB ω) W → ZMod 2
  | [] => fun _ => 0
  | B :: W => fun s => sumPar (G.rp ω B) (G.rn ω B) s.1 + GenIsometries.bigPar W s.2

/-- **The coordinates of the range of a word**, letter by letter. -/
def GenIsometries.Vk : ∀ W : List Λ, Matrix (wordOf (letterS K hK ω) (flatW G.t W)) (bigWord (G.SB ω) W) ℂ
  | [] => Matrix.of fun _ _ => 1
  | B :: W => (G.VB ω B ⊗ₖ GenIsometries.Vk W).submatrix
      ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id

theorem GenIsometries.Vk_iso : ∀ W : List Λ, (G.Vk ω W)ᴴ * G.Vk ω W = 1
  | [] => by
    ext i j
    simp only [GenIsometries.Vk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one]
    change (∑ _x : Unit, (1 : ℂ)) = (1 : Matrix Unit Unit ℂ) i j
    cases i; cases j
    simp
  | B :: W => by
    have ih := GenIsometries.Vk_iso W
    show ((G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id)ᴴ *
      (G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id = 1
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ id _ id (Equiv.bijective _),
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (G.VB_spec ω B).1, ih, Matrix.one_kronecker_one,
      Matrix.submatrix_id_id]

theorem GenIsometries.Vk_proj : ∀ W : List Λ, G.Vk ω W * (G.Vk ω W)ᴴ = G.QP ω W
  | [] => by
    rw [GenIsometries.QP, GenIsometries.P, G.nil]
    change _ = omegaL K hK ω [] [] (idw Cc.D [])
    rw [omega_id]
    ext i j
    simp only [GenIsometries.Vk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one]
    change (∑ _x : Unit, (1 : ℂ)) = (1 : Matrix Unit Unit ℂ) i j
    cases i; cases j
    simp
  | B :: W => by
    have ih := GenIsometries.Vk_proj W
    show (G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id *
      ((G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id)ᴴ =
        omegaL K hK ω (G.t B ++ flatW G.t W) (G.t B ++ flatW G.t W) (G.P (B :: W))
    rw [show G.P (B :: W) = bTens Cc.D (G.Pl B) (G.P W) from G.cons B W,
      omega_prod K hK ω _ _ (G.Pl_mem B) (G.P_mem W), Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, (G.VB_spec ω B).2.1, ih]
    rfl

theorem GenIsometries.Vk_par : ∀ W : List Λ,
    parityOpS (wordPar K hK ω (flatW G.t W)) * G.Vk ω W = G.Vk ω W * parityOpS (G.bigPar ω W)
  | [] => by
    show parityOpS (fun _ => (0 : ZMod 2)) * G.Vk ω [] = G.Vk ω [] * parityOpS (fun _ => (0 : ZMod 2))
    rw [parityOpS_zero, parityOpS_zero, Matrix.one_mul, Matrix.mul_one]
  | B :: W => by
    have ih := GenIsometries.Vk_par W
    have hs := parityOpS_split ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W))
      (wordPar K hK ω (G.t B ++ flatW G.t W)) (wordPar K hK ω (G.t B)) (wordPar K hK ω (flatW G.t W))
      (wordPar_append K hK ω (G.t B) (flatW G.t W))
    show parityOpS (wordPar K hK ω (G.t B ++ flatW G.t W)) *
        (G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id =
      (G.VB ω B ⊗ₖ G.Vk ω W).submatrix ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W)) id *
        parityOpS (fun s : G.SB ω B × bigWord (G.SB ω) W => sumPar (G.rp ω B) (G.rn ω B) s.1 + G.bigPar ω W s.2)
    rw [hs, ← Matrix.submatrix_mul _ _ _ _ id (Equiv.bijective _), sub_mul_left, ← parityOpS_kron,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (G.VB_spec ω B).2.2, ih]

/-! ### The reading of the maps -/

/-- **The reading of a matrix between two words**: `V_{W'}^* ω(E_{W'} x E_W^*) V_W`. -/
def GenIsometries.omB (W W' : List Λ) :
    Matrix (Lf W') (Lf W) ℂ →ₗ[ℂ] Matrix (bigWord (G.SB ω) W') (bigWord (G.SB ω) W) ℂ where
  toFun x := (G.Vk ω W')ᴴ * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) * G.Vk ω W
  map_add' x y := by
    rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem GenIsometries.omB_apply {W W' : List Λ} (x : Matrix (Lf W') (Lf W) ℂ) :
    G.omB ω W W' x =
      (G.Vk ω W')ᴴ * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) * G.Vk ω W := rfl

theorem GenIsometries.conj_sandwich {W W' : List Λ} (x : Matrix (Lf W') (Lf W) ℂ) :
    G.P W' * (G.E W' * x * (G.E W)ᴴ) * G.P W = G.E W' * x * (G.E W)ᴴ := by
  calc G.P W' * (G.E W' * x * (G.E W)ᴴ) * G.P W = (G.P W' * G.E W') * x * ((G.E W)ᴴ * G.P W) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [G.E_P, G.Et_P]

theorem GenIsometries.omega_sandwich {W W' : List Λ} {x : Matrix (Lf W') (Lf W) ℂ} (hx : x ∈ KB.maps W W') :
    omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) =
      G.QP ω W' * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) * G.QP ω W := by
  have hm := G.mem x hx
  conv_lhs => rw [← G.conj_sandwich x]
  rw [omega_comp K hK ω _ _ (G.P_mem W) (IsMor.comp hm (G.P_mem W')),
    omega_comp K hK ω _ _ hm (G.P_mem W')]
  rfl

theorem GenIsometries.QP_mul_omega {W W' : List Λ} {x : Matrix (Lf W') (Lf W) ℂ} (hx : x ∈ KB.maps W W') :
    G.QP ω W' * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) =
      omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) := by
  have hs := G.omega_sandwich ω hx
  calc _ = G.QP ω W' * (G.QP ω W' * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) *
        G.QP ω W) := by conv_lhs => rw [hs]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.QP_idem, ← hs]

theorem GenIsometries.omega_mul_QP {W W' : List Λ} {x : Matrix (Lf W') (Lf W) ℂ} (hx : x ∈ KB.maps W W') :
    omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) * G.QP ω W =
      omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) := by
  have hs := G.omega_sandwich ω hx
  calc _ = G.QP ω W' * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * x * (G.E W)ᴴ) * G.QP ω W *
        G.QP ω W := by conv_lhs => rw [hs]
    _ = _ := by rw [Matrix.mul_assoc _ (G.QP ω W), G.QP_idem, ← hs]

theorem GenIsometries.omB_faithful {W W' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ) (hf : f ∈ KB.maps W W')
    (h0 : G.omB ω W W' f = 0) : f = 0 := by
  rw [G.omB_apply] at h0
  have hX : omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * f * (G.E W)ᴴ) = 0 := by
    rw [G.omega_sandwich ω hf, ← G.Vk_proj, ← G.Vk_proj]
    calc G.Vk ω W' * (G.Vk ω W')ᴴ * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * f * (G.E W)ᴴ) *
          (G.Vk ω W * (G.Vk ω W)ᴴ)
        = G.Vk ω W' * ((G.Vk ω W')ᴴ * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * f * (G.E W)ᴴ) *
            G.Vk ω W) * (G.Vk ω W)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have h1 := omega_faithful K hK ω _ (G.mem f hf) hX
  have h2 : f = (G.E W')ᴴ * (G.E W' * f * (G.E W)ᴴ) * G.E W := by
    calc f = KB.idm W' * f * KB.idm W := by rw [(G.absorb f hf).1, (G.absorb f hf).2]
      _ = _ := by rw [← G.iso, ← G.iso]; simp only [Matrix.mul_assoc]
  rw [h2, h1, Matrix.mul_zero, Matrix.zero_mul]

theorem GenIsometries.omB_even {W W' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ) (hf : f ∈ KB.maps W W') :
    G.omB ω W W' f * parityOpS (G.bigPar ω W) = parityOpS (G.bigPar ω W') * G.omB ω W W' f := by
  have hp' : parityOpS (G.bigPar ω W') * (G.Vk ω W')ᴴ =
      (G.Vk ω W')ᴴ * parityOpS (wordPar K hK ω (flatW G.t W')) := by
    have h := congrArg Matrix.conjTranspose (G.Vk_par ω W')
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, parityOpS_herm, parityOpS_herm, eq_comm] at h
  have hev := omega_even K hK ω _ (G.mem f hf)
  rw [G.omB_apply, Matrix.mul_assoc, ← G.Vk_par ω W, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (parityOpS _), hev,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hp']
  simp only [Matrix.mul_assoc]

theorem GenIsometries.omB_comp {W W' W'' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ) (g : Matrix (Lf W'') (Lf W') ℂ)
    (hf : f ∈ KB.maps W W') (hg : g ∈ KB.maps W' W'') :
    G.omB ω W W'' (g * f) = G.omB ω W' W'' g * G.omB ω W W' f := by
  have e : G.E W'' * (g * f) * (G.E W)ᴴ = (G.E W'' * g * (G.E W')ᴴ) * (G.E W' * f * (G.E W)ᴴ) := by
    calc G.E W'' * (g * f) * (G.E W)ᴴ = G.E W'' * (g * KB.idm W') * f * (G.E W)ᴴ := by
          rw [(G.absorb g hg).2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← G.iso]; simp only [Matrix.mul_assoc]
  rw [G.omB_apply, G.omB_apply, G.omB_apply, e, omega_comp K hK ω _ _ (G.mem f hf) (G.mem g hg)]
  symm
  calc (G.Vk ω W'')ᴴ * omegaL K hK ω (flatW G.t W') (flatW G.t W'') (G.E W'' * g * (G.E W')ᴴ) * G.Vk ω W' *
        ((G.Vk ω W')ᴴ * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * f * (G.E W)ᴴ) * G.Vk ω W)
      = (G.Vk ω W'')ᴴ * (omegaL K hK ω (flatW G.t W') (flatW G.t W'') (G.E W'' * g * (G.E W')ᴴ) *
          (G.Vk ω W' * (G.Vk ω W')ᴴ)) * omegaL K hK ω (flatW G.t W) (flatW G.t W') (G.E W' * f * (G.E W)ᴴ) *
          G.Vk ω W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [G.Vk_proj, G.omega_mul_QP ω hg]; simp only [Matrix.mul_assoc]

theorem GenIsometries.omB_id (W : List Λ) : G.omB ω W W (KB.idm W) = 1 := by
  rw [G.omB_apply, G.E_idm]
  change (G.Vk ω W)ᴴ * G.QP ω W * G.Vk ω W = 1
  rw [← G.Vk_proj, ← Matrix.mul_assoc, G.Vk_iso, Matrix.one_mul, G.Vk_iso]

theorem GenIsometries.omB_adj {W W' : List Λ} (f : Matrix (Lf W') (Lf W) ℂ) (hf : f ∈ KB.maps W W') :
    G.omB ω W' W fᴴ = (G.omB ω W W' f)ᴴ := by
  have e : G.E W * fᴴ * (G.E W')ᴴ = (G.E W' * f * (G.E W)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [G.omB_apply, G.omB_apply, e, omega_adj K hK ω _ (G.mem f hf)]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem GenIsometries.omB_trace (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) {W : List Λ}
    (f : Matrix (Lf W) (Lf W) ℂ) (hf : f ∈ KB.maps W W) :
    Matrix.trace f = KB.cutTrace * Matrix.trace (G.omB ω W W f) := by
  have h1 : Matrix.trace f = Matrix.trace (G.E W * f * (G.E W)ᴴ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, G.iso, (G.absorb f hf).1]
  have h2 : Matrix.trace (omegaL K hK ω (flatW G.t W) (flatW G.t W) (G.E W * f * (G.E W)ᴴ)) =
      Matrix.trace (G.omB ω W W f) := by
    rw [G.omB_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, G.Vk_proj, G.QP_mul_omega ω hf]
  rw [h1, omega_trace K hK ω he Q _ (G.mem f hf), h2, G.cutTrace]

/-! ### The coordinates of joined words -/

/-- The splitting of the coordinates of the word of the generating wire of a joined word, letter by letter. -/
def GenIsometries.splitF : ∀ W₁ W₂ : List Λ,
    wordOf (letterS K hK ω) (flatW G.t (W₁ ++ W₂)) ≃
      wordOf (letterS K hK ω) (flatW G.t W₁) × wordOf (letterS K hK ω) (flatW G.t W₂)
  | [], _ => (Equiv.punitProd _).symm
  | B :: W₁, W₂ => ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂))).trans
      ((Equiv.prodCongr (Equiv.refl _) (GenIsometries.splitF W₁ W₂)).trans ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W₁)).symm (Equiv.refl _))))

theorem GenIsometries.splitF_eq : ∀ (W₁ W₂ : List Λ) (x : wordOf (letterS K hK ω) (flatW G.t (W₁ ++ W₂))),
    G.splitF ω W₁ W₂ x = (wordCoords K hK ω).appendEquiv (flatW G.t W₁) (flatW G.t W₂)
      (Equiv.cast (congrArg (wordOf (letterS K hK ω)) (flatW_appendW G.t W₁ W₂)) x)
  | [], W₂, x => rfl
  | B :: W₁, W₂, x => by
    obtain ⟨x, rfl⟩ : ∃ z : wordOf (letterS K hK ω) (G.t B ++ flatW G.t (W₁ ++ W₂)), z = x := ⟨x, rfl⟩
    have ih := GenIsometries.splitF_eq W₁ W₂ ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).2
    set x' := Equiv.cast (congrArg (fun w => (reflCoords (letterS K hK ω)).W (G.t B ++ w))
      (flatW_appendW G.t W₁ W₂)) x with hx'
    have hc : Equiv.cast (congrArg (wordOf (letterS K hK ω)) (flatW_appendW G.t (B :: W₁) W₂)) x =
        Equiv.cast (congrArg (wordOf (letterS K hK ω)) (List.append_assoc (G.t B) (flatW G.t W₁) (flatW G.t W₂)).symm)
          x' := by
      rw [hx']
      exact (cast_cast _ _ _).symm
    have hA := appendEquiv_assoc (S := letterS K hK ω) (G.t B) (flatW G.t W₁) (flatW G.t W₂) x'
    have hR := appendEquiv_cast_right (reflCoords (letterS K hK ω)) (G.t B) (flatW_appendW G.t W₁ W₂) x
    rw [← hx'] at hR
    rw [hc]
    erw [hA, hR]
    show (((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W₁)).symm
        (((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).1,
          (G.splitF ω W₁ W₂ ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).2).1),
        (G.splitF ω W₁ W₂ ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).2).2) = _
    rw [ih]

theorem GenIsometries.Vk_cons_apply (B : Λ) (W : List Λ) (z : wordOf (letterS K hK ω) (G.t B ++ flatW G.t W))
    (b : G.SB ω B) (y : bigWord (G.SB ω) W) :
    G.Vk ω (B :: W) z (b, y) = G.VB ω B ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W) z).1 b *
      G.Vk ω W ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W) z).2 y := rfl

theorem GenIsometries.Vk_append : ∀ W₁ W₂ : List Λ,
    G.Vk ω (W₁ ++ W₂) = (G.Vk ω W₁ ⊗ₖ G.Vk ω W₂).submatrix (G.splitF ω W₁ W₂) (bigAppend (G.SB ω) W₁ W₂)
  | [], W₂ => by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, GenIsometries.Vk, Matrix.of_apply, one_mul]
    rfl
  | B :: W₁, W₂ => by
    have ih := GenIsometries.Vk_append W₁ W₂
    ext x ⟨b, y⟩
    obtain ⟨x, rfl⟩ : ∃ z : wordOf (letterS K hK ω) (G.t B ++ flatW G.t (W₁ ++ W₂)), z = x := ⟨x, rfl⟩
    rw [show G.Vk ω ((B :: W₁) ++ W₂) x (b, y) = G.Vk ω (B :: (W₁ ++ W₂)) x (b, y) from rfl, G.Vk_cons_apply, ih]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    show _ = G.Vk ω (B :: W₁) (((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t W₁)).symm
        (((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).1,
          (G.splitF ω W₁ W₂ ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).2).1))
        (b, (bigAppend (G.SB ω) W₁ W₂ y).1) *
      G.Vk ω W₂ (G.splitF ω W₁ W₂ ((wordCoords K hK ω).appendEquiv (G.t B) (flatW G.t (W₁ ++ W₂)) x).2).2
        (bigAppend (G.SB ω) W₁ W₂ y).2
    rw [G.Vk_cons_apply, Equiv.apply_symm_apply]
    ring

/-! ### Products and crossings -/

theorem GenIsometries.omegaL_cast_split {W₁ W₂ V₁ V₂ : List Λ}
    (M : Matrix (wordOf (letterS K hK ω) (flatW G.t V₁) × wordOf (letterS K hK ω) (flatW G.t V₂))
      (wordOf (letterS K hK ω) (flatW G.t W₁) × wordOf (letterS K hK ω) (flatW G.t W₂)) ℂ) :
    (M.submatrix ((wordCoords K hK ω).appendEquiv (flatW G.t V₁) (flatW G.t V₂))
        ((wordCoords K hK ω).appendEquiv (flatW G.t W₁) (flatW G.t W₂))).submatrix
      (Equiv.cast (congrArg (wordOf (letterS K hK ω)) (flatW_appendW G.t V₁ V₂)))
      (Equiv.cast (congrArg (wordOf (letterS K hK ω)) (flatW_appendW G.t W₁ W₂))) =
    M.submatrix (G.splitF ω V₁ V₂) (G.splitF ω W₁ W₂) := by
  ext i j
  simp only [Matrix.submatrix_apply]
  rw [G.splitF_eq, G.splitF_eq]

theorem GenIsometries.omB_prod {W₁ W₁' W₂ W₂' : List Λ} (f : Matrix (Lf W₁') (Lf W₁) ℂ)
    (g : Matrix (Lf W₂') (Lf W₂) ℂ) (hf : f ∈ KB.maps W₁ W₁') (hg : g ∈ KB.maps W₂ W₂') :
    G.omB ω (W₁ ++ W₂) (W₁' ++ W₂') (pm f g) =
      (G.omB ω W₁ W₁' f ⊗ₖ G.omB ω W₂ W₂' g).submatrix (bigAppend (G.SB ω) W₁' W₂') (bigAppend (G.SB ω) W₁ W₂) := by
  rw [G.omB_apply, G.prod f g hf hg, omegaL_rx, omega_prod K hK ω _ _ (G.mem f hf) (G.mem g hg)]
  erw [G.omegaL_cast_split ω]
  rw [G.Vk_append, G.Vk_append, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (G.splitF ω W₁' W₂').bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ (G.splitF ω W₁ W₂).bijective, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rfl

theorem GenIsometries.QP_Vk (W : List Λ) : G.QP ω W * G.Vk ω W = G.Vk ω W := by
  rw [← G.Vk_proj, Matrix.mul_assoc, G.Vk_iso, Matrix.mul_one]

theorem GenIsometries.omB_cross (W W' : List Λ) :
    G.omB ω (W ++ W') (W' ++ W) (KB.cross W W') =
      (superSwap (G.bigPar ω W) (G.bigPar ω W')).submatrix (bigAppend (G.SB ω) W' W) (bigAppend (G.SB ω) W W') := by
  rw [G.omB_apply, G.cross W W', omegaL_rx]
  erw [omega_comp K hK ω _ _ (IsMor.bTens (G.P_mem W) (G.P_mem W')) (crossM_mem K hK _ _)]
  have hc := omega_cross K hK ω (flatW G.t W) (flatW G.t W')
  have hp := omega_prod K hK ω _ _ (G.P_mem W) (G.P_mem W')
  erw [hc, hp]
  rw [← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _)]
  erw [G.omegaL_cast_split ω]
  rw [G.Vk_append, G.Vk_append, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (G.splitF ω W' W).bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ (G.splitF ω W W').bijective]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc (superSwap _ _), ← Matrix.mul_kronecker_mul]
  change (G.Vk ω W' ⊗ₖ G.Vk ω W)ᴴ * (superSwap (wordPar K hK ω (flatW G.t W)) (wordPar K hK ω (flatW G.t W')) *
    ((G.QP ω W * G.Vk ω W) ⊗ₖ (G.QP ω W' * G.Vk ω W'))) = _
  rw [G.QP_Vk, G.QP_Vk, ← Matrix.mul_assoc]
  exact superSwap_conj_isometry _ _ (G.Vk_iso ω W) (G.Vk_iso ω W') _ _ _ _ (G.Vk_par ω W) (G.Vk_par ω W')

theorem GenIsometries.bigPar_append : ∀ (W W' : List Λ) (s : bigWord (G.SB ω) (W ++ W')),
    G.bigPar ω (W ++ W') s = G.bigPar ω W (bigAppend (G.SB ω) W W' s).1 + G.bigPar ω W' (bigAppend (G.SB ω) W W' s).2
  | [], W', s => by
    show G.bigPar ω W' s = 0 + G.bigPar ω W' s
    rw [zero_add]
  | B :: W, W', s => by
    have ih := GenIsometries.bigPar_append W W' s.2
    show sumPar (G.rp ω B) (G.rn ω B) s.1 + G.bigPar ω (W ++ W') s.2 =
      (sumPar (G.rp ω B) (G.rn ω B) s.1 + G.bigPar ω W (bigAppend (G.SB ω) W W' s.2).1) +
        G.bigPar ω W' (bigAppend (G.SB ω) W W' s.2).2
    rw [ih, add_assoc]

/-- **The splittings of the coordinates of the words are associative**: splitting `(U ++ V) ++ W` twice from the
left and `U ++ (V ++ W)` twice from the right give the same three coordinates. -/
theorem bigAppend_assoc (X : Λ → Type) : ∀ (U V W : List Λ) (h : (U ++ V) ++ W = U ++ (V ++ W))
    (s : bigWord X ((U ++ V) ++ W)),
    ((bigAppend X U (V ++ W) (cast (congrArg (bigWord X) h) s)).1,
        bigAppend X V W (bigAppend X U (V ++ W) (cast (congrArg (bigWord X) h) s)).2) =
      ((bigAppend X U V (bigAppend X (U ++ V) W s).1).1, (bigAppend X U V (bigAppend X (U ++ V) W s).1).2,
        (bigAppend X (U ++ V) W s).2)
  | [], _, _, _, _ => rfl
  | B :: U, V, W, h, s => by
    have ih := bigAppend_assoc X U V W (List.append_assoc U V W) s.2
    have hc : cast (congrArg (bigWord X) h) s = (s.1, cast (congrArg (bigWord X) (List.append_assoc U V W)) s.2) :=
      cast_pair_snd (A := X B) (congrArg (bigWord X) (List.append_assoc U V W)) _ s
    have e1 := congrArg Prod.fst ih
    have e2 := congrArg Prod.snd ih
    rw [hc]
    exact Prod.ext (Prod.ext rfl e1) e2

/-- **The splitting with the empty word on the left** is the identification of the coordinates. -/
theorem bigAppend_unitL (X : Λ → Type) (I U : List Λ) (h : I ++ U = U) (s : bigWord X (I ++ U)) :
    (bigAppend X I U s).2 = cast (congrArg (bigWord X) h) s := by
  cases I with
  | nil => rfl
  | cons B I =>
    exfalso
    have hl := congrArg List.length h
    simp only [List.cons_append, List.length_cons, List.length_append] at hl
    omega

/-- **The splitting with the empty word on the right** is the identification of the coordinates. -/
theorem bigAppend_unitR (X : Λ → Type) : ∀ (U I : List Λ) (h : U ++ I = U) (s : bigWord X (U ++ I)),
    (bigAppend X U I s).1 = cast (congrArg (bigWord X) h) s
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | B :: U, [], h, s => by
    have e := bigAppend_unitR X U [] (List.append_nil U) s.2
    have hc := cast_pair_snd (A := X B) (congrArg (bigWord X) (List.append_nil U)) (congrArg (bigWord X) h) s
    exact (show (bigAppend X (B :: U) [] s).1 = (s.1, cast (congrArg (bigWord X) (List.append_nil U)) s.2) from
      Prod.ext rfl e).trans hc.symm
  | _ :: U, _ :: _, h, _ => by
    exfalso
    have hl := congrArg List.length h
    simp only [List.cons_append, List.length_cons, List.length_append] at hl
    omega

/-- **Signed coordinates of `KB` read through the generation isometries** (the proof of Lemma 15.72, *the calculus
of the lifts*): the coordinates of a word are the products of the coordinates of the ranges of its letters, and the
reading of a map is `V_{W'}^* ω(E_{W'} f E_W^*) V_W`. -/
def GenIsometries.transferCoords (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) : CutSignedCoords KB where
  S W := bigWord (G.SB ω) W
  par W := G.bigPar ω W
  split W W' := bigAppend (G.SB ω) W W'
  par_split W W' s := G.bigPar_append ω W W' s
  split_assoc := bigAppend_assoc (G.SB ω)
  split_unitL := bigAppend_unitL (G.SB ω)
  split_unitR := bigAppend_unitR (G.SB ω)
  ω W W' := G.omB ω W W'
  faithful f hf h0 := G.omB_faithful ω f hf h0
  even f hf := G.omB_even ω f hf
  comp f g hf hg := G.omB_comp ω f g hf hg
  id W := G.omB_id ω W
  adj f hf := G.omB_adj ω f hf
  prod f g hf hg := G.omB_prod ω f g hf hg
  cross W W' := G.omB_cross ω W W'
  cutTrace_ne := by rw [G.cutTrace]; exact trace_ecut_ne_zero he
  trace f hf := G.omB_trace ω he Q f hf

/-! ### Coherence of the splittings -/

/-- **The splittings of the coordinates are associative** on a word of three equal letters. -/
theorem GenIsometries.transferCoords_split_assoc (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) (B : Λ)
    (s : (G.transferCoords ω he Q).S (([B] ++ [B]) ++ [B])) :
    (((G.transferCoords ω he Q).split [B] ([B] ++ [B]) s).1,
        (G.transferCoords ω he Q).split [B] [B] ((G.transferCoords ω he Q).split [B] ([B] ++ [B]) s).2) =
      (((G.transferCoords ω he Q).split [B] [B] ((G.transferCoords ω he Q).split ([B] ++ [B]) [B] s).1).1,
        (((G.transferCoords ω he Q).split [B] [B] ((G.transferCoords ω he Q).split ([B] ++ [B]) [B] s).1).2,
          ((G.transferCoords ω he Q).split ([B] ++ [B]) [B] s).2)) := rfl

/-- The splitting with the empty word on the left. -/
theorem GenIsometries.transferCoords_split_nil_left (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) (W : List Λ)
    (s : (G.transferCoords ω he Q).S ([] ++ W)) : ((G.transferCoords ω he Q).split [] W s).2 = s := rfl

/-- The splitting with the empty word on the right of a letter. -/
theorem GenIsometries.transferCoords_split_nil_right (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) (B : Λ)
    (s : (G.transferCoords ω he Q).S ([B] ++ [])) : ((G.transferCoords ω he Q).split [B] [] s).1 = s := rfl

/-- The coordinates of the empty word are a point. -/
theorem GenIsometries.transferCoords_S_nil (he : Cc.D.e ≠ 0) (Q : WordClosures K hK) :
    (G.transferCoords ω he Q).S [] = Unit := rfl

end Gen

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
