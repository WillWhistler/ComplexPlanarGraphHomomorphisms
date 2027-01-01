module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsE
public import SymPlGH.Evaluation.Ordinary.Record.FibreMatrix

/-!
# A block that is a state beside the strand passes the operators on the strand

Lemma 17.9 (the block is the state of its lines beside the strand),
Section 17.

The word `ls ++ [x]` splits, through the associators and the left unitor, into the word `ls` beside the word `[x]`
(`splitH`). On the fibre the split carries an operator at the last position to the operator beside the identity of
`ls` (`splitH_shape`). So a map from `[x]` to `ls ++ [x]` whose split is a state of `ls` beside the identity of `[x]`
commutes with every operator on the last letter (`block_shape_of_split`): on the fibre it is the state joined to the
vector, and nothing else.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- **The split of the word `ls ++ [x]`** into the word `ls` beside the word `[x]`. -/
def splitH (x : Fin n) : ∀ ls : List (Fin n), F.homSpan (ofList σ (ls ++ [x])) (.tensor (ofList σ ls) (ofList σ [x]))
  | [] => unitLInv (ofList σ [x])
  | l :: ls => ⟨(assocInv (.letter (σ l)) (ofList σ ls) (ofList σ [x])).1 *
      ((1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH x ls).1),
      F.comp_mem (F.tensor_mem (F.one_mem _) (splitH x ls).2) (assocInv _ _ _).2⟩

/-- The split of a word is unitary. -/
theorem splitH_unitary (x : Fin n) :
    ∀ ls : List (Fin n), (splitH (F := F) σ x ls).1ᴴ * (splitH (F := F) σ x ls).1 = 1 ∧
      (splitH (F := F) σ x ls).1 * (splitH (F := F) σ x ls).1ᴴ = 1
  | [] => by
    rw [splitH]
    simp only [unitLInv, conjTranspose_conjTranspose]
    exact ⟨(RegularFermionFibre.ofEquiv_unitary _).2, (RegularFermionFibre.ofEquiv_unitary _).1⟩
  | l :: ls => by
    obtain ⟨h1, h2⟩ := splitH_unitary x ls
    have hA := RegularFermionFibre.ofEquiv_unitary
      (Equiv.prodAssoc (Index F.dim (.letter (σ l))) (Index F.dim (ofList σ ls)) (Index F.dim (ofList σ [x])))
    have hk1 : ((1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH (F := F) σ x ls).1)ᴴ *
        ((1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH (F := F) σ x ls).1) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, h1,
        one_kronecker_one]
    have hk2 : ((1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH (F := F) σ x ls).1) *
        ((1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH (F := F) σ x ls).1)ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, h2,
        one_kronecker_one]
    rw [splitH]
    simp only [assocInv, conjTranspose_mul, conjTranspose_conjTranspose]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((ofEquiv _)), hA.2, Matrix.one_mul, hk1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _), hk2, Matrix.one_mul, hA.1]

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- A map beside the identity of a word on its right. -/
abbrev kronOneH {X X' : Word L} (f : F.homSpan X X') (Y : Word L) : F.homSpan (.tensor X Y) (.tensor X' Y) :=
  ⟨f.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem f.2 (F.one_mem Y)⟩

/-- **An operator on the right factor of a tensor word**, beside the identity of the left factor, joined by `J`. -/
def rightOp {X Y : Word L} (M : ∀ a b : Lab, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (a c : Lab) :
    Matrix (R.Idx (.tensor X Y) a c) (R.Idx (.tensor X Y) a c) ℂ :=
  Pp.fibre.J X Y a c * relKron Pp.fibre (fun a b => (1 : Matrix (Pp.fibre.Idx X a b) (Pp.fibre.Idx X a b) ℂ)) M a c *
    (Pp.fibre.J X Y a c)ᴴ

/-- A right operator applied to a relative tensor. -/
theorem rightOp_mulVec {X Y : Word L} (M : ∀ a b : Lab, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (a c b : Lab)
    (t : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    R.rightOp Pp (X := X) M a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b t y) =
      R.J X Y a c *ᵥ relTensorVec b t (M b c *ᵥ y) := by
  unfold rightOp
  erw [J_conj_mulVec, relKron_mulVec_relTensorVec, one_mulVec]

include Pp in
/-- A vector of a tensor word is a combination of joined pure tensors. -/
theorem joined_decomp {X Y : Word L} {a c : Lab} (y : R.Idx (.tensor X Y) a c → ℂ) :
    y = ∑ k : (Σ b : Lab, R.Idx X a b × R.Idx Y b c), ((R.J X Y a c)ᴴ *ᵥ y) k •
      (R.J X Y a c *ᵥ relTensorVec k.1 (Pi.single k.2.1 1) (Pi.single k.2.2 1)) := by
  have h1 : y = R.J X Y a c *ᵥ ((R.J X Y a c)ᴴ *ᵥ y) := by
    rw [mulVec_mulVec, (R.j_unitary X Y a c).2, one_mulVec]
  have h2 : (R.J X Y a c)ᴴ *ᵥ y = ∑ k, ((R.J X Y a c)ᴴ *ᵥ y) k • Pi.single k (1 : ℂ) := by
    funext p
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1, h2]
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨b, i, j⟩ := k
  rw [mulVec_smul]
  congr 2
  exact (relTensorVec_single Pp.fibre b i j).symm

/-- **The inverse associator carries the operator on the right of the right factor to the operator on the
right.** -/
theorem assocInv_rightOp {X W Y : Word L} (M : ∀ a b : Lab, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (a c b : Lab)
    (t : R.Idx X a b → ℂ) (y : R.Idx (.tensor W Y) b c → ℂ) :
    R.map (assocInv X W Y) a c *ᵥ (R.J X (.tensor W Y) a c *ᵥ
        relTensorVec b t (R.rightOp Pp (X := W) M b c *ᵥ y)) =
      R.rightOp Pp (X := .tensor X W) M a c *ᵥ (R.map (assocInv X W Y) a c *ᵥ (R.J X (.tensor W Y) a c *ᵥ
        relTensorVec b t y)) := by
  rw [R.joined_decomp Pp y]
  simp only [mulVec_sum, mulVec_smul, RegularFermionFibre.relTensorVec_sum_right,
    RegularFermionFibre.relTensorVec_smul_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [R.rightOp_mulVec Pp M, R.assocInv_mulVec, R.assocInv_mulVec, R.rightOp_mulVec Pp M]

/-- The shape of the inverse left unitor. -/
theorem unitLInv_shape (x : Fin n)
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (a c : Lab) :
    R.map (unitLInv (ofList σ [x])) a c * shapeAt Pp.fibre σ H [x] 0 a c =
      R.rightOp Pp (X := .empty) (shapeAt Pp.fibre σ H [x] 0) a c * R.map (unitLInv (ofList σ [x])) a c := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.unitLInv_mulVec, R.unitLInv_mulVec, R.rightOp_mulVec Pp]

/-- **The split carries the operator at the last position to the operator beside the identity.** -/
theorem splitH_shape (x : Fin n)
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (ls : List (Fin n)) (a c : Lab),
      R.map (splitH σ x ls) a c * shapeAt Pp.fibre σ H (ls ++ [x]) ls.length a c =
        R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) a c * R.map (splitH σ x ls) a c
  | [], a, c => by
    rw [splitH]
    exact R.unitLInv_shape σ Pp x H a c
  | l :: ls, a, c => by
    refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b t w => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hJ : ∀ w' : R.Idx (ofList σ (ls ++ [x])) b c → ℂ,
        R.map ⟨(1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH σ x ls).1,
          F.tensor_mem (F.one_mem _) (splitH σ x ls).2⟩ a c *ᵥ
            (R.J (.letter (σ l)) (ofList σ (ls ++ [x])) a c *ᵥ relTensorVec b t w') =
          R.J (.letter (σ l)) (.tensor (ofList σ ls) (ofList σ [x])) a c *ᵥ
            relTensorVec b t (R.map (splitH σ x ls) b c *ᵥ w') := fun w' => by
      have hn := R.j_natural ⟨1, F.one_mem (.letter (σ l))⟩ (splitH σ x ls) a c b t w'
      rw [R.map_one, one_mulVec] at hn
      exact hn
    have hSv : ∀ w' : R.Idx (ofList σ (ls ++ [x])) b c → ℂ,
        R.map (splitH σ x (l :: ls)) a c *ᵥ (R.J (.letter (σ l)) (ofList σ (ls ++ [x])) a c *ᵥ relTensorVec b t w') =
          R.map (assocInv (.letter (σ l)) (ofList σ ls) (ofList σ [x])) a c *ᵥ
            (R.J (.letter (σ l)) (.tensor (ofList σ ls) (ofList σ [x])) a c *ᵥ
              relTensorVec b t (R.map (splitH σ x ls) b c *ᵥ w')) := fun w' => by
      rw [splitH]
      erw [R.map_comp (⟨(1 : Mat F.dim (.letter (σ l)) (.letter (σ l))) ⊗ₖ (splitH σ x ls).1,
          F.tensor_mem (F.one_mem (.letter (σ l))) (splitH σ x ls).2⟩ : F.homSpan
            (.tensor (.letter (σ l)) (ofList σ (ls ++ [x])))
            (.tensor (.letter (σ l)) (.tensor (ofList σ ls) (ofList σ [x]))))
        (assocInv (.letter (σ l)) (ofList σ ls) (ofList σ [x])) a c]
      rw [← mulVec_mulVec, hJ w']
    have ih := splitH_shape x H ls b c
    have hsh : shapeAt Pp.fibre σ H ((l :: ls) ++ [x]) (l :: ls).length a c *ᵥ
        (R.J (.letter (σ l)) (ofList σ (ls ++ [x])) a c *ᵥ relTensorVec b t w) =
        R.J (.letter (σ l)) (ofList σ (ls ++ [x])) a c *ᵥ relTensorVec b t
          (shapeAt Pp.fibre σ H (ls ++ [x]) ls.length b c *ᵥ w) :=
      RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H l (ls ++ [x]) ls.length a c b t w
    erw [hsh, hSv, hSv]
    rw [show R.map (splitH σ x ls) b c *ᵥ (shapeAt Pp.fibre σ H (ls ++ [x]) ls.length b c *ᵥ w) =
      R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) b c *ᵥ (R.map (splitH σ x ls) b c *ᵥ w) by
        rw [mulVec_mulVec, ih, ← mulVec_mulVec]]
    exact R.assocInv_rightOp Pp _ a c b t _

/-- An operator on the right factor commutes with a map of the left factor beside the identity. -/
theorem rightOp_kron {X X' Y : Word L} (f : F.homSpan X X') (M : ∀ a b : Lab, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ)
    (a c : Lab) :
    R.rightOp Pp (X := X') M a c * R.map (kronOneH f Y) a c =
      R.map (kronOneH f Y) a c * R.rightOp Pp (X := X) M a c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b t y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hn : ∀ y' : R.Idx Y b c → ℂ, R.map (kronOneH f Y) a c *ᵥ
      (R.J X Y a c *ᵥ relTensorVec b t y') = R.J X' Y a c *ᵥ relTensorVec b (R.map f a b *ᵥ t) y' := fun y' => by
    have h := R.j_natural f ⟨1, F.one_mem Y⟩ a c b t y'
    rw [R.map_one, one_mulVec] at h
    exact h
  erw [hn, R.rightOp_mulVec Pp, R.rightOp_mulVec Pp, hn]

/-- **A map from `[x]` whose split is a state beside the identity commutes with the operators on the last letter.** -/
theorem block_shape_of_split (x : Fin n) (ls : List (Fin n)) (B : F.homSpan (ofList σ [x]) (ofList σ (ls ++ [x])))
    (β : F.homSpan .empty (ofList σ ls)) (c₀ : ℂ)
    (hB : (splitH σ x ls).1 * B.1 = c₀ • ((kronOneH β (ofList σ [x])).1 * (unitLInv (ofList σ [x])).1))
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (a c : Lab) :
    shapeAt Pp.fibre σ H (ls ++ [x]) ls.length a c * R.map B a c = R.map B a c * shapeAt Pp.fibre σ H [x] 0 a c := by
  have hu := TypedRecord.map_unitary Pp.fibre (splitH σ x ls) (splitH_unitary σ x ls).1 (splitH_unitary σ x ls).2 a c
  have hu1 : (R.map (splitH σ x ls) a c)ᴴ * R.map (splitH σ x ls) a c = 1 := hu.1
  have hu2 : R.map (splitH σ x ls) a c * (R.map (splitH σ x ls) a c)ᴴ = 1 := hu.2
  have hSB : R.map (splitH σ x ls) a c * R.map B a c =
      c₀ • (R.map (kronOneH β (ofList σ [x])) a c * R.map (unitLInv (ofList σ [x])) a c) := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_smul]
    exact congrArg (fun g => R.map g a c) (Subtype.ext hB)
  have hBe : R.map B a c = (R.map (splitH σ x ls) a c)ᴴ * (R.map (splitH σ x ls) a c * R.map B a c) := by
    rw [← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have h0 := R.splitH_shape σ Pp x H [] a c
  have hsh := R.splitH_shape σ Pp x H ls a c
  have hk := R.rightOp_kron Pp β (shapeAt Pp.fibre σ H [x] 0) a c
  set S := R.map (splitH σ x ls) a c with hS
  set K := R.map (kronOneH β (ofList σ [x])) a c
  set U := R.map (unitLInv (ofList σ [x])) a c
  set Sh := shapeAt Pp.fibre σ H (ls ++ [x]) ls.length a c
  set Sx := shapeAt Pp.fibre σ H [x] 0 a c
  have hU : U * Sx = R.rightOp Pp (X := .empty) (shapeAt Pp.fibre σ H [x] 0) a c * U := h0
  have hSh : Sh = Sᴴ * (R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) a c * S) := by
    rw [← hsh, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  rw [hBe, hSB, hSh]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc Sᴴ * (R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) a c * S) * (Sᴴ * (K * U))
      = Sᴴ * (R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) a c * ((S * Sᴴ) * (K * U))) := by
        simp only [Matrix.mul_assoc]
    _ = Sᴴ * ((R.rightOp Pp (X := ofList σ ls) (shapeAt Pp.fibre σ H [x] 0) a c * K) * U) := by
        rw [hu2, Matrix.one_mul, Matrix.mul_assoc]
    _ = Sᴴ * (K * (R.rightOp Pp (X := .empty) (shapeAt Pp.fibre σ H [x] 0) a c * U)) := by
        rw [hk, Matrix.mul_assoc]
    _ = Sᴴ * (K * U) * Sx := by
        rw [← hU]
        simp only [Matrix.mul_assoc]

end RegularFibre

end SymPlGH.Evaluation.Ordinary
