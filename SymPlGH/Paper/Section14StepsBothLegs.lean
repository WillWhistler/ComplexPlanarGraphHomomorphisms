module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Both legs (Lemma 14.27)

The colour of a side, with colours `K`, passes a wire `X` by a passage `pass` (a matrix from `K ⊗ X`
to `X ⊗ K`) whose entries `L_{x'x} = passageBlock pass x' x` are orthogonal projections of `X` with
sum `1` in every row and column (`CheckerboardBlockProjections`, Lemma 13.4). The passage applied
to both legs of a matrix on the colours is
`T^X (e_x e_z^* ⊗ ξ) = ∑_{x', z'} L_{x'x} L_{z'z} ξ ⊗ e_{x'} e_{z'}^*`, the passage of the colour
through the two cables `K × K` (`bothLegs`, the library's `successiveCablePassage pass pass`); it sends
`Z ⊗ ξ` to `∑_{x', z'} T_Z(x', z') ξ ⊗ e_{x'} e_{z'}^*` with `T_Z(x', z') = ∑_{x, z} Z(x, z) L_{x'x} L_{z'z}`
(`carry`, `bothLegs_mulVec`).

* `carry_mul` (**Lemma 14.27(i)**, products): `T_{ZZ'}(x', z') = ∑_{x''} T_Z(x', x'') T_{Z'}(x'', z')`.
* `bothLegs_string` (**Lemma 14.27(ii)**, strings): for a string `X X'`, whose passage has the entries
  `∑_{x''} L_{x''x} ⊗ L'_{x'x''}` (`stringPass`), `T^{XX'} = (1 ⊗ T^{X'}) (T^X ⊗ 1)`.
* `bothLegs_map` (**Lemma 14.27(iii)**, maps): if `f : X → X'` commutes with the passages of the
  colour, then `T^{X'} (1 ⊗ f) = (f ⊗ 1) T^X`.
* `labelPassage_map` (**Lemma 14.27**, the consequence): the passage of the algebra of the side through
  a wire is the restriction of `T^X` to the algebra (an isometry `ι` of the label wire into the
  matrices); a map that commutes with the passages of the colour commutes with those of the algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBothLegs

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {K X X' G : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype G] [DecidableEq G]

/-- **The passage of the colour applied to both legs of a matrix**, `T^X`, from `Mat ⊗ X` to `X ⊗ Mat`. -/
def bothLegs (pass : Matrix (X × K) (K × X) ℂ) : Matrix (X × (K × K)) ((K × K) × X) ℂ :=
  successiveCablePassage pass pass

theorem bothLegs_block (pass : Matrix (X × K) (K × X) ℂ) (x' z' x z : K) :
    passageBlock (bothLegs pass) (x', z') (x, z) = passageBlock pass x' x * passageBlock pass z' z := rfl

theorem bothLegs_apply (pass : Matrix (X × K) (K × X) ℂ) (a b : X) (m m₀ : K × K) :
    bothLegs pass (a, m) (m₀, b) = (passageBlock pass m.1 m₀.1 * passageBlock pass m.2 m₀.2) a b := rfl

/-- **The operators `T_Z(x', z')`** on `X`: `∑_{x, z} Z(x, z) L_{x'x} L_{z'z}`. -/
def carry (pass : Matrix (X × K) (K × X) ℂ) (Z : Matrix K K ℂ) (x' z' : K) : Matrix X X ℂ :=
  ∑ x, ∑ z, Z x z • (passageBlock pass x' x * passageBlock pass z' z)

/-- `T^X (Z ⊗ ξ) = ∑_{x', z'} T_Z(x', z') ξ ⊗ e_{x'} e_{z'}^*`. -/
theorem bothLegs_mulVec (pass : Matrix (X × K) (K × X) ℂ) (Z : Matrix K K ℂ) (ξ : X → ℂ) (a : X)
    (x' z' : K) :
    Matrix.mulVec (bothLegs pass) (fun p : (K × K) × X => Z p.1.1 p.1.2 * ξ p.2) (a, (x', z')) =
      Matrix.mulVec (carry pass Z x' z') ξ a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, carry, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => ?_
  rw [bothLegs_apply]
  ring

/-- The products of an array of orthogonal projections, rows orthogonal and columns summing to one. -/
theorem carryOf_mul (L : K → K → Matrix X X ℂ)
    (row : ∀ i j j', L i j * L i j' = if j = j' then L i j else 0) (colSum : ∀ j, ∑ i, L i j = 1)
    (Z Z' : K → K → ℂ) (x' z' : K) :
    ∑ x, ∑ z₂, (∑ z, Z x z * Z' z z₂) • (L x' x * L z' z₂) =
      ∑ x'', (∑ x, ∑ z, Z x z • (L x' x * L x'' z)) * (∑ z₁, ∑ z₂, Z' z₁ z₂ • (L x'' z₁ * L z' z₂)) := by
  have hL : ∀ x'' z z₁ z₂, L x'' z * (L x'' z₁ * L z' z₂) = if z = z₁ then L x'' z * L z' z₂ else 0 :=
    fun x'' z z₁ z₂ => by
      rw [← Matrix.mul_assoc, row x'' z z₁]
      split_ifs <;> simp
  have absorb : ∀ x'' z, L x'' z * (∑ z₁, ∑ z₂, Z' z₁ z₂ • (L x'' z₁ * L z' z₂)) =
      ∑ z₂, Z' z z₂ • (L x'' z * L z' z₂) := fun x'' z => by
    simp only [Finset.mul_sum, Matrix.mul_smul, hL, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  calc ∑ x, ∑ z₂, (∑ z, Z x z * Z' z z₂) • (L x' x * L z' z₂)
      = ∑ x, ∑ z, ∑ z₂, (Z x z * Z' z z₂) • (L x' x * L z' z₂) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ x'', ∑ z₂, (Z x z * Z' z z₂) • (L x' x * (L x'' z * L z' z₂)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul, colSum z, Matrix.one_mul]
    _ = ∑ x, ∑ x'', ∑ z, ∑ z₂, (Z x z * Z' z z₂) • (L x' x * (L x'' z * L z' z₂)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x'', ∑ x, ∑ z, ∑ z₂, (Z x z * Z' z z₂) • (L x' x * (L x'' z * L z' z₂)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [smul_mul_assoc, Matrix.mul_assoc, absorb, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [Matrix.mul_smul, smul_smul]

/-- **Lemma 14.27(i) (products)**: `T_{ZZ'}(x', z') = ∑_{x''} T_Z(x', x'') T_{Z'}(x'', z')`; the matrix
`ZZ'` is carried through `X` by carrying `Z'` and then `Z` and multiplying the two matrices. -/
theorem carry_mul {pass : Matrix (X × K) (K × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    (Z Z' : Matrix K K ℂ) (x' z' : K) :
    carry pass (Z * Z') x' z' = ∑ x'', carry pass Z x' x'' * carry pass Z' x'' z' := by
  have h := carryOf_mul (passageBlock pass) blocks.rowProduct blocks.columnSum (fun a b => Z a b)
    (fun a b => Z' a b) x' z'
  simp only [carry]
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_apply]

omit [DecidableEq X] in
theorem mul_one_kron_apply {A' M B C : Type} [Fintype M] [DecidableEq M] [Fintype B]
    (T : Matrix A' (M × B) ℂ) (f : Matrix B C ℂ) (a : A') (m₀ : M) (c : C) :
    (T * ((1 : Matrix M M ℂ) ⊗ₖ f)) a (m₀, c) = ∑ b, T a (m₀, b) * f b c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single m₀ (fun m _ hm => Finset.sum_eq_zero fun b _ => by simp [Matrix.one_apply, hm]) (by simp)]
  simp [Matrix.one_apply]

theorem kron_one_mul_apply {A A' M C : Type} [Fintype M] [DecidableEq M] [Fintype A]
    (f : Matrix A' A ℂ) (T : Matrix (A × M) C ℂ) (a' : A') (m : M) (c : C) :
    ((f ⊗ₖ (1 : Matrix M M ℂ)) * T) (a', m) c = ∑ a, f a' a * T (a, m) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single m (fun m' _ hm => by simp [Matrix.one_apply, Ne.symm hm]) (by simp)]
  simp [Matrix.one_apply]

/-- **The passage of the colour through a string** `X X'`: the entries `∑_{x''} L_{x''x} ⊗ L'_{x'x''}`,
the colour passing `X` first and then `X'`. -/
def stringPass (pass : Matrix (X × K) (K × X) ℂ) (pass' : Matrix (X' × K) (K × X') ℂ) :
    Matrix ((X × X') × K) (K × (X × X')) ℂ :=
  fun p q => (∑ x'', passageBlock pass x'' q.1 ⊗ₖ passageBlock pass' p.2 x'') p.1 q.2

theorem passageBlock_stringPass (pass : Matrix (X × K) (K × X) ℂ) (pass' : Matrix (X' × K) (K × X') ℂ)
    (x' x : K) : passageBlock (stringPass pass pass') x' x =
      ∑ x'', passageBlock pass x'' x ⊗ₖ passageBlock pass' x' x'' := rfl

/-- **Lemma 14.27(ii) (strings)**: for a string `X X'`, `T^{XX'} = (1 ⊗ T^{X'}) (T^X ⊗ 1)`, the two sides
read on `(X ⊗ X') ⊗ Mat` and `Mat ⊗ (X ⊗ X')` by the associativity of the tensor product. -/
theorem bothLegs_string (pass : Matrix (X × K) (K × X) ℂ) (pass' : Matrix (X' × K) (K × X') ℂ) :
    bothLegs (stringPass pass pass') =
      (((1 : Matrix X X ℂ) ⊗ₖ bothLegs pass') *
          (bothLegs pass ⊗ₖ (1 : Matrix X' X' ℂ)).submatrix (Equiv.prodAssoc X (K × K) X').symm id).submatrix
        (Equiv.prodAssoc X X' (K × K)) (Equiv.prodAssoc (K × K) X X').symm := by
  ext ⟨⟨a, a'⟩, m⟩ ⟨m₀, b, b'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [kronecker_apply, Matrix.one_apply, Ne.symm hc])
      (by simp)]
  simp only [Fintype.sum_prod_type, Matrix.one_apply_eq, one_mul, submatrix_apply, Equiv.prodAssoc_symm_apply,
    id_eq, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, bothLegs_apply]
  change (passageBlock (stringPass pass pass') m.1 m₀.1 * passageBlock (stringPass pass pass') m.2 m₀.2)
    (a, a') (b, b') = _
  simp only [passageBlock_stringPass, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, Matrix.sum_apply,
    kronecker_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _

/-- **Lemma 14.27(iii) (maps)**: if `f : X → X'` commutes with the passages of the colour,
`L'_{x'x} f = f L_{x'x}`, then `T^{X'} (1 ⊗ f) = (f ⊗ 1) T^X`. -/
theorem bothLegs_map {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ}
    {f : Matrix X' X ℂ} (hf : ∀ x' x, passageBlock pass' x' x * f = f * passageBlock pass x' x) :
    bothLegs pass' * ((1 : Matrix (K × K) (K × K) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (K × K) (K × K) ℂ)) * bothLegs pass := by
  have key : ∀ x' z' x z, passageBlock pass' x' x * passageBlock pass' z' z * f =
      f * (passageBlock pass x' x * passageBlock pass z' z) := fun x' z' x z => by
    rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]
  ext ⟨a, m⟩ ⟨m₀, b⟩
  rw [mul_one_kron_apply, kron_one_mul_apply]
  simp only [bothLegs_apply]
  have h := congrFun (congrFun (key m.1 m.2 m₀.1 m₀.2) a) b
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  exact h

/-- **Lemma 14.27, the consequence**: let the algebra of the side be a label wire with basis indexed by
`G`, embedded isometrically in the matrices by `ι` (`ιᴴ ι = 1`), and let its passages through `X` and
`X'` be the restrictions of `T^X` and `T^{X'}`: `T^X (ι ⊗ 1) = (1 ⊗ ι) P`, `T^{X'} (ι ⊗ 1) = (1 ⊗ ι) P'`.
A map `f : X → X'` that commutes with the passages of the colour commutes with those of the algebra:
`P' (1 ⊗ f) = (f ⊗ 1) P`. -/
theorem labelPassage_map {pass : Matrix (X × K) (K × X) ℂ} {pass' : Matrix (X' × K) (K × X') ℂ}
    {f : Matrix X' X ℂ} (hf : ∀ x' x, passageBlock pass' x' x * f = f * passageBlock pass x' x)
    {ι : Matrix (K × K) G ℂ} (iso : ιᴴ * ι = 1) {P : Matrix (X × G) (G × X) ℂ} {P' : Matrix (X' × G) (G × X') ℂ}
    (hP : bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P)
    (hP' : bothLegs pass' * (ι ⊗ₖ (1 : Matrix X' X' ℂ)) = ((1 : Matrix X' X' ℂ) ⊗ₖ ι) * P') :
    P' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * P := by
  have left : ((1 : Matrix X' X' ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix X' X' ℂ) ⊗ₖ ι) = 1 := by
    rw [← mul_kronecker_mul, Matrix.mul_one, iso, one_kronecker_one]
  have chain : ((1 : Matrix X' X' ℂ) ⊗ₖ ι) * (P' * ((1 : Matrix G G ℂ) ⊗ₖ f)) =
      ((1 : Matrix X' X' ℂ) ⊗ₖ ι) * ((f ⊗ₖ (1 : Matrix G G ℂ)) * P) := by
    calc _ = (((1 : Matrix X' X' ℂ) ⊗ₖ ι) * P') * ((1 : Matrix G G ℂ) ⊗ₖ f) := by rw [Matrix.mul_assoc]
      _ = bothLegs pass' * ((ι ⊗ₖ (1 : Matrix X' X' ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ f)) := by
          rw [← hP', Matrix.mul_assoc]
      _ = bothLegs pass' * (((1 : Matrix (K × K) (K × K) ℂ) ⊗ₖ f) * (ι ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]
      _ = (f ⊗ₖ (1 : Matrix (K × K) (K × K) ℂ)) * (bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [← Matrix.mul_assoc, bothLegs_map hf, Matrix.mul_assoc]
      _ = ((f ⊗ₖ (1 : Matrix (K × K) (K × K) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ ι)) * P := by
          rw [hP, Matrix.mul_assoc]
      _ = (((1 : Matrix X' X' ℂ) ⊗ₖ ι) * (f ⊗ₖ (1 : Matrix G G ℂ))) * P := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]
      _ = _ := Matrix.mul_assoc _ _ _
  have := congrArg (fun M => ((1 : Matrix X' X' ℂ) ⊗ₖ ιᴴ) * M) chain
  simp only [← Matrix.mul_assoc, left, Matrix.one_mul] at this
  exact this

end SymPlGH.Paper.StepsBothLegs
