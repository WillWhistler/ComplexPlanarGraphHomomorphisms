module

public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Evaluation.Odd.Detectors.DensityReaders
public import SymPlGH.Problem.NativeFine.NativeFineMonodromyChannel
public import SymPlGH.Problem.SupportedUnitaryHostExpectation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The initial reader at the fine data (Lemma 15.16, Steps 1–2)

The proof of Lemma 15.16 for (o) (the same argument for `P⁺` gives `P⁺ = ∑_g W_g ⊗ P_g` over the atoms `P_g` of
`K_D`: the Kraus operators of an actual vacuum channel lie in
the maximal code; evaluating `P⁺` at the host unit gives the initial reader
`R(d ⊗ p_t) = ∑_g z_g ⊗ P_g d`, with `z_0 = p_t`).

At a `FineCodeData` and a fine strand `i`, for a word `Y` on `υ` with `C = End(Y)` and the cable
`R : D ⊗ C → C ⊗ D`:

* `densityKraus P`: the `D`-blocks of a matrix on `C ⊗ D`, as a Kraus factor (`adjacentKraus` of it at
  `(c, c')` is the block `P_(c, c')`);
* `FineCodeData.eq_sum_atoms`: a matrix fixed by the projection onto the maximal code is a combination
  of the atoms;
* `FineCodeData.atoms_of_kraus`: if every `D`-block lies in the code, `P = ∑_a W_a ⊗ P_a`;
* `FineCodeData.densityPlus_atoms`: when the channel with the Kraus operators the `D`-blocks of `P⁺` is an
  actual anchored expectation of the strand (Step 1), `P⁺ = ∑_a W_a ⊗ P_a` over the atoms of the maximal
  code, since the common expectation absorbs it (`FineCodeData.common`);
* `FineCodeData.initialReader_fine`: the initial reader, with the vacuum reading `z_0 = p`.
* Step 1 for the density channel of a Hermitian idempotent matrix `P` on `C ⊗ D`: it is self-adjoint
  (`densityChannel_hermitian`), fixes the vacuum `ηη^*` when `P(z ⊗ η) = M z ⊗ η` for an orthogonal
  projection `M` of trace `k` (`densityChannel_uniform`), is unital and has the identity among its Kraus
  operators when `Tr_C P = k` (`densityChannel_identity`, `identity_mem_krausSpan`); with its membership in
  the bank of the palette it is an actual anchored expectation by the powers rule
  (`FineCodeData.densityChannel_placed`). `Tr_C P⁺ = k` is `a = I` for the cable read in the opposite
  order (`oppositeCable`, `tracePlus_eq`, by `aMinus_eq_one`).
* `FineCodeData.initialReader_of_bank`: the initial reader from the laws of the cable, the bank membership
  of the density channel and the finite rays of the powers of `a⁺`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

/-- The `D`-blocks of a matrix on `C ⊗ D` as a Kraus factor. -/
def densityKraus {υ δ : Type} (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) :
    Matrix (δ × δ) ((υ × υ) × (υ × υ)) ℂ :=
  Matrix.of fun xy cc => P (cc.1, xy.2) (cc.2, xy.1)

/-- The adjacent Kraus matrix of the density Kraus form of `P` has entry `P (c, y) (c', x)` at the
    pair `(c, c')` and indices `y, x`. -/
theorem adjacentKraus_densityKraus {υ δ : Type} (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ)
    (c c' : υ × υ) (x y : δ) : adjacentKraus (densityKraus P) (c, c') y x = P (c, y) (c', x) := rfl


/-! ### Step 1: the density channel is an anchored expectation -/

section Channel

variable {υ δ : Type} [Fintype υ] [DecidableEq υ] [Fintype δ] [DecidableEq δ]

/-- The Kraus operators of the density channel are the `D`-blocks. -/
theorem kraus_densityKraus (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) (c c' : υ × υ) :
    adjacentKraus (densityKraus P) (c, c') = Matrix.of fun y x => P (c, y) (c', x) := rfl

/-- **The density channel of a Hermitian matrix is self-adjoint.** -/
theorem densityChannel_hermitian (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) (herm : Pᴴ = P) (m : ℕ) :
    (normalizedGramChannel (densityKraus P) m)ᴴ = normalizedGramChannel (densityKraus P) m := by
  have hP : ∀ a b, star (P a b) = P b a := fun a b => by
    rw [← Matrix.conjTranspose_apply, herm]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [normalizedGramChannel, adjacentChoiOperator, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, densityKraus, smul_eq_mul, star_mul', star_sum, star_star,
    star_inv₀, Complex.star_def, Complex.conj_natCast]
  congr 1
  simp only [← Complex.star_def, hP]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]


/-- The row sums of a `D`-block, when the matrix sends `z ⊗ 1` to `M z ⊗ 1`. -/
theorem block_rowSum (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) (M : Matrix (υ × υ) (υ × υ) ℂ)
    (flip : ∀ z, P *ᵥ tens' z (fun _ => 1) = tens' (M *ᵥ z) (fun _ => 1)) (c c' : υ × υ) (y : δ) :
    ∑ x, P (c, y) (c', x) = M c c' := by
  have h := congrFun (flip (Pi.single c' 1)) (c, y)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c'] at h
  · simpa [tens', Matrix.mulVec, dotProduct, Pi.single_apply] using h
  · intro b _ hb
    simp [tens', Pi.single_apply, hb]
  · simp

/-- **The density channel fixes the vacuum `ηη^*`**: `Φ(J) = J` for the all-ones `J`, when the matrix
sends `z ⊗ η` to `M z ⊗ η` for an orthogonal projection `M` of trace `m`. -/
theorem densityChannel_uniform (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) (M : Matrix (υ × υ) (υ × υ) ℂ)
    (flip : ∀ z, P *ᵥ tens' z (fun _ => 1) = tens' (M *ᵥ z) (fun _ => 1))
    (hM : IsOrthProjection M) {m : ℕ} (tr : trace M = m) (hm : (m : ℂ) ≠ 0) :
    normalizedGramChannel (densityKraus P) m *ᵥ (fun _ => 1) = fun _ => 1 := by
  have e1 : (fun _ => (1 : ℂ) : δ × δ → ℂ) = entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix δ δ ℂ) := rfl
  rw [e1, normalizedGramChannel_kraus]
  congr 1
  ext y y'
  have hsum : ∑ z : (υ × υ) × (υ × υ), M z.1 z.2 * star (M z.1 z.2) = m := by
    have e : M * Mᴴ = M := by rw [hM.hermitian, hM.idempotent]
    have t := congrArg Matrix.trace e
    rw [tr] at t
    rw [← t, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, one_mul, kraus_densityKraus]
  have row' : ∀ z : (υ × υ) × (υ × υ), (∑ x, P (z.1, y) (z.2, x)) * ∑ x, star (P (z.1, y') (z.2, x)) =
      M z.1 z.2 * star (M z.1 z.2) := fun z => by
    rw [← star_sum, block_rowSum P M flip, block_rowSum P M flip]
  simp only [← Finset.mul_sum, Finset.sum_mul] at row' ⊢
  have h2 : (∑ c : (υ × υ) × (υ × υ), ∑ x, adjacentKraus (densityKraus P) c y x *
      ∑ j, star (adjacentKraus (densityKraus P) c y' j)) = (m : ℂ) := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun c _ => row' c
  rw [h2, inv_mul_cancel₀ hm]


/-- **The density channel is unital** when the partial trace over `C` of the Hermitian idempotent matrix
is `m` times the identity (`a = I`). -/
theorem densityChannel_identity (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) (herm : Pᴴ = P) (idem : P * P = P)
    {m : ℕ} (hm : (m : ℂ) ≠ 0)
    (trC : ∀ y y', ∑ c, P (c, y) (c, y') = if y = y' then (m : ℂ) else 0) :
    normalizedGramChannel (densityKraus P) m *ᵥ entries (1 : Matrix δ δ ℂ) = entries 1 := by
  rw [normalizedGramChannel_kraus]
  congr 1
  ext y y'
  have hP : ∀ a b, star (P a b) = P b a := fun a b => by
    rw [← Matrix.conjTranspose_apply, herm]
  have sq : ∀ c c'' : υ × υ, ∑ q : (υ × υ) × δ, P (c, y) q * P q (c'', y') = P (c, y) (c'', y') := by
    intro c c''
    rw [← Matrix.mul_apply, idem]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul]
  have h2 : (∑ z : (υ × υ) × (υ × υ), ∑ x, P (z.1, y) (z.2, x) * P (z.2, x) (z.1, y')) =
      ∑ c, P (c, y) (c, y') := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sq c c]
    exact (Fintype.sum_prod_type (fun q : (υ × υ) × δ => P (c, y) q * P q (c, y'))).symm
  have h3 : ∀ z : (υ × υ) × (υ × υ), (∑ j, adjacentKraus (densityKraus P) z y j *
      ∑ j₁, (1 : Matrix δ δ ℂ) j j₁ * star (adjacentKraus (densityKraus P) z y' j₁)) =
      ∑ x, P (z.1, y) (z.2, x) * P (z.2, x) (z.1, y') := by
    intro z
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show adjacentKraus (densityKraus P) z y' j = P (z.1, y') (z.2, j) from rfl, hP]
    rfl
  rw [Finset.sum_congr rfl fun z _ => h3 z, h2, trC, Matrix.one_apply]
  split_ifs <;> simp [hm]

/-- **The identity is in the span of the Kraus operators** of the density channel when `a = I`. -/
theorem identity_mem_krausSpan (P : Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ) {m : ℕ} (hm : (m : ℂ) ≠ 0)
    (trC : ∀ y y', ∑ c, P (c, y) (c, y') = if y = y' then (m : ℂ) else 0) :
    (1 : Matrix δ δ ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (densityKraus P))) := by
  have e : (1 : Matrix δ δ ℂ) = ∑ c : υ × υ, ((m : ℂ)⁻¹) • adjacentKraus (densityKraus P) (c, c) := by
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kraus_densityKraus, Matrix.of_apply,
      ← Finset.mul_sum, trC, Matrix.one_apply]
    split_ifs <;> simp [hm]
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, c), rfl⟩)

end Channel


section Plus

variable {υ δ : Type} [Fintype υ] [DecidableEq υ] [Fintype δ] [DecidableEq δ]

/-- For an orthogonal projection `p`, the matrix `densityPlus R p` is self-adjoint. -/
theorem densityPlus_conjTranspose (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) {p : Matrix υ υ ℂ}
    (hp : IsOrthProjection p) : (densityPlus R p)ᴴ = densityPlus R p := by
  have hX : ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p)ᴴ = (1 : Matrix δ δ ℂ) ⊗ₖ rightMul p := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (rightMul_projection hp).hermitian]
  simp only [densityPlus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_assoc]

/-- For a unitary `R` and an orthogonal projection `p`, the matrix `densityPlus R p` is idempotent. -/
theorem densityPlus_idem (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (unitary : Rᴴ * R = 1) {p : Matrix υ υ ℂ}
    (hp : IsOrthProjection p) : densityPlus R p * densityPlus R p = densityPlus R p := by
  have hX : ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p) * ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p) =
      (1 : Matrix δ δ ℂ) ⊗ₖ rightMul p := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (rightMul_projection hp).idempotent]
  simp only [densityPlus, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Rᴴ R, unitary, Matrix.one_mul, ← Matrix.mul_assoc ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p)
    ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p), hX]

/-- When `R` is unitary and has the unit flip property, `densityPlus R p` acts on a vector tensored
    with the all-ones vector as right multiplication by `p` on the first factor. -/
theorem densityPlus_flip (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (unitary : Rᴴ * R = 1)
    (flip : UnitFlip R (fun _ => 1)) (p : Matrix υ υ ℂ) (z : υ × υ → ℂ) :
    densityPlus R p *ᵥ tens' z (fun _ => 1) = tens' (rightMul p *ᵥ z) (fun _ => 1) := by
  have back : Rᴴ *ᵥ tens' z (fun _ => 1) = tens (fun _ => 1) z := by
    rw [← flip z, Matrix.mulVec_mulVec, unitary, Matrix.one_mulVec]
  rw [densityPlus, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back, one_kron_mulVec, flip]


/-- The cable read in the opposite order, whose first density projection is the second of `R`. -/
def oppositeCable (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ :=
  Rᴴ.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- The minus density of the opposite cable is the swapped plus density. -/
theorem densityMinus_oppositeCable (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (p : Matrix υ υ ℂ) :
    densityMinus (oppositeCable R) p =
      (densityPlus R p).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  have hk : (rightMul p ⊗ₖ (1 : Matrix δ δ ℂ)) =
      ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [mul_comm]
  rw [densityMinus, densityPlus, oppositeCable, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
    hk, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **`a⁺ = I`** (the proof of Lemma 15.16, the same argument for `P⁺`): the partial trace over `C` of `P⁺` is
`k` times the identity, from the powers rule for `a⁺` (finitely many rays of its powers). -/
theorem tracePlus_eq (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1)
    (flip : UnitFlip R (fun _ => 1)) [Nonempty δ] {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) (tp : trace p = 1)
    (finite : FinitePowerRays (aMinus (oppositeCable R) p)) (y y' : δ) :
    ∑ c, densityPlus R p (c, y) (c, y') = if y = y' then (Fintype.card υ : ℂ) else 0 := by
  have u1 : (oppositeCable R)ᴴ * oppositeCable R = 1 := by
    rw [oppositeCable, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      Matrix.submatrix_mul_equiv, unitary', Matrix.submatrix_one_equiv]
  have u2 : oppositeCable R * (oppositeCable R)ᴴ = 1 := by
    rw [oppositeCable, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      Matrix.submatrix_mul_equiv, unitary, Matrix.submatrix_one_equiv]
  have fl : UnitFlip (oppositeCable R) (fun _ => 1) := by
    intro z
    have back : Rᴴ *ᵥ tens' z (fun _ => 1) = tens (fun _ => 1) z := by
      rw [← flip z, Matrix.mulVec_mulVec, unitary, Matrix.one_mulVec]
    rw [oppositeCable, Matrix.submatrix_mulVec_equiv]
    have hv : tens (fun _ => (1 : ℂ)) z ∘ ⇑(Equiv.prodComm δ (υ × υ)).symm = tens' z (fun _ => 1) := by
      funext ⟨c, x⟩
      simp [tens, tens', mul_comm]
    rw [hv, back]
    funext ⟨c, x⟩
    simp [tens, tens', mul_comm]
  have ne : (fun _ => (1 : ℂ) : δ → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have h := congrFun (congrFun (aMinus_eq_one u1 u2 ne fl hp tp finite) y) y'
  have hk : (Fintype.card υ : ℂ) ≠ 0 := by
    intro h0
    have hυ : IsEmpty υ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at tp
    exact zero_ne_one tp
  simp only [aMinus, traceC, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, densityMinus_oppositeCable,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.one_apply] at h
  push_cast at h
  rw [inv_mul_eq_iff_eq_mul₀ hk] at h
  rw [h]
  split_ifs <;> simp

end Plus

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **A matrix of the maximal code is a combination of its atoms.** -/
theorem eq_sum_atoms (i : Bool) (A : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
    (h : (d.D i).commutantChannel *ᵥ entries A = entries A) :
    A = ∑ a, (((d.B i)ᴴ *ᵥ entries A) a * ((d.D i).atomColumnLength (d.root i))⁻¹) • (d.D i).codeAtom a := by
  have hL := (d.D i).atomColumnLength_ne_zero (d.root i)
  have key : entries A = d.B i *ᵥ ((d.B i)ᴴ *ᵥ entries A) := by
    rw [Matrix.mulVec_mulVec, d.B_projection i, h]
  ext x y
  have e := congrFun key (x, y)
  rw [Matrix.sum_apply]
  change entries A (x, y) = _
  rw [e]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have col := congrFun ((d.D i).uniformAtomChart_scaled (d.root i) a) (x, y)
  simp only [entries, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at col
  rw [col]
  field_simp


/-- **A matrix on `C ⊗ D` whose `D`-blocks lie in the code is a sum `∑_a W_a ⊗ P_a`.** -/
theorem atoms_of_kraus (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    (P : Matrix ((υ × υ) × FineProbeLabel S T i) ((υ × υ) × FineProbeLabel S T i) ℂ)
    (h : ∀ z, (d.D i).commutantChannel *ᵥ entries (adjacentKraus (densityKraus P) z) =
      entries (adjacentKraus (densityKraus P) z)) :
    ∃ W : Fin (d.s i) → Matrix (υ × υ) (υ × υ) ℂ, P = ∑ a, W a ⊗ₖ (d.D i).codeAtom a := by
  refine ⟨fun a => Matrix.of fun c c' =>
    ((d.B i)ᴴ *ᵥ entries (adjacentKraus (densityKraus P) (c, c'))) a *
      ((d.D i).atomColumnLength (d.root i))⁻¹, ?_⟩
  ext ⟨c, y⟩ ⟨c', x⟩
  have e := congrFun (congrFun (d.eq_sum_atoms i _ (h (c, c'))) y) x
  rw [adjacentKraus_densityKraus] at e
  rw [e, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.of_apply]

/-- **Step 1 for `P⁺` at the fine data**: when the channel whose Kraus operators are the `D`-blocks of
`P⁺` is an actual anchored expectation of the strand, `P⁺ = ∑_a W_a ⊗ P_a` over the atoms of the
maximal code. -/
theorem densityPlus_atoms (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ) (p : Matrix υ υ ℂ)
    {mass : ℕ} (positive : 0 < mass)
    (placed : SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
      (neutralChannelWord (d.F.shore i)) 0 (orderedProductChart (d.F.chart i) (d.F.chart i))
      (normalizedGramChannel (densityKraus (densityPlus R p)) mass)) :
    ∃ W : Fin (d.s i) → Matrix (υ × υ) (υ × υ) ℂ, densityPlus R p = ∑ a, W a ⊗ₖ (d.D i).codeAtom a :=
  d.atoms_of_kraus i _ fun z =>
    SupportedAnchoredExpectation.kraus_mem_commonCode (d.D i) (fun B hB => (d.common i B hB).2)
      _ positive placed z


/-- **Step 1 at the fine data: the density channel is an actual anchored expectation of the strand**,
given its membership in the bank of the palette: it is self-adjoint (the matrix is Hermitian), fixes the
vacuum `ηη^*` (the matrix sends `z ⊗ η` to `M z ⊗ η` for an orthogonal projection `M` of trace `k`), is
unital when `Tr_C P = k` (`a = I`), and is idempotent by the powers rule, its serial powers lying on
finitely many rays at the fixed boundary of the pair. -/
theorem densityChannel_placed (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ] [Nonempty υ]
    (P : Matrix ((υ × υ) × FineProbeLabel S T i) ((υ × υ) × FineProbeLabel S T i) ℂ) (herm : Pᴴ = P)
    (idem : P * P = P) (M : Matrix (υ × υ) (υ × υ) ℂ) (hM : IsOrthProjection M)
    (tr : trace M = Fintype.card υ)
    (flip : ∀ z, P *ᵥ tens' z (fun _ => 1) = tens' (M *ᵥ z) (fun _ => 1))
    (trC : ∀ y y', ∑ c, P (c, y) (c, y') = if y = y' then (Fintype.card υ : ℂ) else 0)
    (front : normalizedGramChannel (densityKraus P) (Fintype.card υ) ∈ X.palette.currentCodeMapBank
      (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
      (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i))) :
    SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette (neutralChannelWord (d.F.shore i)) 0
      (orderedProductChart (d.F.chart i) (d.F.chart i)) (normalizedGramChannel (densityKraus P) (Fintype.card υ)) := by
  have := d.nonempty i
  set A := normalizedGramChannel (densityKraus P) (Fintype.card υ) with hA
  have hm : (Fintype.card υ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAh : Aᴴ = A := densityChannel_hermitian P herm _
  have forward : A *ᵥ entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) = entries 1 :=
    densityChannel_identity P herm idem hm trC
  have backward : Aᴴ *ᵥ entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) = entries 1 := by
    rw [hAh]; exact forward
  have back := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep front
  have occupied := orderedProductChart_isometry (d.F.chart i) (d.F.chart i) (d.F.isometry i) (d.F.isometry i)
  have both := X.palette.currentCodeMapBank_series (B := orderedProductChart (d.F.chart i) (d.F.chart i))
    (by convert occupied) front back
  obtain ⟨G, s, sLive, read⟩ := both
  have powers := G.finite_serialPowerRays_of_supportedRead X.presentation.field.complexEmbedding
    (orderedProductChart (d.F.chart i) (d.F.chart i)) occupied (Aᴴ * A) _
    ((map_ne_zero _).mpr sLive) read (X.finite _)
  have nonzero : entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ≠ 0 := by
    intro h
    have := congrFun h (Classical.arbitrary _, Classical.arbitrary _)
    simp [entries] at this
  have idemA := (channel_returns_of_finite_fixed_powerRays A _ _ nonzero forward backward powers).1
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (densityKraus P) Fintype.card_pos forward
      backward idemA (identity_mem_krausSpan P hm trC)
  refine ⟨front, hAh, ?_, ⟨_, inferInstance, densityKraus P, Fintype.card υ, Fintype.card_pos, rfl⟩, forward,
    densityChannel_uniform P M flip hM tr hm⟩
  change A * A = A
  conv_rhs => rw [same]
  rw [hAh]

/-- **The initial reader at the fine data** (Lemma 15.16, Step 2): with the cup naturality of the cable,
`R(d ⊗ p) = ∑_a W_a(I_Y) ⊗ P_a d`, and the vacuum reading `W_0(I_Y) = p` when `R` flips the unit of the
strand. -/
theorem initialReader_fine (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (unitary : Rᴴ * R = 1) (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v) (p : Matrix υ υ ℂ)
    {mass : ℕ} (positive : 0 < mass)
    (placed : SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
      (neutralChannelWord (d.F.shore i)) 0 (orderedProductChart (d.F.chart i) (d.F.chart i))
      (normalizedGramChannel (densityKraus (densityPlus R p)) mass))
    (flip : UnitFlip R (fun _ => 1)) :
    ∃ W : Fin (d.s i) → Matrix (υ × υ) (υ × υ) ℂ,
      densityPlus R p = ∑ a, W a ⊗ₖ (d.D i).codeAtom a ∧
      (∀ v, R *ᵥ tens v (vecOf p) = ∑ a, tens' (W a *ᵥ idVec) ((d.D i).codeAtom a *ᵥ v)) ∧
      W (d.root i) *ᵥ idVec = vecOf p := by
  obtain ⟨W, hW⟩ := d.densityPlus_atoms i R p positive placed
  have reader := fun v => initial_reader unitary cup p W (fun a => (d.D i).codeAtom a) hW v
  refine ⟨W, hW, reader, ?_⟩
  have := d.nonempty i
  have ne : (fun _ => (1 : ℂ) : FineProbeLabel S T i → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary _))
  exact reader_vacuum ne flip p (fun a => W a *ᵥ idVec) (fun a => (d.D i).codeAtom a) (d.root i)
    (fun a => d.line i a) (reader _)


/-- **The initial reader at the fine data from the bank** (Lemma 15.16, Steps 1–2): for a unitary cable `R`
with the cup naturality and the unit flip, an actual state `p` (an orthogonal projection of trace one),
the density channel of `P⁺` in the bank of the palette and the powers of `a⁺` on finitely many rays,
`P⁺ = ∑_a W_a ⊗ P_a` over the atoms of the maximal code, the initial reader holds and `z_0 = p`. -/
theorem initialReader_of_bank (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ] [Nonempty υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1) (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v)
    (flip : UnitFlip R (fun _ => 1)) {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) (tp : trace p = 1)
    (rays : FinitePowerRays (aMinus (oppositeCable R) p))
    (front : normalizedGramChannel (densityKraus (densityPlus R p)) (Fintype.card υ) ∈
      X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i))) :
    ∃ W : Fin (d.s i) → Matrix (υ × υ) (υ × υ) ℂ,
      densityPlus R p = ∑ a, W a ⊗ₖ (d.D i).codeAtom a ∧
      (∀ v, R *ᵥ tens v (vecOf p) = ∑ a, tens' (W a *ᵥ idVec) ((d.D i).codeAtom a *ᵥ v)) ∧
      W (d.root i) *ᵥ idVec = vecOf p := by
  have := d.nonempty i
  have placed := d.densityChannel_placed i (densityPlus R p) (densityPlus_conjTranspose R hp)
    (densityPlus_idem R unitary hp) (rightMul p) (rightMul_projection hp) (trace_rightMul tp)
    (densityPlus_flip R unitary flip p) (tracePlus_eq R unitary unitary' flip hp tp rays) front
  exact d.initialReader_fine i R unitary cup p Fintype.card_pos placed flip

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
