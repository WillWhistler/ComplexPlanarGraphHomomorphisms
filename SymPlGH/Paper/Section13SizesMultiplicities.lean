module

public import SymPlGH.Paper.Section13PrintedBLabels

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 13.4, the statement "Sizes and multiplicities" (before the proof of Theorem 13.6)

Let `V` be the colour wire of a side or, more generally, a label wire that is closed under conjugation, in its
given basis (the setting of Theorem 13.6), and let `W` have finitely many lines at the boundary of four legs of
`V`. Let `E_ℬ` be a realisable expectation, with the range `ℬ`, and write `ℬ` in a suitable orthonormal basis as the
matrices `⊕_j Y_j ⊗ 1` on `⊕_j ℂ^{s_j} ⊗ ℂ^{m_j}` (a split model of the expectation). Then the numbers `s_j / m_j`
of `ℬ` are equal, the Choi operator of `E_ℬ` is a multiple of the orthogonal projection onto the commutant `ℬ'`,
and the map `E_{ℬ'}` is realisable.

The Choi operator is that of Section 13.4, with the entries
`⟨e_{x'} ⊗ e_x, J_Φ (e_{z'} ⊗ e_z)⟩ = ⟨e_{x'} e_{z'}^*, Φ(e_x e_z^*)⟩`; in the coordinates of the library it is the
transpose of `adjacentChoiOperator` (`paperChoi`).

* `paperChoi`, `paperChoi_eq`: the Choi operator of Section 13.4.
* `commutantChannel_orthProjection_commutant`: `E_{ℬ'}` is the orthogonal projection onto
  the commutant of the range.
* `sizes_and_multiplicities`: the statement, for every realisable expectation and every split model of it.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

/-- **The Choi operator of Section 13.4**: `⟨e_{x'} ⊗ e_x, J_Φ (e_{z'} ⊗ e_z)⟩ = ⟨e_{x'} e_{z'}^*, Φ(e_x e_z^*)⟩`,
for a map `Φ` on the matrices given by its matrix on the entries. -/
def paperChoi (T : Matrix (I × I) (I × I) ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => T (p.1, q.1) (p.2, q.2)

omit [DecidableEq I] in
theorem paperChoi_eq (T : Matrix (I × I) (I × I) ℂ) : paperChoi T = (adjacentChoiOperator T)ᵀ := by
  ext p q
  rfl

omit [DecidableEq I] in
/-- For a Hermitian `T` with a Hermitian quarter turn, the Choi operator is the quarter turn of `Tᵀ`. -/
theorem paperChoi_eq_adjacentChoi_transpose {T : Matrix (I × I) (I × I) ℂ} (hT : T.IsHermitian)
    (hC : (adjacentChoiOperator T).IsHermitian) : paperChoi T = adjacentChoiOperator Tᵀ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have h1 := congrFun (congrFun hC.eq (p1, p2)) (q1, q2)
  have h2 := congrFun (congrFun hT.eq (q2, p2)) (q1, p1)
  simp only [conjTranspose_apply, adjacentChoiOperator, Matrix.of_apply] at h1 h2
  simp only [paperChoi, adjacentChoiOperator, Matrix.of_apply, Matrix.transpose_apply]
  rw [← h2, ← h1, star_star]

private theorem choiProjection_of_expectation [Nonempty I] (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (cup : cupI ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart pair)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {E : Matrix (I × I) (I × I) ℂ} (hE : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    ∃ t : ℝ, 0 < t ∧ ∃ Q : Matrix (I × I) (I × I) ℂ,
      Q.IsHermitian ∧ IsIdempotentElem Q ∧ Q ≠ 0 ∧ adjacentChoiOperator E = (t : ℂ) • Q ∧
        Q ∈ bank := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have positive : (adjacentChoiOperator E).PosSemidef := by
    obtain ⟨Z, _, V, m, _, read⟩ := hE.kraus
    rw [read]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef V m
  have nz : adjacentChoiOperator E ≠ 0 := by
    intro zero
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have fixed := hE.uniform
    have e0 : E = 0 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      have := congrFun (congrFun zero (b, d)) (a, c)
      simpa [adjacentChoiOperator] using this
    rw [e0, Matrix.zero_mulVec] at fixed
    exact one_ne_zero (congrFun fixed (i, i)).symm
  exact R.exists_supportedPsdProjection pair (by convert pairIso) _ positive nz
    (adjacentChoi_mem_bank_of_wireCup J iso wire cup cap hE.placed) finite

/-- **The map `E_{ℬ'}` is the orthogonal projection onto the commutant**: for every split model of an expectation
`T`, `D.commutantChannel` is a Hermitian idempotent, and it fixes a matrix exactly when the matrix commutes with every
matrix fixed by `T`. -/
theorem commutantChannel_orthProjection_commutant {T : Matrix (I × I) (I × I) ℂ}
    (D : SplitExpectationModel I T) :
    D.commutantChannel.IsHermitian ∧ IsIdempotentElem D.commutantChannel ∧
      ∀ X : Matrix I I ℂ, D.commutantChannel *ᵥ entries X = entries X ↔
        ∀ Y : Matrix I I ℂ, T *ᵥ entries Y = entries Y → Commute Y X := by
  refine ⟨D.commutantChannel_hermitian, D.commutantChannel_idempotent, fun X => ⟨fun fixed Y hY => ?_,
    D.commutantChannel_fixes_of_commutes X⟩⟩
  let W := D.unitary
  have act : applyNormalizedGramChannel (transportedKrausFactor W
      (splitBlockCommutantKrausFactor D.size D.multiplicity)) 1 X =
      W * splitBlockCommutantExpectation D.size D.multiplicity (Wᴴ * X * W) * Wᴴ := by
    rw [apply_transportedKrausFactor, apply_splitBlockCommutantKraus]
  have hX : W * splitBlockCommutantExpectation D.size D.multiplicity (Wᴴ * X * W) * Wᴴ = X := by
    rw [← act]
    ext i j
    exact congrFun fixed (i, j)
  have hX0 : splitBlockCommutantExpectation D.size D.multiplicity (Wᴴ * X * W) = Wᴴ * X * W := by
    have hf := congrArg (fun M : Matrix I I ℂ => Wᴴ * M * W) hX
    rwa [unitary_inner_cancel W D.isometry] at hf
  obtain ⟨B, hB⟩ := (splitBlockCommutantExpectation_fixed_iff D.size D.multiplicity D.size_pos _).mp hX0
  have hY' : T *ᵥ entries Y = entries Y := hY
  rw [D.read] at hY'
  obtain ⟨A, hA⟩ := (transportedSplitExpectation_fixed_iff D.size D.multiplicity D.multiplicity_pos W
    D.isometry D.coisometry Y).mp hY'
  have hXe : X = W * Matrix.blockDiagonal' (fun a =>
      (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a) * Wᴴ := by
    rw [← hB, unitary_outer_cancel W D.coisometry X]
  have blocks : Commute (Matrix.blockDiagonal' fun a =>
        A a ⊗ₖ (1 : Matrix (Fin (D.multiplicity a)) (Fin (D.multiplicity a)) ℂ))
      (Matrix.blockDiagonal' fun a => (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a) := by
    unfold Commute SemiconjBy
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext a
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [hA, hXe]
  unfold Commute SemiconjBy
  have e1 : W * (Matrix.blockDiagonal' fun a =>
        A a ⊗ₖ (1 : Matrix (Fin (D.multiplicity a)) (Fin (D.multiplicity a)) ℂ)) * Wᴴ *
      (W * Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a) * Wᴴ) =
      W * ((Matrix.blockDiagonal' fun a =>
        A a ⊗ₖ (1 : Matrix (Fin (D.multiplicity a)) (Fin (D.multiplicity a)) ℂ)) *
        Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a)) * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, D.isometry, Matrix.one_mul]
  have e2 : W * Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a) * Wᴴ *
      (W * (Matrix.blockDiagonal' fun a =>
        A a ⊗ₖ (1 : Matrix (Fin (D.multiplicity a)) (Fin (D.multiplicity a)) ℂ)) * Wᴴ) =
      W * (Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (D.size a)) (Fin (D.size a)) ℂ) ⊗ₖ B a) *
        (Matrix.blockDiagonal' fun a =>
        A a ⊗ₖ (1 : Matrix (Fin (D.multiplicity a)) (Fin (D.multiplicity a)) ℂ))) * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, D.isometry, Matrix.one_mul]
  rw [e1, e2, blocks.eq]

/-- **Sizes and multiplicities** (Section 13.4, the statement before the proof of Theorem 13.6). Let the label wire
`V` (the colour wire of a side, or a label wire closed under conjugation) be given with its equality structure, and
let `W` have finitely many lines at the boundary of four legs of `V`. Let `E_ℬ` be a realisable expectation, with
the range `ℬ`. Then `ℬ` has a split model, and for every split model the numbers `s_j / m_j` of `ℬ` are equal, the
Choi operator of `E_ℬ` is a positive multiple of the orthogonal projection onto the commutant `ℬ'`, and the map
`E_{ℬ'}` is realisable. -/
theorem sizes_and_multiplicities (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {E : Matrix (I × I) (I × I) ℂ} (hE : SupportedAnchoredExpectation (I := I) R word 0 pair E) :
    Nonempty (SplitExpectationModel I E) ∧
      ∀ D : SplitExpectationModel I E,
        (∀ a b, (D.size a : ℂ) / (D.multiplicity a : ℂ) = (D.size b : ℂ) / (D.multiplicity b : ℂ)) ∧
        (∃ c : ℝ, 0 < c ∧ paperChoi E = (c : ℂ) • D.commutantChannel) ∧
        (D.commutantChannel.IsHermitian ∧ IsIdempotentElem D.commutantChannel ∧
          ∀ X : Matrix I I ℂ, D.commutantChannel *ᵥ entries X = entries X ↔
            ∀ Y : Matrix I I ℂ, E *ᵥ entries Y = entries Y → Commute Y X) ∧
        D.commutantChannel ∈ bank := by
  have := inhabited
  have cup := wireCup_mem_bank_of_copy iso copy ones
  have cap := wireCap_mem_bank_of_copyAdj J iso copyAdj
  refine ⟨?_, fun D => ?_⟩
  · obtain ⟨Z, _, U, m, positive, read⟩ := hE.kraus
    have unit := hE.identity
    have adj := hE.hermitian
    have idem := hE.idempotent
    have trace : Eᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 :=
      (show Eᴴ = E from adj).symm ▸ unit
    rw [read] at unit adj idem trace ⊢
    exact exists_splitExpectationModel U positive unit trace adj idem
  obtain ⟨t, -, Q, -, qIdem, -, read, -⟩ := choiProjection_of_expectation J iso wire cup cap finite hE
  have mate := transposeExpectation_of_conjugate J conjugate hE
  obtain ⟨u, uPos, Q', qAdj, qIdem', -, read', placed⟩ :=
    choiProjection_of_expectation J iso wire cup cap finite mate
  have code : Q' = D.commutantChannel :=
    D.commutantChannel_eq_of_transposedChoiProjection hE.hermitian Q' qAdj qIdem' (u : ℂ)
      (Complex.ofReal_ne_zero.mpr uPos.ne') read'
  have choiHerm : (adjacentChoiOperator E).IsHermitian := by
    obtain ⟨Z, _, V, m, _, rd⟩ := hE.kraus
    rw [rd]
    exact (adjacentChoiOperator_normalizedGramChannel_posSemidef V m).isHermitian
  refine ⟨fun a b => (D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read a).trans
      (D.size_div_multiplicity_eq_of_choiProjection Q qIdem (t : ℂ) read b).symm, ⟨u, uPos, ?_⟩,
    commutantChannel_orthProjection_commutant D, code ▸ placed⟩
  rw [paperChoi_eq_adjacentChoi_transpose hE.hermitian choiHerm, read', code]

end SymPlGH.TwoSorted
