module

public import SymPlGH.Paper.NormalForm.General
public import SymPlGH.Paper.PrintedForms.TwinSumPrinted

/-!
# Arbitrary magnitudes in the bipartite case (Lemma 3.1) and the twin sums of both sides
(Lemma 4.2)

A *bipartite form with arbitrary magnitudes* has the display (form-bip) and the laws
(laws-bip) of a bipartite normal form, with the magnitudes of the rows and those of the columns
only required to be nonzero. On each side the magnitudes are replaced by one representative of
each class of magnitudes that differ by roots of unity, and the roots of unity are moved into
the phases of that side, as in the nonbipartite case (`GeneralForm.toNormalForm`).

* `hasBipartiteNormalForm_iff_nonempty_bipartiteGeneralForm`: the matrix of a bipartite block
  has a normal form exactly when it has the form (form-bip) with arbitrary nonzero magnitudes
  and phases satisfying (laws-bip).
* `lemma_3_1`: both sentences of Lemma 3.1.
* `BipartiteNormalForm.rowTwinSum_eq_powerSum`, `colTwinSum_eq_powerSum`: Lemma 4.2 for the
  rows and for the columns of a bipartite block in normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

/-- **A bipartite form with arbitrary nonzero magnitudes**: the display (form-bip) and the
laws (laws-bip) of a bipartite normal form, with nonzero magnitudes on each side in place of
reduced ones. -/
structure BipartiteGeneralForm {L R : Type} (B : L → R → K) where
  bits : ℕ
  order : ℕ
  rowTwins : ℕ
  colTwins : ℕ
  order_pos : 0 < order
  rowTwins_pos : 0 < rowTwins
  colTwins_pos : 0 < colTwins
  rowColour : L ≃ (Fin bits → Fin 2) × Fin order × Fin rowTwins
  colColour : R ≃ (Fin bits → Fin 2) × Fin order × Fin colTwins
  scale : K
  scale_ne_zero : scale ≠ 0
  coupling : Fin bits → K
  coupling_ne_zero : ∀ j, coupling j ≠ 0
  coupling_pow_four_ne_one : ∀ j, coupling j ^ 4 ≠ 1
  hadamard : Matrix (Fin order) (Fin order) K
  hadamard_isRootHadamard : IsRootHadamard hadamard
  rowMagnitude : Fin rowTwins → K
  colMagnitude : Fin colTwins → K
  rowMagnitude_ne_zero : ∀ k, rowMagnitude k ≠ 0
  colMagnitude_ne_zero : ∀ k, colMagnitude k ≠ 0
  rowPhase : (Fin bits → Fin 2) → Fin order → Fin rowTwins → K
  colPhase : (Fin bits → Fin 2) → Fin order → Fin colTwins → K
  rowPhase_root : ∀ s a k, IsOfFinOrder (rowPhase s a k)
  colPhase_root : ∀ s a k, IsOfFinOrder (colPhase s a k)
  entry : ∀ s a k s' a' k', B (rowColour.symm (s, a, k)) (colColour.symm (s', a', k')) =
    scale * gridFactor coupling s s' * hadamard a a' * rowMagnitude k * colMagnitude k' *
      rowPhase s a k * colPhase s' a' k'
  rowProfileLaw : ProfileLaw rowPhase rowMagnitude
  rowSignLaw : SignLaw rowPhase rowMagnitude
  colProfileLaw : ProfileLaw colPhase colMagnitude
  colSignLaw : SignLaw colPhase colMagnitude

namespace BipartiteGeneralForm

variable {L R : Type} {B : L → R → K} (F : BipartiteGeneralForm B)

/-- **A bipartite form with arbitrary nonzero magnitudes gives a bipartite normal form**: on
each side the magnitudes are replaced by representatives and the roots of unity are moved into
the phases of that side. -/
def toNormalFormOfGeneral : BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude k := F.rowMagnitude (repTwin F.rowMagnitude F.rowMagnitude_ne_zero k)
  colMagnitude k := F.colMagnitude (repTwin F.colMagnitude F.colMagnitude_ne_zero k)
  rowMagnitude_reduced := reduced_repTwin F.rowMagnitude_ne_zero
  colMagnitude_reduced := reduced_repTwin F.colMagnitude_ne_zero
  rowPhase := movedPhase F.rowPhase F.rowMagnitude F.rowMagnitude_ne_zero
  colPhase := movedPhase F.colPhase F.colMagnitude F.colMagnitude_ne_zero
  rowPhase_root := movedPhase_root F.rowMagnitude_ne_zero F.rowPhase_root
  colPhase_root := movedPhase_root F.colMagnitude_ne_zero F.colPhase_root
  entry s a k s' a' k' := by
    rw [F.entry]
    have h1 := F.rowMagnitude_ne_zero (repTwin F.rowMagnitude F.rowMagnitude_ne_zero k)
    have h2 := F.colMagnitude_ne_zero (repTwin F.colMagnitude F.colMagnitude_ne_zero k')
    simp only [movedPhase]
    field_simp
  rowProfileLaw := profileLaw_moved F.rowMagnitude_ne_zero F.rowProfileLaw
  rowSignLaw := signLaw_moved F.rowMagnitude_ne_zero F.rowSignLaw
  colProfileLaw := profileLaw_moved F.colMagnitude_ne_zero F.colProfileLaw
  colSignLaw := signLaw_moved F.colMagnitude_ne_zero F.colSignLaw

/-- A matrix with a bipartite form of arbitrary nonzero magnitudes has a bipartite normal
form. -/
theorem hasBipartiteNormalForm (F : BipartiteGeneralForm B) : HasBipartiteNormalForm B :=
  ⟨F.toNormalFormOfGeneral⟩

end BipartiteGeneralForm

/-- A bipartite normal form is a bipartite form with arbitrary nonzero magnitudes. -/
def BipartiteNormalForm.toGeneralForm {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B) :
    BipartiteGeneralForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude := F.rowMagnitude
  colMagnitude := F.colMagnitude
  rowMagnitude_ne_zero := F.rowMagnitude_reduced.1
  colMagnitude_ne_zero := F.colMagnitude_reduced.1
  rowPhase := F.rowPhase
  colPhase := F.colPhase
  rowPhase_root := F.rowPhase_root
  colPhase_root := F.colPhase_root
  entry := F.entry
  rowProfileLaw := F.rowProfileLaw
  rowSignLaw := F.rowSignLaw
  colProfileLaw := F.colProfileLaw
  colSignLaw := F.colSignLaw

/-- **Existence of a bipartite normal form with arbitrary magnitudes**: the matrix of a
bipartite block has a normal form exactly when it has the form (form-bip) with arbitrary
nonzero magnitudes of the rows and of the columns, and phases satisfying the laws (laws-bip). -/
theorem hasBipartiteNormalForm_iff_nonempty_bipartiteGeneralForm {L R : Type} (B : L → R → K) :
    HasBipartiteNormalForm B ↔ Nonempty (BipartiteGeneralForm B) :=
  ⟨fun ⟨F⟩ => ⟨F.toGeneralForm⟩, fun ⟨F⟩ => F.hasBipartiteNormalForm⟩

/-- **Lemma 3.1** (arbitrary magnitudes). A nonbipartite block has a normal form if and only if
it has the form (form) with arbitrary nonzero numbers in the place of the magnitudes and phases
that satisfy the laws (laws). The matrix of a bipartite block has a normal form if and only if
it has the form (form-bip) with arbitrary nonzero numbers in the place of the magnitudes of the
rows and of those of the columns, and phases that satisfy the laws (laws-bip). -/
theorem lemma_3_1 :
    (∀ {X : Type} (A : X → X → K), HasNormalForm A ↔ Nonempty (GeneralForm A)) ∧
    (∀ {L R : Type} (B : L → R → K), HasBipartiteNormalForm B ↔ Nonempty (BipartiteGeneralForm B)) :=
  ⟨fun A => hasNormalForm_iff_nonempty_generalForm A,
    fun B => hasBipartiteNormalForm_iff_nonempty_bipartiteGeneralForm B⟩

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K}

open Classical in
/-- **Lemma 4.2 for the rows of a bipartite block.** If the profiles of the row classes
satisfy the laws with the data `π`, `ε` and `b`, then at every row class `(s, a)` and every
degree `d`, `∑_k (ρ_k θ_{(s,a,k)})^d = (-1)^{b(d)·s} ε_a(d) P(d)` with
`P(d) = ∑_ρ ρ^d π(d)_ρ` over the distinct magnitudes of the rows. -/
theorem rowTwinSum_eq_powerSum (F : BipartiteNormalForm B) {π : ℕ → K → K}
    {ε : Fin F.order → ℕ → K} {b : ℕ → Fin F.bits → Bool}
    (laws : ∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
      phaseProfile F.rowPhase F.rowMagnitude s a d = signCharacter (K := K) (b d) s • (ε a d • π d))
    (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ) :
    ∑ k, (F.rowMagnitude k * F.rowPhase s a k) ^ d =
      signCharacter (K := K) (b d) s * ε a d *
        ∑ r ∈ Finset.univ.image F.rowMagnitude, r ^ d * π d r :=
  twinSum_eq_sign_mul_mult_mul_powerSum laws s a d

open Classical in
/-- **Lemma 4.2 for the columns of a bipartite block.** If the profiles of the column classes
satisfy the laws with the data `π'`, `ε'` and `b'`, then at every column class `(s', a')` and
every degree `d`, `∑_{k'} (ρ'_{k'} θ'_{(s',a',k')})^d = (-1)^{b'(d)·s'} ε'_{a'}(d) P'(d)` with
`P'(d) = ∑_ρ ρ^d π'(d)_ρ` over the distinct magnitudes of the columns. -/
theorem colTwinSum_eq_powerSum (F : BipartiteNormalForm B) {π' : ℕ → K → K}
    {ε' : Fin F.order → ℕ → K} {b' : ℕ → Fin F.bits → Bool}
    (laws : ∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
      phaseProfile F.colPhase F.colMagnitude s a d =
        signCharacter (K := K) (b' d) s • (ε' a d • π' d))
    (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ) :
    ∑ k, (F.colMagnitude k * F.colPhase s a k) ^ d =
      signCharacter (K := K) (b' d) s * ε' a d *
        ∑ r ∈ Finset.univ.image F.colMagnitude, r ^ d * π' d r :=
  twinSum_eq_sign_mul_mult_mul_powerSum laws s a d

end BipartiteNormalForm

end SymPlGH.Paper
