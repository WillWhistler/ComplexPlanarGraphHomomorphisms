module

public import SymPlGH.Problem.Ordinary.OrdinaryLeftHostChannelPlacement
public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassageMarginal
public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredExpectation

/-!
# The ordinary expectation of an actual anchored unitary

A transparent host vector anchors the channel and its reflected
return. Finite ordinary rays force the return to be a projection.
The fixed ancillary vector puts the identity in the Kraus span,
so the channel itself is the anchored expectation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K] [Nonempty C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "e" => finTwoArrowEquiv C

/-- An actual unitary with its first host site and both ancillary
sites in the original order, fixing the two indicated subspaces. -/
structure OrdinaryAnchoredHostUnitary (tables : Set (Matrix C C K)) (embed : K →+* ℂ)
    (T : Matrix Triple Triple ℂ) : Prop where
  placement : Nonempty (OrdinaryScaledPlacement tables embed
    (T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C)))
  isometry : Tᴴ * T = 1
  coisometry : T * Tᴴ = 1
  uniform : ∀ w : Pair → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2
  ancilla : ∃ xi : Pair → ℂ, xi ≠ 0 ∧
    ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2


omit [DecidableEq C] in
/-- The row sum of the original scalar table recovers the exact
field multiplier whenever the normalized read fixes all ones. -/
theorem PlacedRectangular.toPairPlacement_of_uniform
    {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
    (A : Matrix Pair Pair ℂ) (P : PlacedRectangular L embed (A.submatrix e e))
    (uniform : A *ᵥ (fun _ => 1) = fun _ => 1) :
    L.PairPlacement embed A := by
  let x : Fin 2 → C := fun _ => Classical.choice ‹Nonempty C›
  let s : K := ∑ y : Fin 2 → C, P.table x y
  have oldRow : (∑ z : Pair, A (e x) z) = 1 := by
    simpa only [Matrix.mulVec, dotProduct, mul_one] using congrFun uniform (e x)
  have rawRow : (∑ y : Fin 2 → C, A (e x) (e y)) = 1 :=
    (Fintype.sum_equiv (finTwoArrowEquiv C) _ _ (fun _ => rfl)).trans oldRow
  have read (y : Fin 2 → C) : embed (P.table x y) = P.scale * A (e x) (e y) :=
    congrFun (congrFun P.read x) y
  have scale : embed s = P.scale := by
    change embed (∑ y : Fin 2 → C, P.table x y) = _
    rw [map_sum]
    simp_rw [read, ← Finset.mul_sum, rawRow, mul_one]
  exact ⟨P.table, P.actual, s, (map_ne_zero embed).mp (scale.symm ▸ P.nonzero),
    by rw [scale]; exact P.read⟩

omit [DecidableEq C] in
/-- Recover the field multiplier of the ordinary unmarked table. -/
theorem OrdinaryScaledPlacement.toPairPlacement_of_uniform
    {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
    (A : Matrix Pair Pair ℂ) (P : OrdinaryScaledPlacement tables embed (A.submatrix e e))
    (uniform : A *ᵥ (fun _ => 1) = fun _ => 1) :
    OrdinaryPairPlacement tables embed A :=
  PlacedRectangular.toPairPlacement_of_uniform A P uniform

/-- The two actually placed directions give the anchored host
expectation in the shared library. Its finite-power test uses the
same ordered channel and reverse channel. -/
theorem PlacedRectangular.anchored_host_expectation
    {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
    (T : Matrix Triple Triple ℂ)
    (F : PlacedRectangular L embed (T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C)))
    (mate : PlacedRectangular L embed
      ((T.submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C))ᴴ))
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1)
    (uniform : ∀ w : Pair → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2)
    (ancilla : ∃ xi : Pair → ℂ, xi ≠ 0 ∧
      ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2)
    (finite : (projectiveRay K '' L.values 4).Finite) :
    unitaryHostChannel T ∈ PlacedAnchoredChannel.expectationFamily L embed := by
  let head := ordinaryHeadPairEquiv C
  let P := PlacedRectangular.leftHostChannelOfAdjoint T F mate
  let back := mate.congr (Matrix.conjTranspose_submatrix T head head)
  let front := F.congr (show T.submatrix head head = (Tᴴ.submatrix head head)ᴴ by
    rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_conjTranspose])
  let reverse := PlacedRectangular.leftHostChannelOfAdjoint Tᴴ back front
  let A := unitaryHostChannel T
  let adjoint := reverse.congr (congrArg (fun M => M.submatrix e e) (unitaryHostChannel_adjoint T).symm)
  let returnPlacement := (P.series adjoint).congr (Matrix.submatrix_mul_equiv Aᴴ A e e e)
  have rays := returnPlacement.finite_pairPowerRays (Aᴴ * A) finite
  have unit := unitaryHostChannel_identities T iso coiso
  have anchor : A *ᵥ (fun _ => 1) = (fun _ => 1) := unitaryHostChannel_uniform T uniform
  have mateAnchor (w : Pair → ℂ) : Tᴴ *ᵥ (fun p => w p.2) = (fun p => w p.2) := by
    have moved := uniform w
    calc
      _ = Tᴴ *ᵥ (T *ᵥ (fun p => w p.2)) := by rw [moved]
      _ = _ := by rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have anchorAdj : Aᴴ *ᵥ (fun _ => 1) = (fun _ => 1) :=
    (unitaryHostChannel_adjoint T).symm ▸ unitaryHostChannel_uniform Tᴴ mateAnchor
  have live : (fun _ : Pair => (1 : ℂ)) ≠ 0 := by
    let x := Classical.choice ‹Nonempty C›
    exact fun zero => one_ne_zero (congrFun zero (x,x))
  have init := (channel_returns_of_finite_fixed_powerRays A _ _ live anchor anchorAdj rays).1
  obtain ⟨xi, xiLive, fixed⟩ := ancilla
  have identity := unitaryHostChannel_identity_mem_krausSpan T xi xiLive fixed
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (unitaryHostKraus T)
      Fintype.card_pos unit.1 unit.2 init identity
  have hermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermitian init
  exact ⟨⟨PlacedRectangular.toPairPlacement_of_uniform A P anchor,
    ⟨Pair × Pair, inferInstance, unitaryHostKraus T, Fintype.card Pair, Fintype.card_pos, rfl⟩,
    unit.1, unit.2, anchor⟩, hermitian, init⟩

namespace OrdinaryAnchoredHostUnitary

variable {M : Matrix C C K} {embed : K →+* ℂ}

/-- The actual normalized host channel of an anchored unitary is
a member of the common ordinary expectation family. -/
theorem expectation_mem {T : Matrix (C × (C × C)) (C × (C × C)) ℂ}
    (placed : OrdinaryAnchoredHostUnitary {M} embed T)
    (m : ℂ) (mLive : m ≠ 0) (H : Matrix C C ℂ) {period : ℕ} (large : 2 ≤ period)
    (block : ∀ i j, embed (M i j) = m * H i j) (torsion : ∀ i j, H i j ^ period = 1)
    (finite : (projectiveRay K '' orderedBoundaryGraphValues {M} 4).Finite) :
    unitaryHostChannel T ∈ OrdinaryAnchoredChannel.expectationFamily {M} embed := by
  obtain ⟨F⟩ := placed.placement
  obtain ⟨mate,_,_⟩ := F.exists_adjoint_hadamard m mLive H large block torsion
  exact PlacedRectangular.anchored_host_expectation T F mate placed.isometry placed.coisometry
    placed.uniform placed.ancilla finite

end OrdinaryAnchoredHostUnitary

end SymPlGH
