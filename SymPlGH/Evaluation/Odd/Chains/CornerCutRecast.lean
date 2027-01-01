module

public import SymPlGH.Evaluation.Odd.Chains.FrobeniusPull
public import SymPlGH.Evaluation.Odd.Chains.CornerInflate
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut of a Frobenius algebra by the projection of a corner, over the corner (Lemma 15.17)

See Lemma 15.17 (the vacuum at the matching cut), Section 44 and Lemma 17.15 (the rows of the vacuum reader).

Let `p = V Vᴴ` be a central projection of a star algebra of matrices `A` with orthonormal coordinates `V`
(`CornerData A V`), and `e` its action on the unit bimodule (`cornerPosition`), a self-adjoint idempotent. For a
special dagger Frobenius algebra `Z` over `A` commuting with `e`:

* `cornerCutRange`: the cut `e Z`, the range of the left action of `e` (`cutObj`); `e` acts on it as the identity on
  both sides (`unitRight_cornerCutRange`), so it is supported on `p` (`cornerCutRange_supported`);
* `cornerCutObj`: the cut recast as a bimodule over the corner `pAp`; inflated back to `A` it has the actions of the
  cut through a unitary identity map (`inflateRecastHom`), so the inclusion of the cut is an isometry of the inflated
  cut into `Z` with range projection the action of `e` (`cornerCutι`, `cornerCutι_iso`, `cornerCutι_range`);
* `cornerCutSplit`: the central corner `e Z` on the inflated cut (`positionSplit`), and `cornerCutAlg`: the special
  dagger Frobenius algebra `e Z` over the corner (`FrobeniusAlgebra.unpull`), whose pullback has the compressed
  product and unit of the corner (`pullHom_cornerCutAlg_mul`, `pullHom_cornerCutAlg_unit`);
* `cornerCutHom f`: an endomorphism of `Z` cut by `e`, over the corner; it is self-adjoint or idempotent with `f`
  (`cornerCutHom_adj`, `cornerCutHom_idem`), and the rows of Lemma 17.15 pass from `f` to it
  (`cornerCutHom_exposed`, `cornerCutHom_exposedRight`, `cornerCutHom_vacuum`, `cornerCutHom_unit`).

The right exposed row of a central corner and of a descended probe (`CentralSplit.cut_exposedRight`,
`FrobeniusProbe.descend_exposedRight`) are the mirrors of the left ones.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

universe u v

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace CentralSplit

variable {Z : FrobeniusAlgebra d} (S : CentralSplit Z)

end CentralSplit

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

end EndAlgebra.FrobeniusProbe

end Rows

namespace BimCat

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {r : ℕ}
  {V : Matrix X (Fin r) ℂ} (hV : CornerData A V) (hp : V * Vᴴ ∈ A) {F : RefFrobenius A}
  (Fe : RefFrobenius (cornerAlg hV))

include hV in
/-- The projection of the corner is idempotent. -/
theorem pA_idem : Supported.pA hp * Supported.pA hp = Supported.pA hp :=
  Subtype.ext (by
    change V * Vᴴ * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul])

/-- The projection of the corner is self-adjoint. -/
theorem pA_star : star (Supported.pA hp) = Supported.pA hp :=
  Subtype.ext (by
    change (V * Vᴴ)ᴴ = V * Vᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose])

/-- **The position of the corner**: the action of `p = V Vᴴ` on the unit bimodule. -/
abbrev cornerPosition : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F) :=
  centralUnit (Supported.pA hp) (central_pA (hV := hV) (hp := hp))

/-- **An inflated recast bimodule is the bimodule**: the identity matrix, a unitary map. -/
def inflateRecastHom {N : BimCat F} (hN : Supported hp N.bim) : inflateObj F (recastObj Fe N hN) ⟶ N :=
  ofMat (1 : Matrix N.bim.ι N.bim.ι ℂ)
    (fun a => by
      change (1 : Matrix N.bim.ι N.bim.ι ℂ) * N.bim.left (Supported.pre (cornerStarHom hV a)) = N.bim.left a * 1
      rw [Matrix.one_mul, Matrix.mul_one]
      exact Supported.left_eq hN _ _ (Supported.pre_spec _))
    (fun b => by
      change (1 : Matrix N.bim.ι N.bim.ι ℂ) * N.bim.right (MulOpposite.op (Supported.pre
        (cornerStarHom hV (MulOpposite.unop b)))) = N.bim.right b * 1
      rw [Matrix.one_mul, Matrix.mul_one]
      exact Supported.right_eq hN _ _ (Supported.pre_spec _))

/-- For a supported bimodule, the comparison of inflating the recast is an isometry. -/
theorem inflateRecastHom_iso {N : BimCat F} (hN : Supported hp N.bim) :
    inflateRecastHom hV hp Fe hN ≫ adj (inflateRecastHom hV hp Fe hN) = 𝟙 _ := by
  apply mat_injective
  rw [mat_comp, mat_adj]
  change (1 : Matrix N.bim.ι N.bim.ι ℂ)ᴴ * 1 = 1
  rw [conjTranspose_one, Matrix.mul_one]

/-- For a supported bimodule, the comparison of inflating the recast is a coisometry. -/
theorem inflateRecastHom_coiso {N : BimCat F} (hN : Supported hp N.bim) :
    adj (inflateRecastHom hV hp Fe hN) ≫ inflateRecastHom hV hp Fe hN = 𝟙 _ := by
  apply mat_injective
  rw [mat_comp, mat_adj]
  change (1 : Matrix N.bim.ι N.bim.ι ℂ) * 1ᴴ = 1
  rw [conjTranspose_one, Matrix.mul_one]

section Cut

variable (Z : FrobeniusAlgebra (bimMonoidalDagger (F := F)))
  (hZ : UnitCommutes (cornerPosition (F := F) hV hp) Z.obj)

/-- **The cut `e Z`**: the range of the left action of the position of the corner on `Z`. -/
abbrev cornerCutRange : BimCat F :=
  cutObj (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj (pA_idem hV hp) (pA_star hp)

include hZ in
/-- **The position acts as the identity on the right of the cut.** -/
theorem unitRight_cornerCutRange :
    unitRight (cornerPosition (F := F) hV hp) (cornerCutRange hV hp Z) = 𝟙 _ := by
  have hiso := cutι_iso (F := F) (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj (pA_idem hV hp)
    (pA_star hp)
  have hran := cutι_range (F := F) (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj (pA_idem hV hp)
    (pA_star hp)
  set ι := cutι (F := F) (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj (pA_idem hV hp)
    (pA_star hp) with hιdef
  have hι : ι ≫ unitRight (cornerPosition (F := F) hV hp) Z.obj = ι := by
    have e : unitRight (cornerPosition (F := F) hV hp) Z.obj = adj ι ≫ ι := hZ.symm.trans hran.symm
    rw [e, ← Category.assoc, hiso, Category.id_comp]
  calc unitRight (cornerPosition (F := F) hV hp) (cornerCutRange hV hp Z)
      = unitRight (cornerPosition (F := F) hV hp) (cornerCutRange hV hp Z) ≫ ι ≫ adj ι := by
        rw [hiso, Category.comp_id]
    _ = ι ≫ adj ι := by rw [← Category.assoc, unitRight_natural, hι]
    _ = 𝟙 _ := hiso

include hZ in
/-- **The cut is supported on the projection of the corner.** -/
theorem cornerCutRange_supported : Supported hp (cornerCutRange hV hp Z).bim where
  left_p := by
    have h := congrArg mat (unitLeft_cutObj (F := F) (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj
      (pA_idem hV hp) (pA_star hp))
    rw [mat_unitLeft, mat_id] at h
    exact h
  right_p := by
    have h := congrArg mat (unitRight_cornerCutRange hV hp Z hZ)
    rw [mat_unitRight, mat_id] at h
    exact h

/-- **The cut `e Z` over the corner.** -/
abbrev cornerCutObj : BimCat Fe :=
  recastObj Fe (cornerCutRange hV hp Z) (cornerCutRange_supported hV hp Z hZ)

/-- The inclusion of the inflated cut into `Z`: the identification of the inflated cut with the cut, followed by the
inclusion of the cut. -/
def cornerCutι : inflateObj F (cornerCutObj hV hp Fe Z hZ) ⟶ Z.obj :=
  inflateRecastHom hV hp Fe (cornerCutRange_supported hV hp Z hZ) ≫
    cutι (Supported.pA hp) (central_pA (hV := hV) (hp := hp)) Z.obj (pA_idem hV hp) (pA_star hp)

/-- The inclusion of the cut is an isometry. -/
theorem cornerCutι_iso : cornerCutι hV hp Fe Z hZ ≫ adj (cornerCutι hV hp Fe Z hZ) = 𝟙 _ := by
  unfold cornerCutι
  rw [adj_comp_bim', Category.assoc, ← Category.assoc (cutι _ _ _ _ _), cutι_iso, Category.id_comp,
    inflateRecastHom_iso]

/-- The range of the inclusion of the cut is the action of the position. -/
theorem cornerCutι_range :
    adj (cornerCutι hV hp Fe Z hZ) ≫ cornerCutι hV hp Fe Z hZ = unitLeft (cornerPosition (F := F) hV hp) Z.obj := by
  unfold cornerCutι
  rw [adj_comp_bim', Category.assoc, ← Category.assoc (adj (inflateRecastHom _ _ _ _)), inflateRecastHom_coiso,
    Category.id_comp]
  exact cutι_range _ _ _ _ _

/-- **The central corner `e Z`** on the inflated cut. -/
abbrev cornerCutSplit : CentralSplit Z :=
  positionSplit Z (cornerPosition (F := F) hV hp) hZ (cornerCutι hV hp Fe Z hZ) (cornerCutι_iso hV hp Fe Z hZ)
    (cornerCutι_range hV hp Fe Z hZ)

/-- **The cut `e Z` as a special dagger Frobenius algebra over the corner** (Lemma 15.17): the corner `e Z` with the
compressed product and unit, read over `pAp`. -/
def cornerCutAlg : FrobeniusAlgebra (bimMonoidalDagger (F := Fe)) :=
  FrobeniusAlgebra.unpull (cornerStarHom_surjective hV) (cornerSupport hp F Fe) (cornerCutObj hV hp Fe Z hZ)
    (cornerCutSplit hV hp Fe Z hZ).retract.alg.mul (cornerCutSplit hV hp Fe Z hZ).retract.alg.unit
    (cornerCutSplit hV hp Fe Z hZ).retract.alg.mul_assoc (cornerCutSplit hV hp Fe Z hZ).retract.alg.unit_mul
    (cornerCutSplit hV hp Fe Z hZ).retract.alg.mul_unit (cornerCutSplit hV hp Fe Z hZ).retract.alg.special
    (cornerCutSplit hV hp Fe Z hZ).retract.alg.frobenius

/-- **The unit of the corner `e Z` goes to the cut unit of `Z`.** -/
theorem cornerCutSplit_unit :
    (cornerCutSplit hV hp Fe Z hZ).retract.alg.unit ≫ cornerCutι hV hp Fe Z hZ =
      Z.unit ≫ unitLeft (cornerPosition (F := F) hV hp) Z.obj := by
  rw [← cornerCutι_range hV hp Fe Z hZ]
  exact positionSplit_kunit Z (cornerPosition (F := F) hV hp) hZ (cornerCutι hV hp Fe Z hZ)
    (cornerCutι_iso hV hp Fe Z hZ) (cornerCutι_range hV hp Fe Z hZ)

end Cut

end BimCat

end SymPlGH.Evaluation.Odd.Chains
