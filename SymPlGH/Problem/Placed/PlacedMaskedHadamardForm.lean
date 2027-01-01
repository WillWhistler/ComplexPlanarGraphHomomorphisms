module

public import SymPlGH.Problem.Masked.MaskedAnnulusStationarity
public import SymPlGH.Problem.Masked.MaskedDoubleHadamardForm
public import SymPlGH.Problem.Masked.MaskedClassDoubleStarRead
public import SymPlGH.Problem.Placed.PlacedChargedClassPassage

/-!
# The double Hadamard class chart of a placed mask

The same actual mask supplies the radial rays, the annulus
eigenvalue, and the class projector. The returned projector
is an ordered graph over the original palette with a fixed
scalar in its coefficient field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

private theorem rightPort_vertex {n : ℕ}
    (G : ResidueBoundaryGadget R (fun _ : Fin n => true)) (p : Fin n) :
    ∃ v, G.ports p = .inr v := by
  cases place : G.ports p with
  | inr v => exact ⟨v,rfl⟩
  | inl v =>
    have tag := G.typed p
    rw [place] at tag
    cases tag

/-- In addition to the class matrix, retain a normalized actual
graph for it on two original neutral ports. -/
structure PlacedClassMean (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (S : Finset (Fin q)) where
  projector : ResidueBoundaryGadget R (fun _ : Fin 2 => true)
  scalar : P.field.K
  scalarLive : scalar ≠ 0
  neutral : ∀ p, (projector.portCurrent p).2 = 0
  read : ∀ i j, embed (scalar * projector.tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v))) =
    balancedClassMean (Matrix.of fun a b => embed (P.block a b)) S i j

/-- The two factors and their projector in the same original palette. -/
structure PlacedMaskedHadamardForm (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (S : Finset (Fin q)) where
  numbering : MaskedHadamardClassNumbering (Matrix.of fun a b => embed (P.block a b)) S
  form : MaskedDoubleHadamardForm numbering
  classMean : PlacedClassMean R embed S
  classSupport : BalancedClassSupport (Matrix.of fun a b => embed (P.block a b)) S
  charged : PairedSignedStars.PlacedChargedClassCorrelation R embed S

set_option backward.isDefEq.respectTransparency false in
/-- The original graph for the class mean is obtained by substituting
the placed field at the two private mask vertices. -/
theorem nonempty_placedClassMean (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (common : R.rightOrder = R.leftOrder)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (table j) = if j ∈ S then 1 else 0) :
    Nonempty (PlacedClassMean R embed S) := by
  let A := singletonNeutralRight table placed
  let label := singletonNeutralRightLabel table placed
  let H := Matrix.of fun a b => embed (P.block a b)
  let G := MaskedClassDoubleStar.gadget A.residuePalette label common rfl
  let F := PlacedUnaryPalette.OpenInput.assemble A G
  let k := PlacedUnaryPalette.OpenInput.totalScale A G
  let b : ℕ := S.card
  let scalar : P.field.K := k⁻¹ * (((q : P.field.K)^2) * (b : P.field.K)^2)⁻¹
  have kLive : k ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero A G
  have kRead : embed k ≠ 0 := (map_ne_zero embed).mpr kLive
  let _ : CharZero P.field.K := P.field.intoQbar.charZero
  obtain ⟨a,active⟩ := live
  have qLive : (q : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr a.isLt.pos.ne'
  have bLive : (b : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a,active⟩).ne'
  have scalarLive : scalar ≠ 0 :=
    mul_ne_zero (inv_ne_zero kLive) (inv_ne_zero (mul_ne_zero (pow_ne_zero _ qLive) (pow_ne_zero _ bLive)))
  refine ⟨⟨F,scalar,scalarLive,?_,?_⟩⟩
  · intro p
    obtain ⟨v,place⟩ := rightPort_vertex G p
    rw [PlacedUnaryPalette.OpenInput.assemble_rightPortCurrent A G place]
    exact MaskedClassDoubleStar.neutral_ports A.residuePalette label common rfl p
  · intro i j
    calc
      _ = ((q : ℂ)^2 * (S.card : ℂ)^2)⁻¹ * embed (G.tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v))) := by
        change embed (scalar * (PlacedUnaryPalette.OpenInput.assemble A G).tensor _ ) = _
        rw [PlacedUnaryPalette.OpenInput.assemble_tensor]
        change embed ((k⁻¹ * (((q : P.field.K)^2) * (b : P.field.K)^2)⁻¹) *
          (k * (show P.field.K from G.tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v))))) = _
        simp only [map_mul,map_inv₀,map_pow,map_natCast,b]
        calc
          _ = (((q : ℂ)^2 * (S.card : ℂ)^2)⁻¹ * embed (G.tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v)))) *
              ((embed k)⁻¹ * embed k) := by ring
          _ = _ := by rw [inv_mul_cancel₀ kRead,mul_one]
      _ = balancedClassMean H S i j := by
        have known := MaskedClassDoubleStar.normalized_tensor_eq_classMean (R := A.residuePalette)
          embed torsion label common rfl S ⟨a,active⟩ maskRead i j
        exact known

set_option backward.isDefEq.respectTransparency false in
/-- Finite raw type on the original two- and four-port row words
and an actual neutral support mask produce the class chart and
the actual class projector together. -/
theorem nonempty_placedMaskedHadamardForm (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard)
    (common : R.rightOrder = R.leftOrder)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (table j) = if j ∈ S then 1 else 0)
    (finiteTwo : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    (finiteFour : (ResidueBoundaryGadget.rays R (fun _ : Fin 4 => false)).Finite) :
    Nonempty (PlacedMaskedHadamardForm R embed S) := by
  let A := singletonNeutralRight table placed
  let label := singletonNeutralRightLabel table placed
  let H := Matrix.of fun a b => embed (P.block a b)
  have stationarity := MaskedAnnulusLayer.annulus_stationarity (R := A.residuePalette)
    embed torsion hadamard label common rfl S live maskRead (A.finite_rays_of_original finiteTwo)
      (A.finite_rays_of_original finiteFour)
  have radial := MaskedAnnulusLayer.finite_radialPowerRays (T := A.residuePalette)
    embed torsion label common rfl S maskRead (A.finite_rays_of_original finiteTwo)
  have support := balancedClassSupport_of_stationarity H hadamard S live
    (by rw [Fintype.card_fin]; exact stationarity)
  obtain ⟨row⟩ := nonempty_maskedRadialRowChart H hadamard S live radial
  obtain ⟨numbering⟩ := nonempty_maskedHadamardClassNumbering hadamard live row support
  obtain ⟨form⟩ := nonempty_maskedDoubleHadamardForm numbering hadamard
  obtain ⟨projector⟩ := nonempty_placedClassMean embed torsion common table placed S live maskRead
  obtain ⟨charged⟩ := PairedSignedStars.nonempty_placedChargedClassCorrelation
    embed torsion common table placed S live maskRead
  exact ⟨⟨numbering,form,projector,support,charged⟩⟩

end SymPlGH.TwoSorted
