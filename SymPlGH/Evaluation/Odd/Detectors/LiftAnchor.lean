module

public import SymPlGH.Evaluation.Odd.Detectors.PowerMates
public import SymPlGH.Evaluation.Odd.Detectors.PowerReads
public import SymPlGH.Evaluation.Odd.Detectors.LiftCoordinates

/-!
# The anchor law of a lift read by a coordinate projection (Lemma 15.16 of (o))

Lemma 15.16 (the anchor rule of the word passages of a lift; the padding: for an isometric inclusion `i`
with projection `i i^*` read on the corresponding coordinate ranges on both sides, each presentation is restricted
by inserting `i` and then the adjoint coordinate inclusion, and the padded densities
pass), for a lift whose projection both padded presentations of `Pⁿ` read as one coordinate projection.

* `anchorLaw_of_reads`: **the anchor law of the word passages of a lift** from a coordinate projection `Φ` reading its
  projection in both presentations of `Pⁿ`, the commuting presentations of the probe, the unitary genuine mates of the
  ordinary passages of the probe and the vacuum reads of the bent densities of `Pⁿ` on `Φ`
  (`lift_densityPasses_of_vacuum` at an isometry onto the range of `Φ`, `exists_isometry_of_projection`);
* `unitorConj_adjoint`, `unitorConj_idem`: a coordinate map read on `X ⊗ 𝟙` through the right unitor;
* `readsL_congr`, `readsR_congr`: readings of equal maps;
* `readsL_power_one`, `readsR_power_one`: the presentations of `P¹` read `φ ▷ 𝟙` as the reading of `φ` through the
  right unitor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains

universe u v

section UnitorConj

variable {X : Coord}

/-- A coordinate map read on `X ⊗ 𝟙` through the right unitor is self-adjoint when the map is. -/
theorem unitorConj_adjoint {Q : X ⟶ X} (hQ : Coord.dagger.adjoint Q = Q) :
    Coord.dagger.adjoint ((ρ_ X).hom ≫ Q ≫ (ρ_ X).inv) = (ρ_ X).hom ≫ Q ≫ (ρ_ X).inv := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_rightUnitor_hom, LiftDagger.adjoint_rightUnitor_inv, hQ,
    Category.assoc]

/-- A coordinate map read on `X ⊗ 𝟙` through the right unitor is idempotent when the map is. -/
theorem unitorConj_idem {Q : X ⟶ X} (hQ : Q ≫ Q = Q) :
    ((ρ_ X).hom ≫ Q ≫ (ρ_ X).inv) ≫ ((ρ_ X).hom ≫ Q ≫ (ρ_ X).inv) = (ρ_ X).hom ≫ Q ≫ (ρ_ X).inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hQ]

end UnitorConj

namespace PaddingPresentations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}
  {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide}

/-- A left reading of a map is a left reading of every map equal to it. -/
theorem readsL_congr {X : C} {Pr : PaddingPresentations κ M H X} {φ φ' : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (e : φ = φ') (h : Pr.ReadsL φ' Φ) : Pr.ReadsL φ Φ := by
  subst e
  exact h

/-- A right reading of a map is a right reading of every map equal to it. -/
theorem readsR_congr {X : C} {Pr : PaddingPresentations κ M H X} {φ φ' : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (e : φ = φ') (h : Pr.ReadsR φ' Φ) : Pr.ReadsR φ Φ := by
  subst e
  exact h

/-- **The presentations of `P¹` read `φ ▷ 𝟙`** as the left reading of `φ` through the right unitor. -/
theorem readsL_power_one {Pr : PaddingPresentations κ M H s.probe.obj} {φ : s.probe.obj ⟶ s.probe.obj}
    {Φ : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsL φ Φ) :
    (power s Pr 1).ReadsL (φ ▷ 𝟙_ C) ((ρ_ Pr.Xo).hom ≫ Φ ≫ (ρ_ Pr.Xo).inv) := by
  rw [MonoidalCategory.whiskerRight_id]
  exact readsL_tensor_unit Pr.left_cancel Pr.right_cancel h

/-- **The right presentations of `P¹` read `φ ▷ 𝟙`** as the right reading of `φ` through the right unitor. -/
theorem readsR_power_one {Pr : PaddingPresentations κ M H s.probe.obj} {φ : s.probe.obj ⟶ s.probe.obj}
    {Φ : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsR φ Φ) :
    (power s Pr 1).ReadsR (φ ▷ 𝟙_ C) ((ρ_ Pr.Xo).hom ≫ Φ ≫ (ρ_ Pr.Xo).inv) := by
  rw [MonoidalCategory.whiskerRight_id]
  exact readsR_tensor_unit Pr.left_cancel Pr.right_cancel h

/-- **The anchor law of the word passages of a lift read by a coordinate projection** (Lemma 15.16 of (o)): if
both padded presentations of `Pⁿ` read the projection of the lift as a self-adjoint idempotent `Φ`, the presentations
of the probe commute, the genuine mates of the ordinary passages of the probe through the words are unitary, and the
bent densities of `Pⁿ` are read on `Φ`, then the restriction of the presentations to the range of `Φ` gives padded
densities that pass, whence the anchor rule. -/
theorem anchorLaw_of_reads (Pr : PaddingPresentations κ M H s.probe.obj) (X : TotalZeroLift s)
    (hPP : PresCommute Pr Pr)
    (hm : ∀ T, MateUnitary (Pr.toPaddingData.ordinaryPassage (D.cablePassage s.letterPassage T)))
    {Φ : (power s Pr X.n).Xo ⟶ (power s Pr X.n).Xo} (hΦ : Coord.dagger.adjoint Φ = Φ) (hΦ2 : Φ ≫ Φ = Φ)
    (hL : (power s Pr X.n).ReadsL X.proj Φ) (hR : (power s Pr X.n).ReadsR X.proj Φ)
    (hV : VacuumReads (power s Pr X.n) (fun T => s.powerThrough (D.cablePassage s.letterPassage T) X.n) Φ
      (fun f => f ∈ act.actual)) :
    Alpha.AnchorLaw X.wordPassage := by
  obtain ⟨r, v, hv1, hv2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (Coord.mat Φ)
    (congrArg Coord.mat hΦ) (congrArg Coord.mat hΦ2)
  have uiso : Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v ≫
      Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) = 𝟙 _ :=
    Coord.hom_ext hv1
  have uproj : Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v = Φ :=
    Coord.hom_ext hv2
  have hL' : (power s Pr X.n).ReadsL X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hL
  have hR' : (power s Pr X.n).ReadsR X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hR
  have hm' := lift_mate_unitary (s := s) Pr X _ uiso hL' hR' hPP hm
  exact anchorLaw_of_paddedDensity _ _ (lift_densityPasses_of_vacuum (s := s) Pr X _ uiso hL' hR'
    (fun T => (hm' T).1) (fun T => (hm' T).2) (coord_comp_proj uiso uproj) hV)

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
