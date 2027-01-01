module

public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Padded readings of maps cut by a position commuting with the probe (Lemma 15.16 and Section 15)

Lemma 15.16 (the free presentations of a probe through the pads), Section 15 (the pads `S = eW`, `Sᵛ = Wᵛe`
of the matching cut `e`; `z X = X z` for the positions commuting with a probe).

For padded presentations of a probe `X`, an endomorphism `z` of the unit with `z X = X z`, and a map `φ` read as `Φ`,
the padded map of `(φ ⊗ 1_X)(1_X ⊗ f)` is `Φ ⊗ K_f` in the presentation at `X`, `K_f` the padded map of `f`
(`pad_whiskerRight_comp_whiskerLeft`). Hence:

* `readsL₂_cut_eq_zero`: **a map cut by `z` on the right and read by the presentations has zero reading** unless the
  left action of `z` on `X` is the identity (`Φ ⊗ (1 - K) = 0` with `K` the padded left action of `z`);
* `trace_pad_cut`: **the trace of the padded map of `χ ⊗ 1_X`**, `χ = z E z`, is `tr Φ_E · tr K`, and that of the
  left action of `z` on `X ⊗ X` is `|Xo| tr K`, so `|Xo| tr pad(χ ⊗ 1_X) = tr Φ_E · tr pad(z ⊗ 1_X)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- **The padded map** `1_M f 1_H` read in coordinates, for the pads of a presentation. -/
abbrev padMap {X : C} (_ : PaddingPresentations κ M H X) {A B : C} (f : A ⟶ B) :
    κ.obj ((M ⊗ A) ⊗ H) ⟶ κ.obj ((M ⊗ B) ⊗ H) :=
  κ.map ((M ◁ f) ▷ H)

/-- With `z X = X z`, the left action of `z` on `X ⊗ X` is the left action on the second factor. -/
theorem lact_whiskerRight_eq {X : C} {z : 𝟙_ C ⟶ 𝟙_ C} (hz : Chains.UnitCommutes z X) :
    Decision.Spaces.Pair.lact z X ▷ X = X ◁ Decision.Spaces.Pair.lact z X := by
  have e : Decision.Spaces.Pair.lact z X = Decision.Spaces.Pair.ract z X := hz
  rw [Decision.Spaces.Pair.whiskerLeft_lact, e]

/-- **The padded map of `(φ ⊗ 1_X)(1_X ⊗ f)` in the presentation at `X`** is `Φ ⊗ K_f`. -/
theorem pad_whiskerRight_comp_whiskerLeft {X : C} {Pr : PaddingPresentations κ M H X} {φ : X ⟶ X}
    {Φ : Pr.Xo ⟶ Pr.Xo} (h : ReadsL₂ Pr Pr φ Φ) (f : X ⟶ X) :
    κ.map ((M ◁ ((φ ▷ X) ≫ (X ◁ f))) ▷ H) =
      (Pr.presL X).hom ≫ (Φ ▷ _) ≫ (Pr.Xo ◁ κ.map ((M ◁ f) ▷ H)) ≫ (Pr.presL X).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, κ.map_comp, h X, Pr.presL_natural f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The trace of a coordinate map conjugated by an isomorphism. -/
theorem trace_conj_iso {A B : Coord} (e : A ≅ B) (g : B ⟶ B) :
    (Coord.mat (e.hom ≫ g ≫ e.inv)).trace = (Coord.mat g).trace := by
  have h1 : Coord.mat e.hom * Coord.mat e.inv = 1 := by
    rw [← Coord.mat_comp, e.inv_hom_id, Coord.mat_id]
  rw [Coord.mat_comp, Coord.mat_comp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **The trace of the padded map of `(φ ⊗ 1_X)(1_X ⊗ f)`** is `tr Φ · tr K_f`. -/
theorem trace_pad_whiskerRight_comp_whiskerLeft {X : C} {Pr : PaddingPresentations κ M H X} {φ : X ⟶ X}
    {Φ : Pr.Xo ⟶ Pr.Xo} (h : ReadsL₂ Pr Pr φ Φ) (f : X ⟶ X) :
    (Coord.mat (κ.map ((M ◁ ((φ ▷ X) ≫ (X ◁ f))) ▷ H))).trace =
      (Coord.mat Φ).trace * (Coord.mat (κ.map ((M ◁ f) ▷ H))).trace := by
  rw [pad_whiskerRight_comp_whiskerLeft h f, ← Category.assoc (Φ ▷ _), trace_conj_iso, Coord.mat_comp, Coord.mat_whiskerRight,
    Coord.mat_whiskerLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_kronecker]

/-- **The trace of the padded map of `χ ⊗ 1_X`, `χ = z E z`**, is `tr Φ_E` times the trace of the padded left action
of `z` on `X`, for an idempotent `z` commuting with the probe. -/
theorem trace_pad_cut_lact {X : C} {Pr : PaddingPresentations κ M H X} {z : 𝟙_ C ⟶ 𝟙_ C} (hzz : z ≫ z = z)
    (hz : Chains.UnitCommutes z X) {E : X ⟶ X} {ΦE : Pr.Xo ⟶ Pr.Xo} (h : ReadsL₂ Pr Pr E ΦE) :
    (Coord.mat (κ.map ((M ◁ ((Decision.Spaces.Pair.lact z X ≫ E ≫ Decision.Spaces.Pair.lact z X) ▷ X)) ▷
          H))).trace =
      (Coord.mat ΦE).trace * (Coord.mat (κ.map ((M ◁ Decision.Spaces.Pair.lact z X) ▷ H))).trace := by
  set L := Decision.Spaces.Pair.lact z X
  have hL : L ≫ L = L := by
    simp only [L]; rw [Decision.Spaces.Pair.lact_comp, hzz]
  have eχ : (L ≫ E ≫ L) ▷ X = (E ▷ X) ≫ (X ◁ L) := by
    rw [← Category.assoc, Decision.Spaces.Pair.lact_natural z E, Category.assoc, hL, comp_whiskerRight,
      lact_whiskerRight_eq hz]
  rw [eχ, trace_pad_whiskerRight_comp_whiskerLeft h]

/-- A nonzero idempotent complex matrix has nonzero trace (its trace is its rank). -/
theorem trace_ne_zero_of_idem_mat {Y : Type} [Fintype Y] [DecidableEq Y] {A : Matrix Y Y ℂ} (h : A * A = A)
    (hA : A ≠ 0) : A.trace ≠ 0 := by
  intro h0
  have hi : IsIdempotentElem (Matrix.toLin' A) := by
    show (Matrix.toLin' A).comp (Matrix.toLin' A) = Matrix.toLin' A
    rw [← Matrix.toLin'_mul, h]
  have ht : LinearMap.trace ℂ (Y → ℂ) (Matrix.toLin' A) = 0 := by
    rw [Matrix.trace_toLin'_eq]
    exact h0
  have hz := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).1 ht
  exact hA (Matrix.toLin'.injective (by rw [hz, map_zero]))

/-- **The padded left action of a nonzero idempotent action has nonzero trace.** -/
theorem trace_pad_lact_ne_zero {X : C} (Pr : PaddingPresentations κ M H X) {z : 𝟙_ C ⟶ 𝟙_ C} (hzz : z ≫ z = z)
    (hne : Decision.Spaces.Pair.lact z X ≠ 0) :
    (Coord.mat (κ.map ((M ◁ Decision.Spaces.Pair.lact z X) ▷ H))).trace ≠ 0 := by
  set L := Decision.Spaces.Pair.lact z X
  have hL : L ≫ L = L := by
    simp only [L]; rw [Decision.Spaces.Pair.lact_comp, hzz]
  apply trace_ne_zero_of_idem_mat
  · rw [← Coord.mat_comp, κ.map_pad_comp, hL]
  · intro h0
    apply hne
    have e : κ.map ((M ◁ L) ▷ H) = κ.map ((M ◁ (0 : X ⟶ X)) ▷ H) := by
      apply Coord.hom_ext
      rw [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight, map_zero, Coord.mat_zero]
      exact h0
    exact Pr.left_cancel (Pr.right_cancel (κ.map_injective e))

/-- With `z X = X z` and `z Y = Y z`, `z (X ⊗ Y) = (X ⊗ Y) z`. -/
theorem unitCommutes_tensor {X Y : C} {z : 𝟙_ C ⟶ 𝟙_ C} (hX : Chains.UnitCommutes z X)
    (hY : Chains.UnitCommutes z Y) : Chains.UnitCommutes z (X ⊗ Y) := by
  have eX : Decision.Spaces.Pair.lact z X = Decision.Spaces.Pair.ract z X := hX
  have eY : Decision.Spaces.Pair.lact z Y = Decision.Spaces.Pair.ract z Y := hY
  change Decision.Spaces.Pair.lact z (X ⊗ Y) = Decision.Spaces.Pair.ract z (X ⊗ Y)
  rw [Decision.Spaces.Pair.lact_tensor, eX, ← Decision.Spaces.Pair.whiskerLeft_lact, eY,
    Decision.Spaces.Pair.ract_tensor]

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations
