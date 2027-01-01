module

public import SymPlGH.Evaluation.Symmetric.OpenedReaders
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMap

/-!
# A map into a code leg pinned at a point

See Lemmas 17.27 and 17.16 and Theorem 13.16. A map `m : W → K ⊗ W` pinned at a
point `p : 1 → K` is `m (p† ⊗ 1) λ : W → W` (`pin`); a reader pinned at an opened point is the pin of its
reading (`GeneratedReading.pinned_eq_pin`). Pinning moves a map of the code leg from the point to the map
(`pin_comp_point`), is carried by conjugation with unitaries of the leg and of `W` (`pin_conj`), and by
a monoidal functor preserving the adjoints, through its comparisons (`pin_map`); so a reader of a reading
followed by a dagger tensor functor, pinned at the image points, is the image of the pin of the reader
(`GeneratedReading.pinned_comp_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v u' v'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']

/-- **A map into a code leg pinned at a point**: `m (p† ⊗ 1) λ`. -/
def pin (d : MonoidalDagger Q) {K W : Q} (m : W ⟶ K ⊗ W) (p : 𝟙_ Q ⟶ K) : W ⟶ W :=
  m ≫ (d.adjoint p ▷ W) ≫ (λ_ W).hom

variable (d : MonoidalDagger Q)

/-- **Pinning moves a map of the code leg from the point to the map.** -/
theorem pin_comp_point {K K' W : Q} (m : W ⟶ K' ⊗ W) (p : 𝟙_ Q ⟶ K) (w : K ⟶ K') :
    pin d m (p ≫ w) = pin d (m ≫ (d.adjoint w ▷ W)) p := by
  unfold pin
  rw [d.adjoint_comp, comp_whiskerRight]
  simp only [Category.assoc]

/-- **Pinning is carried by conjugation with unitaries** of the code leg and of `W`. -/
theorem pin_conj {K K' W W' : Q} (u : W ≅ W') (v : K ≅ K') (hv : d.adjoint v.hom = v.inv)
    (m : W ⟶ K ⊗ W) (p : 𝟙_ Q ⟶ K) :
    pin d (u.inv ≫ m ≫ (v.hom ⊗ₘ u.hom)) (p ≫ v.hom) = u.inv ≫ pin d m p ≫ u.hom := by
  rw [pin_comp_point, hv]
  unfold pin
  have e : (v.hom ⊗ₘ u.hom) ≫ (v.inv ▷ W') = (K ◁ u.hom) := by
    rw [tensorHom_def, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e, whisker_exchange_assoc, leftUnitor_naturality]

/-- **Pinning along a monoidal functor preserving the adjoints**: the image of a pinned map is the pin of
the image through the tensor comparison, at the image of the point through the unit comparison. -/
theorem pin_map {d' : MonoidalDagger Q'} (Φ : Q ⥤ Q') [Φ.Monoidal]
    (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
    (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
    {K W : Q} (m : W ⟶ K ⊗ W) (p : 𝟙_ Q ⟶ K) :
    Φ.map (pin d m p) =
      pin d' (Φ.map m ≫ (Functor.Monoidal.μIso Φ K W).inv) ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) := by
  unfold pin
  rw [d'.adjoint_comp, ε_unitary, ← map_adjoint]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

/-- The adjoint of a scalar multiple is the conjugate multiple of the adjoint. -/
theorem adjoint_smul_eq {X Y : Q} (c : ℂ) (f : X ⟶ Y) :
    d.adjoint (c • f) = (starRingEnd ℂ) c • d.adjoint f :=
  map_smulₛₗ _ _ _

/-- **The adjoint of a point followed by a reading is the pinned adjoint reading.** -/
theorem adjoint_point_read {K W : Q} (p : 𝟙_ Q ⟶ K) (m : K ⊗ W ⟶ W) :
    d.adjoint ((λ_ W).inv ≫ (p ▷ W) ≫ m) = pin d (d.adjoint m) p := by
  have hl : d.adjoint (λ_ W).inv = (λ_ W).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  unfold pin
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hl]
  simp only [Category.assoc]

section Pinned

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- **A reader pinned at an opened point is the pin of its reading.** -/
theorem GeneratedReading.pinned_eq_pin {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
    (O : OpenedPoints d (R.w (.letter none)) D) {y : ι}
    (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (t : Fin D) :
    R.pinned O rd t = pin d (R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom) (O.pt t) := by
  unfold GeneratedReading.pinned pin
  simp only [Category.assoc]

end Pinned

section CompPinned

variable {d} [∀ X Y : Q', FiniteDimensional ℂ (X ⟶ Y)]

/-- **A reader of a reading followed by a dagger tensor functor, pinned at the image points, is the image of
the pin of the reader**: no finiteness of the arrows of the source is needed. -/
theorem GeneratedReading.pinned_comp_pin {d' : MonoidalDagger Q'} {ι : Type} {F : Alphabet (Option ι)}
    (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
    (h : DaggerTensorFunctor d d' Φ)
    (faithful : ∀ {X Y : Word (Option ι)} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)
    {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {y : ι}
    (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (t : Fin D) :
    (R.comp Φ h.map_adjoint h.μ_unitary h.ε_unitary faithful).pinned (O.map Φ h) rd t =
      Φ.map (pin d (R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom) (O.pt t)) := by
  have hm : (R.comp Φ h.map_adjoint h.μ_unitary h.ε_unitary faithful).G rd ≫
      ((R.comp Φ h.map_adjoint h.μ_unitary h.ε_unitary faithful).e (.letter none) (.letter (some y))).hom =
      Φ.map (R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom) ≫
        (Functor.Monoidal.μIso Φ (R.w (.letter none)) (R.w (.letter (some y)))).inv := by
    rw [Functor.map_comp, Category.assoc]
    rfl
  exact (GeneratedReading.pinned_eq_pin d' (R.comp Φ h.map_adjoint h.μ_unitary h.ε_unitary faithful)
    (O.map Φ h) rd t).trans ((congrArg (fun m => pin d' m ((O.map Φ h).pt t)) hm).trans
      (pin_map d Φ h.map_adjoint h.ε_unitary _ _).symm)

end CompPinned

end SymPlGH.Evaluation.Symmetric
