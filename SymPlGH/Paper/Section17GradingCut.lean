module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXAddPass
public import SymPlGH.Evaluation.Symmetric.ReadingFibreSupport

/-!
# Lemma 17.15(a) in the coordinates and along a dagger tensor functor

Lemma 17.15(a): `√|Γ| cp*` is a coisometry from the part of grades `γ, γ'` of two wires onto the part of grade
`γ + γ'` of one, in the form `|Γ| ((π_γ ⊗ π_γ') μ)* ((π_γ ⊗ π_γ') μ) = π_{γ+γ'}` for the product `μ` of the strand
and the scaled grade pins `π` (`CoisometryFamily`).

* `fibre_coisometry`: in the coordinates of a regular fibre over pointed labels the relation reads
  `π_{γ+γ'}(l, l') = N · X Xᴴ` for the coordinates `X` of `(π_γ ⊗ π_γ') μ` between `l` and `l'`;
  `fibre_tensor_mulVec`: on the vector of a pair `ξ ⊗ ζ` joined at an intermediate label `b`, `X` is the product of
  `π_γ ξ` and `π_γ' ζ`.
* `fibre_coisometry_span`: **every vector in the range of `π_{γ+γ'}` at `(l, l')` is a combination of products
  `μ(π_γ ξ ⊗ π_γ' ζ)` of coordinate vectors joined at the intermediate labels**: the product of the parts of grades
  `γ` and `γ'` is onto the part of grade `γ + γ'`, summed over the intermediate face labels;
  `fibre_coisometry_span_support`: when the part of grade `γ` joins `l` only to `σ l`, at the one intermediate label
  `σ l`.
* `comp_coisometry`, `comp_fibre_coisometry_span`: the relation and its coordinate form hold along a reading followed
  by a dagger tensor functor (such as the functor to the pointed cut category of a selected orbit) for the images of
  the scaled pins, when the relation holds in the source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix

universe u v

/-! ## In the coordinates of a regular fibre -/

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {A : Word L}

/-- **Lemma 17.15(a) in the coordinates**: a scaled coisometry `N (X* X) = π` of the morphism
`X = (π_a ⊗ π_b) μ` reads, between two face labels, as `π = N · X Xᴴ` for the coordinates of `X` read through the
tensor comparison. -/
theorem fibre_coisometry (m : Rd.w A ⊗ Rd.w A ⟶ Rd.w A) (pa pb pab : Rd.w A ⟶ Rd.w A) (N : ℂ)
    (hco : N • (d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab) (l l' : Lab) :
    Rd.fibreMor Pl pab l l' = N • (Rd.fibreMor Pl ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) l l' *
      (Rd.fibreMor Pl ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) l l')ᴴ) := by
  have hX : d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m) =
      d.adjoint ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) ≫ ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) := by
    rw [show d.adjoint ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) = d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ (Rd.e A A).inv by
      rw [d.adjoint_comp, Rd.e_unitary]]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hco, hX, Rd.fibreMor_smul, Rd.fibreMor_comp, Rd.fibreMor_adjoint]

/-- **The coordinates of `(π_a ⊗ π_b) μ` on a pair joined at a label** are the product of the graded parts. -/
theorem fibre_tensor_mulVec (m : Rd.w A ⊗ Rd.w A ⟶ Rd.w A) (pa pb : Rd.w A ⟶ Rd.w A) (l l' b : Lab)
    (x : Pl.Idx l (Rd.w A ⊗ Pl.obj b) → ℂ) (y : Pl.Idx b (Rd.w A ⊗ Pl.obj l') → ℂ) :
    Rd.fibreMor Pl ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) l l' *ᵥ (Rd.fibreJ Pl A A l l' *ᵥ relTensorVec b x y) =
      Rd.fibreMor Pl ((Rd.e A A).hom ≫ m) l l' *ᵥ
        (Rd.fibreJ Pl A A l l' *ᵥ relTensorVec b (Rd.fibreMor Pl pa l b *ᵥ x) (Rd.fibreMor Pl pb b l' *ᵥ y)) := by
  have e : (Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m =
      ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ (Rd.e A A).inv) ≫ ((Rd.e A A).hom ≫ m) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [e, Rd.fibreMor_comp, ← Matrix.mulVec_mulVec, Rd.fibreJ_natural_mor]

/-- A point vector of a pair of coordinates joined at a label is the joined pair of point vectors. -/
theorem single_eq_relTensorVec {l l' : Lab} (b : Lab) (i : Pl.Idx l (Rd.w A ⊗ Pl.obj b))
    (j : Pl.Idx b (Rd.w A ⊗ Pl.obj l')) :
    (Pi.single (⟨b, (i, j)⟩ : Σ b : Lab, Pl.Idx l (Rd.w A ⊗ Pl.obj b) × Pl.Idx b (Rd.w A ⊗ Pl.obj l')) (1 : ℂ)) =
      relTensorVec (I₁ := fun k => Pl.Idx l (Rd.w A ⊗ Pl.obj k)) (I₂ := fun k => Pl.Idx k (Rd.w A ⊗ Pl.obj l')) b
        (Pi.single i 1) (Pi.single j 1) := by
  funext ⟨b', i', j'⟩
  by_cases h : b' = b
  · subst h
    simp only [relTensorVec, ↓reduceDIte]
    by_cases hi : i' = i
    · by_cases hj : j' = j
      · subst hi hj
        simp
      · simp [Pi.single_apply, hj]
    · simp [Pi.single_apply, hi]
  · simp only [relTensorVec, h, ↓reduceDIte]
    have h' : ¬ (⟨b', (i', j')⟩ : Σ b : Lab, Pl.Idx l (Rd.w A ⊗ Pl.obj b) × Pl.Idx b (Rd.w A ⊗ Pl.obj l')) =
        ⟨b, (i, j)⟩ := fun e => h (Sigma.mk.inj_iff.mp e).1
    rw [Pi.single_apply]
    simp only [h', ↓reduceIte]

/-- **The product of the parts of two grades is onto the part of their sum, summed over the intermediate labels**
(Lemma 17.15(a) in the coordinates): every vector in the range of `π_{a+b}` between `l` and `l'` is a combination of
the products `μ(π_a ξ ⊗ π_b ζ)` of point vectors `ξ` between `l` and `k`, `ζ` between `k` and `l'`, over the
intermediate labels `k`. -/
theorem fibre_coisometry_span (m : Rd.w A ⊗ Rd.w A ⟶ Rd.w A) (pa pb pab : Rd.w A ⟶ Rd.w A) (N : ℂ)
    (hco : N • (d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab) (l l' : Lab)
    (v : Pl.Idx l (Rd.w A ⊗ Pl.obj l') → ℂ) :
    ∃ c : (Σ k : Lab, Pl.Idx l (Rd.w A ⊗ Pl.obj k) × Pl.Idx k (Rd.w A ⊗ Pl.obj l')) → ℂ,
      Rd.fibreMor Pl pab l l' *ᵥ v = ∑ x, c x • (Rd.fibreMor Pl ((Rd.e A A).hom ≫ m) l l' *ᵥ
        (Rd.fibreJ Pl A A l l' *ᵥ relTensorVec x.1 (Rd.fibreMor Pl pa l x.1 *ᵥ Pi.single x.2.1 1)
          (Rd.fibreMor Pl pb x.1 l' *ᵥ Pi.single x.2.2 1))) := by
  set X := Rd.fibreMor Pl ((Rd.e A A).hom ≫ (pa ⊗ₘ pb) ≫ m) l l'
  set u := (Rd.fibreJ Pl A A l l')ᴴ *ᵥ (N • (Xᴴ *ᵥ v)) with hu
  refine ⟨u, ?_⟩
  have hw : N • (Xᴴ *ᵥ v) = Rd.fibreJ Pl A A l l' *ᵥ u := by
    rw [hu, Matrix.mulVec_mulVec, (Rd.fibreJ_unitary Pl A A l l').2, Matrix.one_mulVec]
  have hu' : u = ∑ x, u x • Pi.single x (1 : ℂ) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [fibre_coisometry Rd Pl m pa pb pab N hco l l', Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hw]
  conv_lhs => rw [hu']
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨k, i, j⟩ := x
  rw [single_eq_relTensorVec Rd Pl k i j, fibre_tensor_mulVec Rd Pl m pa pb l l' k]

/-- **The product of the parts of two grades is onto the part of their sum at one intermediate label** (Lemma
17.15(a) in the coordinates, the plain case): when the part of grade `a` joins a label `l` only to `σ l`, every vector
in the range of `π_{a+b}` between `l` and `l'` is a combination of the products `μ(π_a ξ ⊗ π_b ζ)` of point vectors `ξ`
between `l` and `σ l` and `ζ` between `σ l` and `l'`. -/
theorem fibre_coisometry_span_support (m : Rd.w A ⊗ Rd.w A ⟶ Rd.w A) (pa pb pab : Rd.w A ⟶ Rd.w A) (N : ℂ)
    (hco : N • (d.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab) {σ : Lab → Lab} (hσ : Pl.LabelSupport pa σ)
    (l l' : Lab) (v : Pl.Idx l (Rd.w A ⊗ Pl.obj l') → ℂ) :
    ∃ c : Pl.Idx l (Rd.w A ⊗ Pl.obj (σ l)) × Pl.Idx (σ l) (Rd.w A ⊗ Pl.obj l') → ℂ,
      Rd.fibreMor Pl pab l l' *ᵥ v = ∑ x, c x • (Rd.fibreMor Pl ((Rd.e A A).hom ≫ m) l l' *ᵥ
        (Rd.fibreJ Pl A A l l' *ᵥ relTensorVec (σ l) (Rd.fibreMor Pl pa l (σ l) *ᵥ Pi.single x.1 1)
          (Rd.fibreMor Pl pb (σ l) l' *ᵥ Pi.single x.2 1))) := by
  obtain ⟨c, hc⟩ := fibre_coisometry_span Rd Pl m pa pb pab N hco l l' v
  refine ⟨fun x => c ⟨σ l, x⟩, ?_⟩
  rw [hc, Fintype.sum_sigma, Finset.sum_eq_single (σ l)]
  · intro k _ hk
    dsimp only
    rw [Rd.fibreMor_eq_zero_of_support Pl hσ hk]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : relTensorVec (I₁ := fun k => Pl.Idx l (Rd.w A ⊗ Pl.obj k))
        (I₂ := fun k => Pl.Idx k (Rd.w A ⊗ Pl.obj l')) k
        ((0 : Matrix (Pl.Idx l (Rd.w A ⊗ Pl.obj k)) (Pl.Idx l (Rd.w A ⊗ Pl.obj k)) ℂ) *ᵥ Pi.single x.1 1)
        (Rd.fibreMor Pl pb k l' *ᵥ Pi.single x.2 1) = 0 := by
      funext y
      simp only [relTensorVec, Matrix.zero_mulVec, Pi.zero_apply, zero_mul]
      split_ifs <;> rfl
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Fibre

/-! ## Along a reading followed by a dagger tensor functor -/

section Comp

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **A family of endomorphisms of the strand is a scaled coisometry for its product** (the relation of Lemma
17.15(a)): `k ((x_a ⊗ x_b) μ)* ((x_a ⊗ x_b) μ) = x_{ab}`. -/
def CoisometryFamily {Qr : Type*} {_ : Category Qr} {_ : Preadditive Qr} {_ : Linear ℂ Qr}
    {_ : MonoidalCategory Qr} [MonoidalPreadditive Qr] [MonoidalLinear ℂ Qr] {dr : MonoidalDagger Qr}
    (Rr : GeneratedReading dr (statePalette P words)) {D : ℕ}
    (x : Fin D → (Rr.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      Rr.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (k : ℂ) (mulIdx : Fin D → Fin D → Fin D) : Prop :=
  ∀ a b, k • (dr.adjoint ((x a ⊗ₘ x b) ≫ mulReadA P words Rr) ≫ ((x a ⊗ₘ x b) ≫ mulReadA P words Rr)) =
    x (mulIdx a b)

universe u' v'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
  {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} (R : GeneratedReading d (statePalette P words))
  (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y),
    Φ.map (R.G f) = 0 → R.G f = 0)

/-- **The product of the strand along a reading followed by a functor** is the image of the product, read through the
tensor comparison. -/
theorem comp_mulReadA :
    mulReadA P words (R.comp Φ map_adjoint μ_unitary ε_unitary faithful) =
      Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (mulReadA P words R) := by
  change ((Functor.Monoidal.μIso Φ _ _).hom ≫
      Φ.map (R.e (Word.letter (some CompiledLetter.even : PLetter L.period))
        (Word.letter (some CompiledLetter.even : PLetter L.period))).inv) ≫
    Φ.map (R.G (stateMulA P words)) = _
  rw [Category.assoc, ← Φ.map_comp, Functor.Monoidal.μIso_hom]
  rfl

/-- **Lemma 17.15(a) along a reading followed by a dagger tensor functor**: the images of the scaled pins are a
scaled coisometry for the product of the strand read along the functor when the scaled pins are one in the source. -/
theorem comp_coisometry {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (c k : ℂ)
    {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) :
    CoisometryFamily P words (R.comp Φ map_adjoint μ_unitary ε_unitary faithful)
      (fun t => Φ.map (c • statePinA P words R O t)) k mulIdx := fun a b =>
  coisometry_map Φ ⟨map_adjoint, μ_unitary, ε_unitary⟩ (mulReadA P words R) _ _ _ k (hco a b) _
    (comp_mulReadA P words R Φ map_adjoint μ_unitary ε_unitary faithful)

variable [∀ X Y : Q', FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d' Lab)

/-- **Lemma 17.15(a) in the coordinates along a reading followed by a dagger tensor functor, the plain case**: when
the image of the scaled pin of `a` joins a label `l` only to `σ l`, every vector in the range of the image of the
scaled pin of `a + b` between `l` and `l'` is a combination of the products `μ(π_a ξ ⊗ π_b ζ)` of point vectors `ξ`
between `l` and `σ l` and `ζ` between `σ l` and `l'`. -/
theorem comp_fibre_coisometry_span {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (c k : ℂ)
    {mulIdx : Fin D → Fin D → Fin D}
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k mulIdx) (a b : Fin D)
    {σ : Lab → Lab} (hσ : Pl.LabelSupport (Φ.map (c • statePinA P words R O a)) σ) (l l' : Lab)
    (v : Pl.Idx l ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).w
      (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l') → ℂ) :
    ∃ cf : Pl.Idx l ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).w
        (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj (σ l)) ×
      Pl.Idx (σ l) ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).w
        (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj l') → ℂ,
      (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).fibreMor Pl
          (Φ.map (c • statePinA P words R O (mulIdx a b))) l l' *ᵥ v =
        ∑ x, cf x • ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).fibreMor Pl
          (((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e _ _).hom ≫
            mulReadA P words (R.comp Φ map_adjoint μ_unitary ε_unitary faithful)) l l' *ᵥ
          ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).fibreJ Pl _ _ l l' *ᵥ
            relTensorVec (σ l) ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).fibreMor Pl
                (Φ.map (c • statePinA P words R O a)) l (σ l) *ᵥ Pi.single x.1 1)
              ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).fibreMor Pl
                (Φ.map (c • statePinA P words R O b)) (σ l) l' *ᵥ Pi.single x.2 1))) :=
  fibre_coisometry_span_support (R.comp Φ map_adjoint μ_unitary ε_unitary faithful) Pl _ _ _ _ k
    (comp_coisometry P words R Φ map_adjoint μ_unitary ε_unitary faithful O c k hco a b) hσ l l' v

end Comp

end SymPlGH.Paper.Section17
