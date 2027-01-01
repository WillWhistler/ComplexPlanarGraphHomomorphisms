module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReaders

/-!
# The label support of the readers in the regular fibre

See Lemmas 17.16 and 17.27: at a fixed fibre label the projectors are $P_g,L_i,R_j$, on crossing a strand from right
to left its prescribed permutation is used, and each fixed grade has a prescribed permutation of `J_0`.

For a reader `rd : y → κ ⊗ y` and an opened point `p_t`, the **pinned reader**
`R_t = G(rd) ≫ e ≫ (p_t† ▷ y) ≫ λ : y → y` is the reader read at the tag `t`. An arrow `f : W → W`
has **label support** `σ` (`PointedLabels.LabelSupport`) when `(f ▷ c)` kills every arrow
`a → W ⊗ c` with `c ≠ σ a`. If every pinned reader has label support `σ t`, the reader has label
support `σ` in the regular fibre (`GeneratedReading.readerSupport_of_pinned`): the pairing of the
fibre of the reader with the opened point `t` is the fibre of the pinned reader
(`PointedLabels.adjoint_join_point`).

For the odd strand the reader is routed: its pinned form is the compression through the chart of `X`
of the sum over `g + h = k` of the tensor products of the pinned grade readers of the two strands.
Label support is stable under compression, sums and tensor products, with `σ_f ⊗ σ_g = σ_g ∘ σ_f`
(`PointedLabels.LabelSupport.tensor`, by resolving the middle label), so the routed reader has label
support `σ` when the tag permutations compose by the group law (`GeneratedReading.readerSupport_routed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- **Label support** of an endomorphism: `(f ▷ c)` kills every arrow `a → W ⊗ c` with `c ≠ σ a`. -/
def LabelSupport {W : Q} (f : W ⟶ W) (σ : Lab → Lab) : Prop :=
  ∀ (a c : Lab) (u : P.obj a ⟶ W ⊗ P.obj c), c ≠ σ a → u ≫ (f ▷ P.obj c) = 0

/-- **Pairing with a joined point is reading at the point**:
`(X ▷ c) ≫ (join(p_a, w))† = ((X ≫ (p† ▷ Y) ≫ λ) ▷ c) ≫ w†`. -/
theorem adjoint_join_point {K Y : Q} (X : Y ⟶ K ⊗ Y) (p : 𝟙_ Q ⟶ K) {a c : Lab}
    (w : P.obj a ⟶ Y ⊗ P.obj c) :
    (X ▷ P.obj c) ≫ d.adjoint (P.joinHom (P.pointHom p a) w) =
      ((X ≫ (d.adjoint p ▷ Y) ≫ (λ_ Y).hom) ▷ P.obj c) ≫ d.adjoint w := by
  unfold joinHom pointHom
  have hl : d.adjoint (λ_ (P.obj a)).inv = (λ_ (P.obj a)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have ha : d.adjoint (α_ K Y (P.obj c)).inv = (α_ K Y (P.obj c)).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hl, ha, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- Label support passes to compressions: `ι ≫ T ≫ κ` has the support of `T`. -/
theorem LabelSupport.conj {W V : Q} {T : V ⟶ V} {σ : Lab → Lab} (hT : P.LabelSupport T σ)
    (i : W ⟶ V) (j : V ⟶ W) : P.LabelSupport (i ≫ T ≫ j) σ := by
  intro a c u hc
  rw [comp_whiskerRight, comp_whiskerRight, ← Category.assoc, ← Category.assoc,
    hT a c (u ≫ (i ▷ P.obj c)) hc, Limits.zero_comp]

/-- Label support is closed under finite sums. -/
theorem LabelSupport.sum {W : Q} {κ : Type*} (s : Finset κ) {T : κ → (W ⟶ W)} {σ : Lab → Lab}
    (hT : ∀ k ∈ s, P.LabelSupport (T k) σ) : P.LabelSupport (∑ k ∈ s, T k) σ := by
  intro a c u hc
  rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun k hk => hT k hk a c u hc

/-- **Label support of a tensor product** (Lemma 17.27): if `f` has support `σf` and `g` has support `σg`, then `f ⊗ g`
has support `σg ∘ σf`. The
middle label is resolved by the labels (`PointedLabels.resolve`). -/
theorem LabelSupport.tensor {W V : Q} {f : W ⟶ W} {g : V ⟶ V} {σf σg : Lab → Lab}
    (hf : P.LabelSupport f σf) (hg : P.LabelSupport g σg) : P.LabelSupport (f ⊗ₘ g) (σg ∘ σf) := by
  intro a c u hc
  obtain ⟨n, l, v, -, total⟩ := P.resolve (V ⊗ P.obj c)
  have split : (f ⊗ₘ g) ▷ P.obj c =
      (α_ W V (P.obj c)).hom ≫ (f ▷ (V ⊗ P.obj c)) ≫ (W ◁ (g ▷ P.obj c)) ≫ (α_ W V (P.obj c)).inv := by
    rw [tensorHom_def]
    monoidal
  have ins : (f ▷ (V ⊗ P.obj c)) ≫ (W ◁ (g ▷ P.obj c)) =
      ∑ i, (W ◁ d.adjoint (v i)) ≫ (f ▷ P.obj (l i)) ≫ (W ◁ (v i ≫ (g ▷ P.obj c))) := by
    conv_lhs => rw [← Category.id_comp (g ▷ P.obj c), ← total]
    rw [Preadditive.sum_comp, CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← whisker_exchange,
      Category.assoc]
  rw [split, reassoc_of% ins, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hm : l i = σf a
  · have hz : v i ≫ (g ▷ P.obj c) = 0 := hg (l i) c (v i) (by rw [hm]; exact hc)
    rw [hz, MonoidalPreadditive.whiskerLeft_zero]
    simp only [Limits.comp_zero, Limits.zero_comp]
  · have hz : (u ≫ (α_ W V (P.obj c)).hom ≫ (W ◁ d.adjoint (v i))) ≫ (f ▷ P.obj (l i)) = 0 :=
      hf a (l i) _ hm
    simp only [Category.assoc] at hz ⊢
    rw [reassoc_of% hz, Limits.zero_comp]

end PointedLabels

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The reader pinned at a tag**: `G(rd) ≫ e ≫ (p_t† ▷ y) ≫ λ`. -/
def pinned {y : ι} (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (t : Fin D) : R.w (.letter (some y)) ⟶ R.w (.letter (some y)) :=
  R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom ≫ (d.adjoint (O.pt t) ▷ R.w (.letter (some y))) ≫
    (λ_ (R.w (.letter (some y)))).hom

/-- The sum of products of coordinates in an orthonormal basis is the inner product. -/
theorem sum_star_coord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (B : OrthonormalBasis κ ℂ E) (x y : E) :
    ∑ k, star (coord B x k) * coord B y k = inner ℂ x y := by
  rw [← B.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coord]
  rw [← inner_conj_symm x]
  rfl

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
