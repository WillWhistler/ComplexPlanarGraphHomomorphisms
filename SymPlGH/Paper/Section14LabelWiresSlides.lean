module

public import SymPlGH.Paper.Section14LabelWiresFiveWires
public import SymPlGH.Paper.Section14StepsCrossingRightDisp
public import SymPlGH.Paper.Section14StepsClassStrings
public import SymPlGH.Paper.Section14StepsCrossingLabels
public import SymPlGH.Paper.Section14StepsCrossingSquaresAt

/-!
# Passages carried through a wire and through its dual (Lemma 14.24 (b), (c))

Let `A`, `B` be label wires passing a wire `X` by passages `f`, `g`. A passage `T` of `A` through `B` is *carried
from* `S` through `X` when `F_{BA} (S ⊗ 1) = (1 ⊗ T) F_{AB}` (`TypedReferenceNatural` of the successive passages);
Step D of Lemma 14.24 shows that at finite type there is exactly one such `T`, the carried passage.

* `slide_iff`: the relation in the entries, `∑ S(b₁,a₁)(a,b) g_{b'b₁} f_{a'a₁} = ∑ T(b',a')(a₁,b₁) f_{a₁a} g_{b₁b}`.
* `slide_mate` (**the dual of a factor**): if `T` is carried from `S` through `X`, then `S` is carried from `T` through
  the dual `X^∨`, whose passages are the transposed arrays (the mates): the dual of a factor gives the inverse.
* `isClassPassage_of_label`: a realisable passage between label wires of the square classes through the left colour
  wire lies in `𝒱`.
* `carried_mem`: the carried passage of an element of `𝒱` through a wire passed realisably lies in `𝒱`.
* `bijOn_of_injOn`: an injective map of a finite set into itself is a permutation of it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresSlides

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
open scoped Kronecker

section Generic

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

/-- **`T` is carried from `S` through the wire**: `F_{BA} (S ⊗ 1) = (1 ⊗ T) F_{AB}` for the successive passages of
`f` and `g`. -/
def Slide (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) (S T : Matrix (B × A) (A × B) ℂ) : Prop :=
  TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T

theorem slideSuccessive_apply {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (F : Matrix (X × A') (A' × X) ℂ) (G : Matrix (X × B') (B' × X) ℂ) (x₁ : X) (a₁ a₂ : A') (b₁ b₂ : B') (x₂ : X) :
    successiveCablePassage F G (x₁, (a₁, b₁)) ((a₂, b₂), x₂) = (passageBlock F a₁ a₂ * passageBlock G b₁ b₂) x₁ x₂ :=
  rfl

theorem slide_left_apply (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) (S : Matrix (B × A) (A × B) ℂ)
    (x' : X) (b' : B) (a' : A) (a : A) (b : B) (x : X) :
    (successiveCablePassage g f * (S ⊗ₖ (1 : Matrix X X ℂ))) (x', (b', a')) ((a, b), x) =
      ∑ b₁, ∑ a₁, S (b₁, a₁) (a, b) * (passageBlock g b' b₁ * passageBlock f a' a₁) x' x := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, slideSuccessive_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem slide_right_apply (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ) (T : Matrix (B × A) (A × B) ℂ)
    (x' : X) (b' : B) (a' : A) (a : A) (b : B) (x : X) :
    (((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage f g) (x', (b', a')) ((a, b), x) =
      ∑ a₁, ∑ b₁, T (b', a') (a₁, b₁) * (passageBlock f a₁ a * passageBlock g b₁ b) x' x := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, slideSuccessive_apply]

theorem inverse_left_apply (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (T : Matrix (B × A) (A × B) ℂ) (x : X) (a : A) (b : B) (b' : B) (a' : A) (x' : X) :
    (((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f) (x, (a, b)) ((b', a'), x') =
      ∑ b₁, ∑ a₁, star (T (b₁, a₁) (a, b)) * (passageBlock g b₁ b' * passageBlock f a₁ a') x x' := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, slideSuccessive_apply, Matrix.conjTranspose_apply]

theorem inverse_right_apply (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (S : Matrix (B × A) (A × B) ℂ) (x : X) (a : A) (b : B) (b' : B) (a' : A) (x' : X) :
    (successiveCablePassage f g * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ))) (x, (a, b)) ((b', a'), x') =
      ∑ a₁, ∑ b₁, (passageBlock f a a₁ * passageBlock g b b₁) x x' * star (S (b', a') (a₁, b₁)) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, slideSuccessive_apply, Matrix.conjTranspose_apply]

/-- **The relation in the entries.** -/
theorem slide_iff {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S T : Matrix (B × A) (A × B) ℂ} :
    Slide f g S T ↔ ∀ x' b' a' a b x,
      ∑ b₁, ∑ a₁, S (b₁, a₁) (a, b) * (passageBlock g b' b₁ * passageBlock f a' a₁) x' x =
        ∑ a₁, ∑ b₁, T (b', a') (a₁, b₁) * (passageBlock f a₁ a * passageBlock g b₁ b) x' x := by
  unfold Slide TypedReferenceNatural
  constructor
  · intro h x' b' a' a b x
    have e := congrFun (congrFun h (x', (b', a'))) ((a, b), x)
    rwa [slide_left_apply, slide_right_apply] at e
  · intro h
    ext ⟨x', b', a'⟩ ⟨⟨a, b⟩, x⟩
    rw [slide_left_apply, slide_right_apply]
    exact h x' b' a' a b x

/-- **The relation for the inverses**: `(1 ⊗ T^*) F_{BA} = F_{AB} (S^* ⊗ 1)`. -/
theorem slide_inverse {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S T : Matrix (B × A) (A × B) ℂ}
    (h : Slide f g S T) (hT : Tᴴ * T = 1) (hS : S * Sᴴ = 1) :
    ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f =
      successiveCablePassage f g * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
  unfold Slide TypedReferenceNatural at h
  calc ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f
      = ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * (successiveCablePassage g f * ((S ⊗ₖ (1 : Matrix X X ℂ)) *
          (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)))) := by
        rw [← Matrix.mul_kronecker_mul, hS, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * (((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage f g) *
          (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = successiveCablePassage f g * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hT, Matrix.one_kronecker_one,
          Matrix.one_mul]

theorem star_mul_hermitian {M N : Matrix X X ℂ} (hM : Mᴴ = M) (hN : Nᴴ = N) (i j : X) :
    star ((M * N) i j) = (N * M) j i := by
  have e : (M * N)ᴴ = N * M := by rw [Matrix.conjTranspose_mul, hM, hN]
  rw [← e, Matrix.conjTranspose_apply]

/-- **The dual of a factor gives the inverse** (Lemma 14.24, Step E): if `T` is carried from `S` through `X`, with
`T` and `S` unitary and the blocks of `f` and `g` hermitian, then `S` is carried from `T` through the dual `X^∨`, whose
passages are the mates, the transposed arrays. -/
theorem slide_mate {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S T : Matrix (B × A) (A × B) ℂ}
    (h : Slide f g S T) (hT : Tᴴ * T = 1) (hS : S * Sᴴ = 1)
    (hf : ∀ a a', (passageBlock f a a')ᴴ = passageBlock f a a')
    (hg : ∀ b b', (passageBlock g b b')ᴴ = passageBlock g b b') :
    Slide (mateMat f) (mateMat g) T S := by
  have inv := slide_inverse h hT hS
  rw [slide_iff]
  intro x' b' a' a b x
  -- the entry of the relation for the inverses at `(x, (a, b))`, `((b', a'), x')`, conjugated
  have e := congrFun (congrFun inv (x', (a, b))) ((b', a'), x)
  rw [inverse_left_apply, inverse_right_apply] at e
  have e' := congrArg star e
  simp only [star_sum, star_mul', star_star] at e'
  have L : ∀ b₁ a₁, (passageBlock (mateMat g) b' b₁ * passageBlock (mateMat f) a' a₁) x' x =
      star ((passageBlock g b₁ b' * passageBlock f a₁ a') x' x) := by
    intro b₁ a₁
    rw [star_mul_hermitian (hg b₁ b') (hf a₁ a'), passageBlock_mateMat, passageBlock_mateMat, ← Matrix.transpose_mul,
      Matrix.transpose_apply]
  have Rr : ∀ a₁ b₁, (passageBlock (mateMat f) a₁ a * passageBlock (mateMat g) b₁ b) x' x =
      star ((passageBlock f a a₁ * passageBlock g b b₁) x' x) := by
    intro a₁ b₁
    rw [star_mul_hermitian (hf a a₁) (hg b b₁), passageBlock_mateMat, passageBlock_mateMat, ← Matrix.transpose_mul,
      Matrix.transpose_apply]
  simp only [L, Rr]
  rw [e']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Generic

section Class

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "read" => D.presentation.field.complexEmbedding

variable {Cl ι : Type} [Fintype Cl] [DecidableEq Cl] [Fintype ι] [DecidableEq ι]

/-- **A realisable passage between label wires lies in `𝒱`.** -/
theorem isClassPassage_of_label {V : FramedWire D Cl} {W : FramedWire D ι} {c : Matrix (ι × Cl) (Cl × ι) ℂ}
    (hc : IsLabelPassage c) (hr : RealisablePassage V W c) : StepsSquareClassWire.IsClassPassage D V W c := by
  have firstUnit (j : Cl) : ∑ i, passageBlock c j i = 1 := by
    ext x y
    simpa only [passageBlock, Matrix.sum_apply, Matrix.one_apply] using hc.units.first x j y
  have secondUnit (j : ι) : ∑ i, passageBlock (secondProbeExchange c) j i = 1 := by
    ext x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    exact hc.units.second j x y
  have secondIso : (secondProbeExchange c)ᴴ * secondProbeExchange c = 1 ∧
      secondProbeExchange c * (secondProbeExchange c)ᴴ = 1 :=
    reindexPassage_unitary (Equiv.prodComm Cl ι) (Equiv.prodComm ι Cl) c hc.iso hc.coiso
  refine ⟨hr, ⟨hc.coiso, hc.iso⟩, checkerboardBlockProjections_of_copyNatural c hc.iso hc.coiso hc.copyFirst firstUnit,
    checkerboardBlockProjections_of_copyNatural (secondProbeExchange c) secondIso.1 secondIso.2 hc.copySecond
      secondUnit, fun x => ?_, fun J => ?_⟩
  · funext ⟨u, v⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact hc.units.first u v x
  · funext ⟨u, v⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    exact hc.units.second u v J

/-- **An element of `𝒱` is a passage between label wires.** -/
theorem label_of_class {V : FramedWire D Cl} {W : FramedWire D ι} {c : Matrix (ι × Cl) (Cl × ι) ℂ}
    (hc : StepsSquareClassWire.IsClassPassage D V W c) : IsLabelPassage c := by
  refine ⟨hc.unitary.2, hc.unitary.1, (matrixPassNatural_copyProduct_iff _).mpr hc.copyLabels.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr hc.copyColours.rowProduct, ⟨fun u v b => ?_, fun u v a => ?_⟩⟩
  · have e := congrFun (hc.unitLabels b) (u, v)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    exact e
  · have e := congrFun (hc.unitColours a) (u, v)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at e
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at e
    simp only [ite_true] at e
    rw [e]

/-- **The carried passage of an element of `𝒱` lies in `𝒱`**, for a wire with neutral legs. -/
theorem carried_mem [Nonempty Cl] [Nonempty ι] {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {V : FramedWire D Cl} {W : FramedWire D ι} {Wx : FramedWire D X}
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    {f : Matrix (X × Cl) (Cl × X) ℂ} {g : Matrix (X × ι) (ι × X) ℂ} {c : Matrix (ι × Cl) (Cl × ι) ℂ}
    (hf : RealisablePassage V Wx f) (hg : RealisablePassage W Wx g)
    (bf : CheckerboardBlockProjections f) (bg : CheckerboardBlockProjections g)
    (hc : StepsSquareClassWire.IsClassPassage D V W c) (fin : CarriedFinite f g c) :
    StepsSquareClassWire.IsClassPassage D V W (carriedPassage f g c) ∧ Slide f g c (carriedPassage f g c) := by
  have lc := label_of_class D hc
  obtain ⟨lT, slide⟩ := carried_exists bf bg lc fin
  exact ⟨isClassPassage_of_label D lT
    (StepsCarriedRealisable.carried_realisable mirror edges left right hf hg hc.realisable), slide⟩

/-- **The carried passage of an element of `𝒱` lies in `𝒱`**, for a wire with charged legs. -/
theorem carried_memC [Nonempty Cl] [Nonempty ι] {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {V : FramedWire D Cl} {W : FramedWire D ι} {Wx : ChargedWire D X}
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    {f : Matrix (X × Cl) (Cl × X) ℂ} {g : Matrix (X × ι) (ι × X) ℂ} {c : Matrix (ι × Cl) (Cl × ι) ℂ}
    (hf : RealisablePassageC V.toCharged Wx f) (hg : RealisablePassageC W.toCharged Wx g)
    (bf : CheckerboardBlockProjections f) (bg : CheckerboardBlockProjections g)
    (hc : StepsSquareClassWire.IsClassPassage D V W c) (fin : CarriedFinite f g c) :
    StepsSquareClassWire.IsClassPassage D V W (carriedPassage f g c) ∧ Slide f g c (carriedPassage f g c) := by
  have lc := label_of_class D hc
  obtain ⟨lT, slide⟩ := carried_exists bf bg lc fin
  exact ⟨isClassPassage_of_label D lT (LabelWiresFiveWires.carried_realisable_charged V W Wx mirror edges left right
    conj compatible hf hg hc.realisable), slide⟩

end Class

section Perm

/-- **An injective map of a finite set into itself is a permutation of it.** -/
theorem bijOn_of_injOn {α : Type} {s : Set α} (hs : s.Finite) {σ : α → α} (maps : Set.MapsTo σ s s)
    (inj : Set.InjOn σ s) : Set.BijOn σ s s :=
  (hs.injOn_iff_bijOn_of_mapsTo maps).mp inj

end Perm

end SymPlGH.Paper.LabelWiresSlides
