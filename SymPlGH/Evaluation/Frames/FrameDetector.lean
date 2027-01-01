module

public import SymPlGH.Evaluation.Frames.FrameCat
public import SymPlGH.Evaluation.Frames.PassageBraid
public import SymPlGH.Decision.Spaces.Pair.RangeDetector
public import SymPlGH.Decision.Spaces.Pair.EnvelopeDetector
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# The detector of the frame category

See Section 43 (the concrete category over the pointed regular frame, with the
passage of the code), decision Section 44 (detectors and their natural category) and
Section 17 (the braiding of the generated maps by the passage of the code).

The openings `1 ⊗ f` of the generated maps `f` of the base are maps of the frame category
(`FrameCat.oldHom`); a map is *old with matrix `M`* when it is the opening of the generated map `M`
(`FrameCat.IsOld`). Old maps are closed under composition, tensor products, whiskerings and adjoints,
and the coherence maps of the frame category are the openings of the coherence matrices of the words
(`IsOld.comp`, `IsOld.tensor`, `isOld_associator_hom`, …). An equation between old maps is therefore
an equation between their matrices (`IsOld.eq`).

The crossing of a word `S` with every word, opened, is a detector of the frame category
(`FrameCat.wordDetector`): its laws are the hexagon, the unit law and the unitarity of the passage of
the code. Every opening of a generated map satisfies the naturality equation for it (`wordDetector_natural`), and the
opening of a generated endomorphism of `S` commutes with its passages (`wordDetector_pass_comm`), by
the naturality of the passage of the code in its two variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
  SymPlGH.CopyPartition SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Permutations

/-- **The crossing with a product, solved from the forward hexagon.** -/
theorem hexagon_solve {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (c : Matrix ((J × K) × I) (I × (J × K)) ℂ)
    (cJ : Matrix (J × I) (I × J) ℂ) (cK : Matrix (K × I) (I × K) ℂ)
    (hex : ofEquiv (Equiv.prodAssoc J K I) ⬝ c ⬝ ofEquiv (Equiv.prodAssoc I J K) =
      ((1 : Matrix J J ℂ) ⊗ₖ cK) ⬝ ofEquiv (Equiv.prodAssoc J I K) ⬝ (cJ ⊗ₖ (1 : Matrix K K ℂ))) :
    c = ((((ofEquiv (Equiv.prodAssoc J K I).symm ⬝ ((1 : Matrix J J ℂ) ⊗ₖ cK)) ⬝
      ofEquiv (Equiv.prodAssoc J I K)) ⬝ (cJ ⊗ₖ (1 : Matrix K K ℂ))) ⬝
        ofEquiv (Equiv.prodAssoc I J K).symm) := by
  rw [← ofEquiv_adj, ← ofEquiv_adj]
  calc c = ((ofEquiv (Equiv.prodAssoc J K I))ᴴ ⬝ ofEquiv (Equiv.prodAssoc J K I)) ⬝ c ⬝
        (ofEquiv (Equiv.prodAssoc I J K) ⬝ (ofEquiv (Equiv.prodAssoc I J K))ᴴ) := by
        rw [ofEquiv_adj_mul, mul_ofEquiv_adj, Matrix.one_mul, Matrix.mul_one]
    _ = (ofEquiv (Equiv.prodAssoc J K I))ᴴ ⬝
        (ofEquiv (Equiv.prodAssoc J K I) ⬝ c ⬝ ofEquiv (Equiv.prodAssoc I J K)) ⬝
          (ofEquiv (Equiv.prodAssoc I J K))ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hex]; simp only [Matrix.mul_assoc]

end Permutations

namespace CodeOpeningCoordinates.CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) (m : ℕ)
  (hD : D.IsLinear)

local notation "FC[" T "]" => B.frameCarrier D m T hD
local notation "FB" => B.frameBims D m hD

/-- **The opened tensor of two openings is the opening of their Kronecker product.** -/
theorem frameBims_tensorMap_opened {V W V' W' : Word Unit} {f : Word.Mat F₁.dim V W}
    {g : Word.Mat F₁.dim V' W'} (hf : f ∈ F₁.homSpan V W) (hg : g ∈ F₁.homSpan V' W') :
    (FB).tensorMap (B.frameOpened D m hD f (B.framePass_natRight D m hD hf))
        (B.frameOpened D m hD g (B.framePass_natRight D m hD hg)) =
      B.frameOpened D m hD (f ⊗ₖ g) (B.framePass_natRight D m hD (F₁.tensor_mem hf hg)) := by
  have h := OpenedCarrierData.tensorIso_natural (D₁ := FC[V]) (D₂ := FC[V']) (D₁' := FC[W])
    (D₂' := FC[W'])
    (B.framePass D m (.tensor V V')) (B.framePass_tensor D m V V')
    (B.framePass_passMul D m (.tensor V V')) (B.framePass_passes D m (.tensor V V'))
    (B.framePass D m (.tensor W W')) (B.framePass_tensor D m W W')
    (B.framePass_passMul D m (.tensor W W')) (B.framePass_passes D m (.tensor W W'))
    (B.framePass_natRight D m hD hf) (B.framePass_natRight D m hD hg)
    (B.framePass_natRight D m hD (F₁.tensor_mem hf hg))
  unfold Frames.WordBims.tensorMap
  exact (Iso.inv_comp_eq _).mpr h.symm

end CodeOpeningCoordinates.CopyCoordinates

namespace FrameCat

variable {U : FrameCat.Input}

local notation "I[" w "]" => Word.Index U.F₁.dim w

/-! ### Old maps -/

/-- **A map of the frame category is old with matrix `M`** when `M` is a generated map of the base and
the map is its opening `1 ⊗ M`. -/
def IsOld {X Y : FrameCat U} (h : X ⟶ Y) (M : Word.Mat U.F₁.dim (word X) (word Y)) : Prop :=
  M ∈ U.F₁.homSpan (word X) (word Y) ∧
    U.B.frameMat U.D U.m U.hD h.hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M

/-- The morphism `oldHom hf` realizes the old morphism `f`. -/
theorem isOld_oldHom {V W : Word Unit} {f : Word.Mat U.F₁.dim V W} (hf : f ∈ U.F₁.homSpan V W) :
    IsOld (oldHom hf) f := ⟨hf, rfl⟩

/-- A morphism realizing an old map `M` is the morphism built from `M`. -/
theorem IsOld.hom_eq {X Y : FrameCat U} {h : X ⟶ Y} {M : Word.Mat U.F₁.dim (word X) (word Y)}
    (hh : IsOld h M) : h = oldHom (U := U) hh.1 := by
  apply WideSubcategory.hom_ext
  apply BimCat.mat_injective
  exact hh.2

/-- **Old maps with equal matrices are equal.** -/
theorem IsOld.eq {X Y : FrameCat U} {h h' : X ⟶ Y} {M M' : Word.Mat U.F₁.dim (word X) (word Y)}
    (hh : IsOld h M) (hh' : IsOld h' M') (e : M = M') : h = h' := by
  apply WideSubcategory.hom_ext
  apply BimCat.mat_injective
  exact hh.2.trans (by rw [e]; exact hh'.2.symm)

/-- Realizing an old morphism is invariant under equality of the old morphism. -/
theorem IsOld.congr {X Y : FrameCat U} {h : X ⟶ Y} {M M' : Word.Mat U.F₁.dim (word X) (word Y)}
    (hh : IsOld h M) (e : M = M') : IsOld h M' := by
  subst e; exact hh

/-- Identities realize identity matrices. -/
theorem isOld_id (X : FrameCat U) : IsOld (𝟙 X) (1 : Word.Mat U.F₁.dim (word X) (word X)) :=
  ⟨U.F₁.one_mem _, by
    change BimCat.mat (𝟙 (U.bims.obj (word X))) = _
    rw [BimCat.mat_id]
    exact one_kronecker_one.symm⟩

/-- Composites realize products of the realized matrices. -/
theorem IsOld.comp {X Y Z : FrameCat U} {h : X ⟶ Y} {h' : Y ⟶ Z}
    {M : Word.Mat U.F₁.dim (word X) (word Y)} {M' : Word.Mat U.F₁.dim (word Y) (word Z)}
    (hh : IsOld h M) (hh' : IsOld h' M') : IsOld (h ≫ h') (M' ⬝ M) := by
  refine ⟨U.F₁.comp_mem hh.1 hh'.1, ?_⟩
  have e : U.B.frameMat U.D U.m U.hD (h ≫ h').hom =
      U.B.frameMat U.D U.m U.hD h'.hom ⬝ U.B.frameMat U.D U.m U.hD h.hom := BimCat.mat_comp _ _
  rw [e, hh.2, hh'.2, ← mul_kronecker_mul, Matrix.one_mul]

/-- Adjoints realize conjugate transposes. -/
theorem IsOld.adjoint {X Y : FrameCat U} {h : X ⟶ Y} {M : Word.Mat U.F₁.dim (word X) (word Y)}
    (hh : IsOld h M) : IsOld ((dagger U).adjoint h) Mᴴ := by
  refine ⟨U.F₁.adjoint_mem hh.1, ?_⟩
  have e : U.B.frameMat U.D U.m U.hD ((dagger U).adjoint h).hom =
      (U.B.frameMat U.D U.m U.hD h.hom)ᴴ := BimCat.mat_adj _
  rw [e, hh.2, conjTranspose_kronecker, conjTranspose_one]

/-- Tensor products realize Kronecker products. -/
theorem IsOld.tensor {X Y X' Y' : FrameCat U} {h : X ⟶ Y} {h' : X' ⟶ Y'}
    {M : Word.Mat U.F₁.dim (word X) (word Y)} {M' : Word.Mat U.F₁.dim (word X') (word Y')}
    (hh : IsOld h M) (hh' : IsOld h' M') : IsOld (h ⊗ₘ h') (M ⊗ₖ M') := by
  refine ⟨U.F₁.tensor_mem hh.1 hh'.1, ?_⟩
  have e1 : h.hom = U.B.frameOpened U.D U.m U.hD M (U.B.framePass_natRight U.D U.m U.hD hh.1) :=
    BimCat.mat_injective hh.2
  have e2 : h'.hom = U.B.frameOpened U.D U.m U.hD M' (U.B.framePass_natRight U.D U.m U.hD hh'.1) :=
    BimCat.mat_injective hh'.2
  change U.B.frameMat U.D U.m U.hD (U.bims.tensorMap h.hom h'.hom) = _
  rw [e1, e2, U.B.frameBims_tensorMap_opened U.D U.m U.hD hh.1 hh'.1]
  rfl

/-- A right whiskering `h ▷ Z` realizes `M ⊗ₖ 1`. -/
theorem IsOld.whiskerRight {X Y : FrameCat U} {h : X ⟶ Y} {M : Word.Mat U.F₁.dim (word X) (word Y)}
    (hh : IsOld h M) (Z : FrameCat U) :
    IsOld (h ▷ Z) (M ⊗ₖ (1 : Word.Mat U.F₁.dim (word Z) (word Z))) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact hh.tensor (isOld_id Z)

/-- A left whiskering `Z ◁ h` realizes `1 ⊗ₖ M`. -/
theorem IsOld.whiskerLeft (Z : FrameCat U) {X Y : FrameCat U} {h : X ⟶ Y}
    {M : Word.Mat U.F₁.dim (word X) (word Y)} (hh : IsOld h M) :
    IsOld (Z ◁ h) ((1 : Word.Mat U.F₁.dim (word Z) (word Z)) ⊗ₖ M) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact (isOld_id Z).tensor hh

/-! ### The coherence maps are old -/

/-- The associator realizes the associativity reindexing matrix. -/
theorem isOld_associator_hom (X Y Z : FrameCat U) :
    IsOld (α_ X Y Z).hom (ofEquiv (Equiv.prodAssoc I[word X] I[word Y] I[word Z])) := by
  refine ⟨U.F₁.read_mem (.assoc (word X) (word Y) (word Z)), ?_⟩
  change BimCat.mat (U.bims.assocIso (word X) (word Y) (word Z)).hom = _
  rw [U.B.frameBims_assoc U.D U.m U.hD]
  exact congrArg (fun M : Matrix (I[word X] × (I[word Y] × I[word Z])) ((I[word X] × I[word Y]) × I[word Z]) ℂ =>
    (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M) CodeOpeningCoordinates.assocMat_adj_eq

/-- The inverse associator realizes the inverse associativity reindexing matrix. -/
theorem isOld_associator_inv (X Y Z : FrameCat U) :
    IsOld (α_ X Y Z).inv (ofEquiv (Equiv.prodAssoc I[word X] I[word Y] I[word Z]).symm) := by
  rw [← (dagger U).adjoint_associator, ← ofEquiv_adj]
  exact (isOld_associator_hom X Y Z).adjoint

/-- The left unitor realizes the left unit reindexing matrix. -/
theorem isOld_leftUnitor_hom (X : FrameCat U) :
    IsOld (λ_ X).hom (ofEquiv (Equiv.uniqueProd I[word X] Unit)) := by
  refine ⟨U.F₁.read_mem (.unitL (word X)), ?_⟩
  change BimCat.mat (U.bims.leftUnitorIso (word X)).hom = _
  rw [U.B.frameBims_leftUnitor U.D U.m U.hD]
  exact congrArg (fun M : Matrix I[word X] (Unit × I[word X]) ℂ =>
    (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M) CodeOpeningCoordinates.leftUnitorMat_eq

/-- The inverse left unitor realizes the inverse left unit reindexing matrix. -/
theorem isOld_leftUnitor_inv (X : FrameCat U) :
    IsOld (λ_ X).inv (ofEquiv (Equiv.uniqueProd I[word X] Unit).symm) := by
  rw [← (dagger U).adjoint_leftUnitor, ← ofEquiv_adj]
  exact (isOld_leftUnitor_hom X).adjoint

/-- The right unitor realizes the right unit reindexing matrix. -/
theorem isOld_rightUnitor_hom (X : FrameCat U) :
    IsOld (ρ_ X).hom (ofEquiv (Equiv.prodUnique I[word X] Unit)) := by
  refine ⟨U.F₁.read_mem (.unitR (word X)), ?_⟩
  change BimCat.mat (U.bims.rightUnitorIso (word X)).hom = _
  rw [U.B.frameBims_rightUnitor U.D U.m U.hD]
  exact congrArg (fun M : Matrix I[word X] (I[word X] × Unit) ℂ =>
    (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M) CodeOpeningCoordinates.rightUnitorMat_eq

/-- The inverse right unitor realizes the inverse right unit reindexing matrix. -/
theorem isOld_rightUnitor_inv (X : FrameCat U) :
    IsOld (ρ_ X).inv (ofEquiv (Equiv.prodUnique I[word X] Unit).symm) := by
  rw [← (dagger U).adjoint_rightUnitor, ← ofEquiv_adj]
  exact (isOld_rightUnitor_hom X).adjoint

/-! ### The detector of a word -/

/-- The crossing of a word with an object, opened. -/
def wordPass (S : Word Unit) (T : FrameCat U) : ofWord U S ⊗ T ⟶ T ⊗ ofWord U S :=
  oldHom (U.Φ.passage.mem S (word T))

/-- The passage of a word `S` through an object realizes the old passage matrix of `S` through the
    object's word. -/
theorem isOld_wordPass (S : Word Unit) (T : FrameCat U) :
    IsOld (wordPass S T) (U.Φ.passage.c S (word T)) :=
  isOld_oldHom _

theorem c_empty_eq (S : Word Unit) :
    U.Φ.passage.c S .empty =
      ofEquiv (Equiv.uniqueProd I[S] Unit).symm ⬝ ofEquiv (Equiv.prodUnique I[S] Unit) := by
  rw [ofEquiv_trans]
  ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
  rw [Passage.c_empty_right U.Φ.passage S a b, ofEquiv_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

variable (U) in
/-- **The crossing of a word with every object is a detector of the frame category** (Sections 44 and 43): the opened
crossing, cabled by the hexagon, trivial on the empty word, unitary. -/
def wordDetector (S : Word Unit) : DetectorPassage (dagger U) where
  obj := ofWord U S
  pass := wordPass S
  tensor T T' := (isOld_wordPass S (T ⊗ T')).eq
    ((isOld_associator_inv (ofWord U S) T T').comp (((isOld_wordPass S T).whiskerRight T').comp
      ((isOld_associator_hom T (ofWord U S) T').comp (((isOld_wordPass S T').whiskerLeft T).comp
        (isOld_associator_inv T T' (ofWord U S))))))
    (hexagon_solve _ _ _ (U.Φ.passage.hexagon_forward S (word T) (word T')))
  unit := (isOld_wordPass S (𝟙_ (FrameCat U))).eq
    ((isOld_rightUnitor_hom (ofWord U S)).comp (isOld_leftUnitor_inv (ofWord U S))) (c_empty_eq S)
  unitary T := (((isOld_wordPass S T).adjoint).comp (isOld_wordPass S T)).eq (isOld_id _)
    (U.Φ.passage.unitary_right S (word T))
  unitary' T := ((isOld_wordPass S T).comp ((isOld_wordPass S T).adjoint)).eq (isOld_id _)
    (U.Φ.passage.unitary_left S (word T))

/-- **Every old map satisfies the naturality equation for the detector of a word**: the passage of the code is natural
in its second variable for the generated maps. -/
theorem wordDetector_natural (S : Word Unit) {X Y : FrameCat U} {h : X ⟶ Y}
    {M : Word.Mat U.F₁.dim (word X) (word Y)} (hh : IsOld h M) : (wordDetector U S).Natural h :=
  ((hh.whiskerLeft (ofWord U S)).comp (isOld_wordPass S Y)).eq
    ((isOld_wordPass S X).comp (hh.whiskerRight (ofWord U S))) (U.Φ.passage.natural_right S hh.1)

/-- **An old endomorphism of the word commutes with its passages**: the passage of the code is natural
in its first variable for the generated maps. -/
theorem wordDetector_pass_comm (S : Word Unit) {h : (wordDetector U S).obj ⟶ (wordDetector U S).obj}
    {M : Word.Mat U.F₁.dim S S} (hh : IsOld h M) (T : FrameCat U) :
    h ▷ T ≫ (wordDetector U S).pass T = (wordDetector U S).pass T ≫ T ◁ h :=
  ((hh.whiskerRight T).comp (isOld_wordPass S T)).eq ((isOld_wordPass S T).comp (hh.whiskerLeft T))
    (U.Φ.passage.natural_left hh.1 (word T))

/-- **The double passage of the word cut by an old endomorphism**, from the passage of the code. -/
theorem wordDetector_symm (S : Word Unit) {h : (wordDetector U S).obj ⟶ (wordDetector U S).obj}
    {M : Word.Mat U.F₁.dim S S} (hh : IsOld h M)
    (hsymm : (U.Φ.passage.c S S ⬝ U.Φ.passage.c S S) ⬝ (M ⊗ₖ M) = M ⊗ₖ M) :
    (h ⊗ₘ h) ≫ (wordDetector U S).pass (wordDetector U S).obj ≫
      (wordDetector U S).pass (wordDetector U S).obj = h ⊗ₘ h :=
  ((hh.tensor hh).comp ((isOld_wordPass S (ofWord U S)).comp (isOld_wordPass S (ofWord U S)))).eq
    (hh.tensor hh) hsymm

end FrameCat

end SymPlGH.Evaluation.Frames
