module

public import SymPlGH.Evaluation.Frames.KinPhys

/-!
# The physical realization of a literal map of the code

See Lemma 13.19, for the code `K` of the first opening: a generated
literal map `M` is realized on the pair words by `ι g ι†`, with `g` the unique physical map
intertwined with `M` by the opening of words (`CopyCoordinates.physMap`). The realization is
generated, multiplicative, monoidal and compatible with adjoints, and sends the identity of a word
to the projection onto the code on every letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open WordOpening SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {T : Passage F₁} {Kin : CodeOpeningInput T}

/-- The self-passage of the code in the relabelled copy coordinates, in two-site words. -/
abbrev kinR (B : CopyCoordinates Kin) {n : ℕ} (hk : B.k = n + 2) :
    Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ :=
  (B.reindex (n + 2) hk).codeFamily.selfPorts ()

/-- The regular summand of the code in the relabelled copy coordinates. -/
abbrev kinO (B : CopyCoordinates Kin) {n : ℕ} (hk : B.k = n + 2) :
    Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ :=
  Subtype.val (physicalDistinctTupleProjection (n := n) (B.kinR hk)
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()))

/-- Intertwining by the opening of words for the code, with the point multiplicity. -/
abbrev KinIntertwines (B : CopyCoordinates Kin) {n : ℕ} (hk : B.k = n + 2) (a₀ x₀ : Fin (n + 2))
    {X Y : Word Bool}
    (M g : Matrix (Word.Index (fun _ : Bool => n + 2) Y) (Word.Index (fun _ : Bool => n + 2) X) ℂ) :
    Prop :=
  Intertwines (B.kinR hk) ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()) (B.kinMultiplicity hk a₀ x₀) M g

section Words

variable {B : CopyCoordinates Kin} {m : ℕ} {hk : B.k = m}

/-- The copy-basis inclusion of a word, in the relabelled literal coordinates. -/
abbrev kinIota (B : CopyCoordinates Kin) {m : ℕ} (hk : B.k = m) (w : Word Bool) :
    Matrix (Word.Index F₁.dim (physWord w)) (Word.Index (fun _ : Bool => m) w) ℂ :=
  (B.reindex m hk).iotaWord w

/-- The code inclusion of every word is an isometry. -/
theorem kinIota_isometry (w : Word Bool) : (B.kinIota hk w)ᴴ * B.kinIota hk w = 1 :=
  (B.reindex m hk).iotaWord_isometry w

/-- The range projection of the code inclusion of a word is the code projection of the word. -/
theorem kinIota_range (w : Word Bool) :
    B.kinIota hk w * (B.kinIota hk w)ᴴ = codeWord (Kin := Kin) w :=
  (B.reindex m hk).iotaWord_range w

/-- The code inclusion of a tensor word is the Kronecker product of the inclusions. -/
theorem kinIota_tensor (X Z : Word Bool) :
    B.kinIota hk (.tensor X Z) = B.kinIota hk X ⊗ₖ B.kinIota hk Z := rfl

end Words

/-- The hypotheses of the realization: the vacuum is the copy basis vector `e_{a₀}`, the slot `x₀`
carries a nonzero image of it, and every given generator is intertwined with a generated map. -/
structure RealizationData (B : CopyCoordinates Kin) {n : ℕ} (hk : B.k = n + 2)
    {G : Word Bool → Word Bool → Type}
    (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y) (a₀ x₀ : Fin (n + 2)) : Prop where
  point : Kin.point = (B.reindex (n + 2) hk).e a₀
  slot : physicalRegularSlotPoint (n := n) (B.kinR hk)
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ())
    (oneWireBasisPoint (fun _ => a₀)) x₀ ≠ 0
  given : ∀ {X Y : Word Bool} (g : G X Y),
    ∃ h ∈ (B.reindex (n + 2) hk).physGen X Y, B.KinIntertwines hk a₀ x₀ (t g) h

variable {B : CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y} {a₀ x₀ : Fin (n + 2)}

/-- The physical map in copy coordinates intertwined with a generated literal map. -/
def RealizationData.physCoord (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    (M : Word.Mat (fun _ => n + 2) X Y) (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    Matrix (Word.Index (fun _ : Bool => n + 2) Y) (Word.Index (fun _ : Bool => n + 2) X) ℂ :=
  Classical.choose (B.code_coordinate_rule hk t a₀ x₀ D.point D.given X Y M hM)

/-- The physical coordinates of a literal morphism lie in the generated span and are intertwined by
    the code inclusions with its physical realization. -/
theorem RealizationData.physCoord_spec (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    (M : Word.Mat (fun _ => n + 2) X Y) (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    D.physCoord M hM ∈ (B.reindex (n + 2) hk).physGen X Y ∧
      B.KinIntertwines hk a₀ x₀ M (D.physCoord M hM) :=
  Classical.choose_spec (B.code_coordinate_rule hk t a₀ x₀ D.point D.given X Y M hM)

/-- The physical coordinates of a literal morphism are the unique matrix in the generated span with
    the intertwining property. -/
theorem RealizationData.physCoord_eq (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y)
    {g : Matrix (Word.Index (fun _ : Bool => n + 2) Y) (Word.Index (fun _ : Bool => n + 2) X) ℂ}
    (hg : B.KinIntertwines hk a₀ x₀ M g) : D.physCoord M hM = g := by
  have flip := (B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()
  obtain ⟨_, _, left, _⟩ := pointMultiplicity_laws (B.kinR hk) _ _ _ _ _ flip a₀ x₀
  exact Intertwines.unique (B.kinR hk) _ _ _ _ _ left
    (pointMultiplicity_ne_zero (B.kinR hk) _ _ _ _ _ flip a₀ x₀ D.slot) (D.physCoord_spec M hM).2 hg

/-- The multiplicity projection of the realization is a self-adjoint idempotent compatible with the
    opening. -/
theorem RealizationData.multiplicity_laws (_D : B.RealizationData hk t a₀ x₀) :
    (B.kinMultiplicity hk a₀ x₀)ᴴ = B.kinMultiplicity hk a₀ x₀ ∧
      B.kinMultiplicity hk a₀ x₀ * B.kinMultiplicity hk a₀ x₀ = B.kinMultiplicity hk a₀ x₀ ∧
      B.kinO hk * B.kinMultiplicity hk a₀ x₀ = B.kinMultiplicity hk a₀ x₀ ∧
      B.kinMultiplicity hk a₀ x₀ * B.kinO hk = B.kinMultiplicity hk a₀ x₀ :=
  pointMultiplicity_laws (B.kinR hk) _ _ _ _ _ ((B.reindex (n + 2) hk).codeFamily.selfPorts_flip ())
    a₀ x₀

/-- The self-passage of the reindexed code commutes with the realization's projection `kinR`. -/
theorem RealizationData.qcomm (D : B.RealizationData hk t a₀ x₀) :
    QComm (B.kinR hk) ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()) (B.kinMultiplicity hk a₀ x₀) :=
  qcomm_point (B.kinR hk) _ _ _ _ _ ((B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()) a₀ x₀
    ((B.reindex (n + 2) hk).codeFamily.slotPoint_central () n
      ((B.reindex (n + 2) hk).codeFamily_pointFlips D.point) x₀)

/-- The physical coordinates of a composite are the product of the coordinates. -/
theorem RealizationData.physCoord_comp (D : B.RealizationData hk t a₀ x₀) {X Y Z : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} {N : Word.Mat (fun _ => n + 2) Y Z}
    (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) (hN : N ∈ (ordinary (n + 2) G t).homSpan Y Z) :
    D.physCoord (N * M) ((ordinary (n + 2) G t).comp_mem hM hN) = D.physCoord N hN * D.physCoord M hM :=
  D.physCoord_eq _ ((D.physCoord_spec M hM).2.comp D.multiplicity_laws.2.1 (D.physCoord_spec N hN).2)

/-- The physical coordinates of a Kronecker product are the Kronecker product of the coordinates. -/
theorem RealizationData.physCoord_tensor (D : B.RealizationData hk t a₀ x₀) {X Y Z W : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} {N : Word.Mat (fun _ => n + 2) Z W}
    (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) (hN : N ∈ (ordinary (n + 2) G t).homSpan Z W) :
    D.physCoord (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N)
        ((ordinary (n + 2) G t).tensor_mem hM hN) = D.physCoord M hM ⊗ₖ D.physCoord N hN :=
  D.physCoord_eq _ ((D.physCoord_spec M hM).2.tensor (D.physCoord_spec N hN).2)

/-- The physical coordinates of an adjoint are the conjugate transpose of the coordinates. -/
theorem RealizationData.physCoord_adjoint (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    D.physCoord Mᴴ ((ordinary (n + 2) G t).adjoint_mem hM) = (D.physCoord M hM)ᴴ :=
  D.physCoord_eq _ ((D.physCoord_spec M hM).2.adjoint D.multiplicity_laws.1 D.multiplicity_laws.2.2.1
    D.multiplicity_laws.2.2.2)

/-- The physical coordinates of an identity are the identity. -/
theorem RealizationData.physCoord_one (D : B.RealizationData hk t a₀ x₀) (X : Word Bool) :
    D.physCoord (1 : Word.Mat (fun _ => n + 2) X X) ((ordinary (n + 2) G t).one_mem X) = 1 :=
  D.physCoord_eq _ (intertwines_one D.qcomm X)

/-- **The physical realization of a generated literal map** on the pair words. -/
def RealizationData.phys (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    (M : Word.Mat (fun _ => n + 2) X Y) (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    Word.Mat F₁.dim (physWord X) (physWord Y) :=
  B.kinIota hk Y * D.physCoord M hM * (B.kinIota hk X)ᴴ

/-- The physical realization of a literal morphism lies in the span of the code morphisms between
    the physical words. -/
theorem RealizationData.phys_mem (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    (M : Word.Mat (fun _ => n + 2) X Y) (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    D.phys M hM ∈ F₁.homSpan (physWord X) (physWord Y) :=
  (D.physCoord_spec M hM).1

/-- The physical realization preserves composition. -/
theorem RealizationData.phys_comp (D : B.RealizationData hk t a₀ x₀) {X Y Z : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} {N : Word.Mat (fun _ => n + 2) Y Z}
    (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) (hN : N ∈ (ordinary (n + 2) G t).homSpan Y Z) :
    D.phys (N * M) ((ordinary (n + 2) G t).comp_mem hM hN) = D.phys N hN * D.phys M hM := by
  unfold RealizationData.phys
  rw [D.physCoord_comp hM hN]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.kinIota hk Y)ᴴ, B.kinIota_isometry, Matrix.one_mul]

/-- The physical realization preserves tensor products. -/
theorem RealizationData.phys_tensor (D : B.RealizationData hk t a₀ x₀) {X Y Z W : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} {N : Word.Mat (fun _ => n + 2) Z W}
    (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) (hN : N ∈ (ordinary (n + 2) G t).homSpan Z W) :
    D.phys (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) ((ordinary (n + 2) G t).tensor_mem hM hN) =
      D.phys M hM ⊗ₖ D.phys N hN := by
  unfold RealizationData.phys
  rw [D.physCoord_tensor hM hN,
    kinIota_tensor, kinIota_tensor, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

/-- The physical realization preserves adjoints. -/
theorem RealizationData.phys_adjoint (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    {M : Word.Mat (fun _ => n + 2) X Y} (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    D.phys Mᴴ ((ordinary (n + 2) G t).adjoint_mem hM) = (D.phys M hM)ᴴ := by
  unfold RealizationData.phys
  rw [D.physCoord_adjoint hM, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The physical realization sends identities to the code projection of the word. -/
theorem RealizationData.phys_one (D : B.RealizationData hk t a₀ x₀) (X : Word Bool) :
    D.phys (1 : Word.Mat (fun _ => n + 2) X X) ((ordinary (n + 2) G t).one_mem X) =
      codeWord (Kin := Kin) X := by
  unfold RealizationData.phys
  rw [D.physCoord_one, Matrix.mul_one, kinIota_range]

/-- The physical realization sends the literal multiplication to the code multiplication. -/
theorem RealizationData.phys_mul (D : B.RealizationData hk t a₀ x₀) (a b c : Bool)
    (hM : (litMul (n := n) : Word.Mat (fun _ => n + 2) (.tensor (.letter a) (.letter b)) (.letter c)) ∈
      (ordinary (n + 2) G t).homSpan (.tensor (.letter a) (.letter b)) (.letter c)) :
    D.phys (X := .tensor (.letter a) (.letter b)) (Y := .letter c) _ hM = Kin.mul := by
  have h := D.physCoord_eq hM ((intertwines_mul (B.kinR hk) _ _ _ _ _ a b c).restrict D.qcomm
    D.multiplicity_laws.2.2.2)
  unfold RealizationData.phys
  rw [h, ← B.coordMul_reindex_eq hk]
  change (B.reindex (n + 2) hk).iota * (B.reindex (n + 2) hk).coordMul *
    ((B.reindex (n + 2) hk).iota ⊗ₖ (B.reindex (n + 2) hk).iota)ᴴ = Kin.mul
  rw [← (B.reindex (n + 2) hk).mul_iota, Matrix.mul_assoc, (B.reindex (n + 2) hk).iotaiota_range]
  conv_lhs => rw [← Kin.mul_support]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Kin.code_idem, Kin.mul_support]

/-- The physical realization sends the literal unit to the code unit. -/
theorem RealizationData.phys_unit (D : B.RealizationData hk t a₀ x₀) (b : Bool)
    (hM : (unitVector (n := n) : Word.Mat (fun _ => n + 2) .empty (.letter b)) ∈
      (ordinary (n + 2) G t).homSpan .empty (.letter b)) :
    D.phys (X := .empty) (Y := .letter b) _ hM = Kin.unit := by
  have h := D.physCoord_eq hM ((intertwines_unit (B.kinR hk) _ _ _ _ _ b).restrict D.qcomm
    D.multiplicity_laws.2.2.2)
  unfold RealizationData.phys
  rw [h]
  change (B.reindex (n + 2) hk).iota * (B.reindex (n + 2) hk).coordUnit * (1 : Matrix Unit Unit ℂ)ᴴ =
    Kin.unit
  rw [Matrix.conjTranspose_one, Matrix.mul_one, ← (B.reindex (n + 2) hk).unit_eq_iota]

/-- The physical realization sends the literal point to the named point of the code. -/
theorem RealizationData.phys_point (D : B.RealizationData hk t a₀ x₀) (b : Bool)
    (hM : (litPoint (n := n) x₀ : Word.Mat (fun _ => n + 2) .empty (.letter b)) ∈
      (ordinary (n + 2) G t).homSpan .empty (.letter b)) :
    D.phys (X := .empty) (Y := .letter b) _ hM = Kin.point := by
  have h := D.physCoord_eq hM (intertwines_point (B.kinR hk) _ _ _ _ _
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()) a₀ x₀ b)
  unfold RealizationData.phys
  rw [h, D.point]
  ext x u
  simp only [kinIota, iotaWord, Matrix.conjTranspose_one, Matrix.mul_one]
  erw [Matrix.mul_apply, Finset.sum_eq_single a₀ (fun b _ hb => by simp [litPoint, hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [litPoint, Matrix.of_apply, ↓reduceIte, mul_one]
  rfl

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
