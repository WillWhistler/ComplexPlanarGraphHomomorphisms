module

public import SymPlGH.Evaluation.Frames.FrameAmbient
public import SymPlGH.Decision.Spaces.Pair.RangeDetectorDuals

/-!
# The self-duality of the detector of the frame ambient

See Section 43, decision (Section 44 and Lemma 43.6).

The cabled crossing of two words is the crossing of their product (`cablePass_word`, from the reverse
hexagon), and the crossing of the empty word with a word is the unitors (`c_empty_left_eq`). So the opening `zCup` of
a generated state `η` of `S S` passes every object of the frame category literally by the cabled crossing
(`zCup_pass`), by the naturality of the crossing in its first variable; it satisfies the naturality equation for the
crossing of `S`, and its mate and snake equations are equations between matrices (`zCup_mate`, `zCup_zig`,
`zCup_zag`). When the projection `P` is its own mate under `η` and `η`, `ηᴴ` satisfy the snake
equations, the state of the envelope with the one block `zCup`, cut by `P ⊗ P`, is a self-duality of the
detector `Z` of the frame ambient: this gives the conjugates of its detector ranges (`zCentralDuals`).

For the pair `S = V V` the nested cup (`pairCup`, the cup of the strand inserted between the legs of the cup
of the strand) satisfies the snake equations with its adjoint when the pairing of the strand with its dual
is an involution (`pairCup_zig`, `pairCup_zag`); then only the mate equation of `P` remains
(`pairCentralDuals`). It is an equation on the entries, `P(p, σ⁻¹ q) = P(q, σ p)` for the pairing `σ` of
the pair (`coevM_mate`, `pairCup_mate`): the symmetry of `P` under reversal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.ComplexDagger Idempotents
  SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- **The adjoint of the cup of an involution is its cap.** -/
theorem coevM_conjTranspose_of_involutive {I : Type} [Fintype I] [DecidableEq I] (σ : I ≃ I)
    (h : ∀ x, σ (σ x) = x) : (coevM σ)ᴴ = evM σ := by
  ext u p
  simp only [coevM, evM, conjTranspose_apply, of_apply]
  have e : σ p.1 = p.2 ↔ p.1 = σ p.2 := ⟨fun e => by rw [← e, h], fun e => by rw [e, h]⟩
  by_cases hp : σ p.1 = p.2
  · rw [ite_eq_left hp, ite_eq_left (e.mp hp), star_one]
  · rw [ite_eq_right hp, ite_eq_right (fun e' => hp (e.mpr e')), star_zero]

/-- Entrywise formula for `(A ⊗ₖ 1)` applied to the coevaluation of `σ`. -/
theorem kron_one_mul_coevM {I : Type} [Fintype I] [DecidableEq I] (σ : I ≃ I) (A : Matrix I I ℂ)
    (p q : I) : ((A ⊗ₖ (1 : Matrix I I ℂ)) * coevM σ) (p, q) () = A p (σ.symm q) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ.symm q)]
  · rw [Finset.sum_eq_single q]
    · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      change A p (σ.symm q) * (if σ (σ.symm q) = q then 1 else 0) = A p (σ.symm q)
      rw [Equiv.apply_symm_apply, ite_eq_left rfl, mul_one]
    · intro b _ hb
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.kroneckerMap_apply]
    by_cases hb : q = b
    · subst hb
      have hσ : σ a ≠ q := fun e => ha (by rw [← e, Equiv.symm_apply_apply])
      change A p a * (1 : Matrix I I ℂ) q q * (if σ a = q then 1 else 0) = 0
      rw [ite_eq_right hσ, mul_zero]
    · rw [Matrix.one_apply_ne hb, mul_zero, zero_mul]
  · intro hq
    exact absurd (Finset.mem_univ _) hq

/-- Entrywise formula for `(1 ⊗ₖ A)` applied to the coevaluation of `σ`. -/
theorem one_kron_mul_coevM {I : Type} [Fintype I] [DecidableEq I] (σ : I ≃ I) (A : Matrix I I ℂ)
    (p q : I) : (((1 : Matrix I I ℂ) ⊗ₖ A) * coevM σ) (p, q) () = A q (σ p) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single (σ p)]
    · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      change A q (σ p) * (if σ p = σ p then 1 else 0) = A q (σ p)
      rw [ite_eq_left rfl, mul_one]
    · intro b _ hb
      change (1 : Matrix I I ℂ) p p * A q b * (if σ p = b then 1 else 0) = 0
      rw [ite_eq_right (Ne.symm hb), mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ _) hq
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha), zero_mul, zero_mul]
  · intro hq
    exact absurd (Finset.mem_univ _) hq

/-- **An endomorphism is its own mate under the cup of a bijection** when its entries satisfy
`A(p, σ⁻¹ q) = A(q, σ p)`. -/
theorem coevM_mate {I : Type} [Fintype I] [DecidableEq I] (σ : I ≃ I) (A : Matrix I I ℂ)
    (h : ∀ p q, A p (σ.symm q) = A q (σ p)) :
    (A ⊗ₖ (1 : Matrix I I ℂ)) * coevM σ = ((1 : Matrix I I ℂ) ⊗ₖ A) * coevM σ := by
  ext ⟨p, q⟩ ⟨⟩
  rw [kron_one_mul_coevM, one_kron_mul_coevM]
  exact h p q

namespace FrameCat

variable {U : FrameCat.Input}

local notation "I[" w "]" => Word.Index U.F₁.dim w

/-! ### The cabled crossing -/

/-- **The crossing of a product word with a word, solved from the reverse hexagon.** -/
theorem hexagon_reverse_solve (X Y Z : Word Unit) :
    U.Φ.passage.c (.tensor X Y) Z =
      (((ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]) ⬝ (U.Φ.passage.c X Z ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ))) ⬝
        ofEquiv (Equiv.prodAssoc I[X] I[Z] I[Y]).symm) ⬝
          ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ U.Φ.passage.c Y Z)) ⬝ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) := by
  have e1 : ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]) ⬝ ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]).symm = 1 := by
    rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  have e2 : ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]).symm ⬝ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) = 1 := by
    rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  calc U.Φ.passage.c (.tensor X Y) Z
      = (ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]) ⬝ ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]).symm) ⬝
          U.Φ.passage.c (.tensor X Y) Z ⬝
            (ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]).symm ⬝ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z])) := by
        rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    _ = ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]) ⬝
          (ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]).symm ⬝ U.Φ.passage.c (.tensor X Y) Z ⬝
            ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]).symm) ⬝ ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [U.Φ.passage.hexagon_reverse X Y Z]
        simp only [Matrix.mul_assoc]

/-- **The cabled crossing of two words is the crossing of their product.** -/
theorem cablePass_word (X Y : Word Unit) (T : FrameCat U) :
    DetectorPassage.cablePass (wordDetector U X) (wordDetector U Y) T = wordPass (.tensor X Y) T :=
  ((isOld_associator_hom (ofWord U X) (ofWord U Y) T).comp
    (((isOld_wordPass Y T).whiskerLeft (ofWord U X)).comp
      ((isOld_associator_inv (ofWord U X) T (ofWord U Y)).comp
        (((isOld_wordPass X T).whiskerRight (ofWord U Y)).comp
          (isOld_associator_hom T (ofWord U X) (ofWord U Y)))))).eq
    (isOld_wordPass (.tensor X Y) T) (hexagon_reverse_solve X Y (word T)).symm

/-- The crossing of the empty word with a word is the unitors. -/
theorem c_empty_left_eq (W : Word Unit) :
    U.Φ.passage.c .empty W =
      ofEquiv (Equiv.prodUnique I[W] Unit).symm ⬝ ofEquiv (Equiv.uniqueProd I[W] Unit) := by
  rw [ofEquiv_trans]
  ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩
  rw [Passage.c_empty_left U.Φ.passage W a b, ofEquiv_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-! ### The opened state -/

variable {S : Word Unit}

/-- **The opening of a generated state of `S S`**, a state of the product of two copies of the object of
the detector of `S`. -/
def zCup {η : Word.Mat U.F₁.dim .empty (.tensor S S)} (hη : η ∈ U.F₁.homSpan .empty (.tensor S S)) :
    𝟙_ (FrameCat U) ⟶ (wordDetector U S).obj ⊗ (wordDetector U S).obj :=
  oldHom hη

variable {η : Word.Mat U.F₁.dim .empty (.tensor S S)} (hη : η ∈ U.F₁.homSpan .empty (.tensor S S))

/-- The cup of the projected range realizes the old cup `η`. -/
theorem isOld_zCup : IsOld (zCup hη) η := isOld_oldHom hη

/-- The opened state satisfies the naturality equation for the crossing of `S`. -/
theorem zCup_natural : (wordDetector U S).Natural (zCup hη) :=
  wordDetector_natural S (isOld_zCup hη)

/-- **The opened state passes every object literally by the cabled crossing**, by the naturality of the
crossing in its first variable. -/
theorem zCup_pass (T : FrameCat U) :
    zCup hη ▷ T ≫ DetectorPassage.cablePass (wordDetector U S) (wordDetector U S) T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ zCup hη := by
  rw [cablePass_word]
  have h := U.Φ.passage.natural_left hη (word T)
  rw [c_empty_left_eq] at h
  exact (((isOld_zCup hη).whiskerRight T).comp (isOld_wordPass (.tensor S S) T)).eq
    ((isOld_leftUnitor_hom T).comp ((isOld_rightUnitor_inv T).comp ((isOld_zCup hη).whiskerLeft T)))
    (h.trans (Matrix.mul_assoc _ _ _).symm)

/-- An old endomorphism of `S` is its own mate under the opened state when its matrix is. -/
theorem zCup_mate {P : Word.Mat U.F₁.dim S S} (hP : P ∈ U.F₁.homSpan S S)
    (mate : (P ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ η = ((1 : Word.Mat U.F₁.dim S S) ⊗ₖ P) ⬝ η) :
    zCup hη ≫ objOld hP ▷ (wordDetector U S).obj = zCup hη ≫ (wordDetector U S).obj ◁ objOld hP :=
  ((isOld_zCup hη).comp ((isOld_objOld hP).whiskerRight _)).eq
    ((isOld_zCup hη).comp ((isOld_objOld hP).whiskerLeft _)) mate

/-- The snake of the opened state and its adjoint, from the snake of their matrices. -/
theorem zCup_zig
    (zig : ((ηᴴ ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ ofEquiv (Equiv.prodAssoc I[S] I[S] I[S]).symm) ⬝
        ((1 : Word.Mat U.F₁.dim S S) ⊗ₖ η) =
      ofEquiv (Equiv.uniqueProd I[S] Unit).symm ⬝ ofEquiv (Equiv.prodUnique I[S] Unit)) :
    (wordDetector U S).obj ◁ zCup hη ≫ (α_ _ _ _).inv ≫
        (dagger U).adjoint (zCup hη) ▷ (wordDetector U S).obj = (ρ_ _).hom ≫ (λ_ _).inv :=
  (((isOld_zCup hη).whiskerLeft _).comp ((isOld_associator_inv _ _ _).comp
    ((isOld_zCup hη).adjoint.whiskerRight _))).eq
    ((isOld_rightUnitor_hom _).comp (isOld_leftUnitor_inv _)) zig

/-- The other snake of the opened state and its adjoint. -/
theorem zCup_zag
    (zag : (((1 : Word.Mat U.F₁.dim S S) ⊗ₖ ηᴴ) ⬝ ofEquiv (Equiv.prodAssoc I[S] I[S] I[S])) ⬝
        (η ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) =
      ofEquiv (Equiv.prodUnique I[S] Unit).symm ⬝ ofEquiv (Equiv.uniqueProd I[S] Unit)) :
    zCup hη ▷ (wordDetector U S).obj ≫ (α_ _ _ _).hom ≫
        (wordDetector U S).obj ◁ (dagger U).adjoint (zCup hη) = (λ_ _).hom ≫ (ρ_ _).inv :=
  (((isOld_zCup hη).whiskerRight _).comp ((isOld_associator_hom _ _ _).comp
    ((isOld_zCup hη).adjoint.whiskerLeft _))).eq
    ((isOld_leftUnitor_hom _).comp (isOld_rightUnitor_inv _)) zag

/-! ### The conjugates of the detector ranges -/

variable {P : Word.Mat U.F₁.dim S S} (hP : P ∈ U.F₁.homSpan S S) (hPP : P ⬝ P = P) (hPs : Pᴴ = P)

/-- **The conjugates of the detector ranges of the frame ambient** (for Theorem 43.9): the
state of the envelope with the one block `zCup`, cut by `P ⊗ P`, and its adjoint are a self-duality of the
detector `Z`, when `P` is its own mate under `η` and `η`, `ηᴴ` satisfy the snake equations. -/
def zCentralDuals (gens : Set (NaturalCat (zXs hP hPP hPs)))
    (hmem : TcProp (zXs hP hPP hPs) gens ⟨(zDetector hP hPP hPs).obj⟩)
    (hsymm : (U.Φ.passage.c S S ⬝ U.Φ.passage.c S S) ⬝ (P ⊗ₖ P) = P ⊗ₖ P)
    (mate : (P ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ η = ((1 : Word.Mat U.F₁.dim S S) ⊗ₖ P) ⬝ η)
    (zig : ((ηᴴ ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ ofEquiv (Equiv.prodAssoc I[S] I[S] I[S]).symm) ⬝
        ((1 : Word.Mat U.F₁.dim S S) ⊗ₖ η) =
      ofEquiv (Equiv.uniqueProd I[S] Unit).symm ⬝ ofEquiv (Equiv.prodUnique I[S] Unit))
    (zag : (((1 : Word.Mat U.F₁.dim S S) ⊗ₖ ηᴴ) ⬝ ofEquiv (Equiv.prodAssoc I[S] I[S] I[S])) ⬝
        (η ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) =
      ofEquiv (Equiv.prodUnique I[S] Unit).symm ⬝ ofEquiv (Equiv.uniqueProd I[S] Unit)) :
    CentralDuals (zRanges hP hPP hPs gens hmem hsymm).tcRangeCentralLetters :=
  natRangeCentralDuals (zProj hP) (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP) (zProj_natural hP)
    gens hmem (envDetector_pass_natural U S) (zProj_symm hP hsymm)
    (envState_natural _ (zCup_natural hη)) (envState_mate (zCup_mate hη hP mate))
    (envState_zig (zCup_zig hη zig)) (envState_zag (zCup_zag hη zag))
    (envState_pass _ _ (zCup_pass hη))

end FrameCat

/-! ### The nested cup of the pair -/

namespace FrameCat

variable (U : FrameCat.Input)

local notation "I[" w "]" => Word.Index U.F₁.dim w

/-- **The nested cup of the pair**: the cup of the strand inserted between the legs of the cup of the
strand. -/
def pairCup : Word.Mat U.F₁.dim .empty (.tensor pair pair) := coevM (U.Φ.duals.equiv pair)

/-- The pair cup lies in the span of the code maps. -/
theorem pairCup_mem : pairCup U ∈ U.F₁.homSpan .empty (.tensor pair pair) := U.Φ.duals.coev_mem' pair

variable {U}

/-- The pairing of the pair with its dual is an involution when the pairing of the strand is. -/
theorem pairEquiv_involutive (hτ : ∀ x, U.Φ.duals.pair () (U.Φ.duals.pair () x) = x) (x : I[pair]) :
    U.Φ.duals.equiv pair (U.Φ.duals.equiv pair x) = x := by
  obtain ⟨a, b⟩ := x
  change (U.Φ.duals.pair () (U.Φ.duals.pair () a), U.Φ.duals.pair () (U.Φ.duals.pair () b)) = (a, b)
  rw [hτ, hτ]

/-- **The snake of the nested cup and its adjoint**, when the pairing of the strand is an involution. -/
theorem pairCup_zig (hτ : ∀ x, U.Φ.duals.pair () (U.Φ.duals.pair () x) = x) :
    (((pairCup U)ᴴ ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝
        ofEquiv (Equiv.prodAssoc I[pair] I[pair] I[pair]).symm) ⬝
        ((1 : Word.Mat U.F₁.dim pair pair) ⊗ₖ pairCup U) =
      ofEquiv (Equiv.uniqueProd I[pair] Unit).symm ⬝ ofEquiv (Equiv.prodUnique I[pair] Unit) := by
  have e : (pairCup U)ᴴ = evM (U.Φ.duals.equiv pair) :=
    coevM_conjTranspose_of_involutive (U.Φ.duals.equiv pair) (pairEquiv_involutive hτ)
  rw [e]
  exact snake_right (U.Φ.duals.equiv pair)

/-- The other snake of the nested cup and its adjoint. -/
theorem pairCup_zag (hτ : ∀ x, U.Φ.duals.pair () (U.Φ.duals.pair () x) = x) :
    (((1 : Word.Mat U.F₁.dim pair pair) ⊗ₖ (pairCup U)ᴴ) ⬝
        ofEquiv (Equiv.prodAssoc I[pair] I[pair] I[pair])) ⬝
        (pairCup U ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) =
      ofEquiv (Equiv.prodUnique I[pair] Unit).symm ⬝ ofEquiv (Equiv.uniqueProd I[pair] Unit) := by
  have e : (pairCup U)ᴴ = evM (U.Φ.duals.equiv pair) :=
    coevM_conjTranspose_of_involutive (U.Φ.duals.equiv pair) (pairEquiv_involutive hτ)
  rw [e]
  exact snake_left (U.Φ.duals.equiv pair)

/-- **An endomorphism of the pair is its own mate under the nested cup** when its entries satisfy
`P(p, σ⁻¹ q) = P(q, σ p)` for the pairing `σ` of the pair with its dual. -/
theorem pairCup_mate {P : Word.Mat U.F₁.dim pair pair}
    (h : ∀ p q, P p ((U.Φ.duals.equiv pair).symm q) = P q (U.Φ.duals.equiv pair p)) :
    (P ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ pairCup U =
      ((1 : Word.Mat U.F₁.dim pair pair) ⊗ₖ P) ⬝ pairCup U :=
  coevM_mate (U.Φ.duals.equiv pair) P h

variable {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P)

/-- **The conjugates of the detector ranges of the frame ambient of the pair** (Section 43), with the nested cup, when
the pairing of the strand is an involution and `P` is its own mate under the nested cup. -/
def pairCentralDuals (hτ : ∀ x, U.Φ.duals.pair () (U.Φ.duals.pair () x) = x)
    (gens : Set (NaturalCat (zXs hP hPP hPs)))
    (hmem : TcProp (zXs hP hPP hPs) gens ⟨(zDetector hP hPP hPs).obj⟩)
    (hsymm : (U.Φ.passage.c pair pair ⬝ U.Φ.passage.c pair pair) ⬝ (P ⊗ₖ P) = P ⊗ₖ P)
    (mate : (P ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ pairCup U =
      ((1 : Word.Mat U.F₁.dim pair pair) ⊗ₖ P) ⬝ pairCup U) :
    CentralDuals (zRanges hP hPP hPs gens hmem hsymm).tcRangeCentralLetters :=
  zCentralDuals (pairCup_mem U) hP hPP hPs gens hmem hsymm mate (pairCup_zig hτ) (pairCup_zag hτ)

end FrameCat

end SymPlGH.Evaluation.Frames
