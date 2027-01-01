module

public import SymPlGH.Evaluation.Frames.FrameCutMaps

/-!
# Routes of the frame ambient passing the crossing of the pair cut by a projection

See Section 43, decision (Section 44 and Lemma 13.25).

Between objects of the frame ambient with the identity projection, a route of their formal sums is an arrow of natural
ranges (`natRangeRoute`). When every entry of the route is an opened map `1 ⊗ M_i` whose matrix passes the crossing of
the pair cut by `P`, the cut crossing holds entry by entry in the frame category (`frame_cut`), hence for the route in
the matrix envelope (`detector_envelope_cut_route`), where it is the cut naturality of the range detector: the route
satisfies the naturality equation for the detector `Z` (`zDetector_natural_of_route`). Between
objects with one summand each, an arrow
between the two summands is a route (`singleEquiv`, `singleEntry`, `route_single_apply`), so an opened map passing the
cut crossing gives an arrow satisfying the naturality equation for `Z` (`zDetector_natural_single`).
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
  SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Envelope

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (X : DetectorPassage d)

local notation "E" => Mat_.embedding C

/-- **A route commuting with the passage of a detector cut by `a` entry by entry commutes with the passage of the
envelope detector cut by the one-summand arrow of `a`.** -/
theorem detector_envelope_cut_route (a : X.obj ⟶ X.obj) {A B : Mat_ C} (e : A.ι ≃ B.ι)
    (g : ∀ i, A.X i ⟶ B.X (e i))
    (h : ∀ i, (a ⊗ₘ g i) ≫ X.pass (B.X (e i)) = (a ▷ A.X i) ≫ X.pass (A.X i) ≫ (g i ▷ X.obj)) :
    ((E).map a ⊗ₘ route e g) ≫ X.envelope.pass B =
      ((E).map a ▷ A) ≫ X.envelope.pass A ≫ (route e g ▷ X.envelope.obj) := by
  change MatrixEnvelope.tensorHom ((E).map a) (route e g) ≫
      route (X := (E).obj X.obj ⊗ B) (Y := B ⊗ (E).obj X.obj)
        (Equiv.prodComm Unit B.ι) (fun i => X.pass (B.X i.2)) =
    MatrixEnvelope.tensorHom ((E).map a) (𝟙 A) ≫
      route (X := (E).obj X.obj ⊗ A) (Y := A ⊗ (E).obj X.obj)
        (Equiv.prodComm Unit A.ι) (fun i => X.pass (A.X i.2)) ≫
      MatrixEnvelope.tensorHom (route e g) (𝟙 ((E).obj X.obj))
  rw [embedding_map_route, ← route_refl A, ← route_refl ((E).obj X.obj),
    tensorHom_route, tensorHom_route, tensorHom_route, route_trans, route_trans, route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, i⟩
    rfl
  · rintro ⟨⟨⟩, i⟩
    apply heq_of_eq
    change (a ⊗ₘ g i) ≫ X.pass (B.X (e i)) = (a ⊗ₘ 𝟙 (A.X i)) ≫ X.pass (A.X i) ≫ (g i ⊗ₘ 𝟙 X.obj)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id]
    exact h i

end Envelope

section Single

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The bijection between two types with one element each. -/
def singleEquiv {α β : Type*} [Subsingleton α] [Subsingleton β] (a : α) (b : β) : α ≃ β :=
  equivOfSubsingletonOfSubsingleton (fun _ => b) (fun _ => a)

/-- The entries of the route of an arrow between the summands of two formal sums with one summand each. -/
def singleEntry {A B : Mat_ C} [Subsingleton A.ι] [Subsingleton B.ι] (i₀ : A.ι) (j₀ : B.ι) (h : A.X i₀ ⟶ B.X j₀) :
    ∀ i, A.X i ⟶ B.X (singleEquiv i₀ j₀ i) :=
  fun i => eqToHom (congrArg A.X (Subsingleton.elim i i₀)) ≫ h

/-- Routing a single entry between objects with one summand each returns that entry. -/
theorem route_single_apply {A B : Mat_ C} [Subsingleton A.ι] [Subsingleton B.ι] (i₀ : A.ι) (j₀ : B.ι)
    (h : A.X i₀ ⟶ B.X j₀) : route (singleEquiv i₀ j₀) (singleEntry i₀ j₀ h) i₀ j₀ = h :=
  (route_apply (singleEquiv i₀ j₀) (singleEntry i₀ j₀ h) i₀).trans (Category.id_comp h)

end Single

section NatRange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X : DetectorPassage (Envelope.monoidalDagger d)}

/-- **An arrow of natural ranges with the identity projection from a route** between their formal sums. -/
def natRangeRoute {A B : NatRanges X} (hA : A.obj.obj.p = 𝟙 _) (hB : B.obj.obj.p = 𝟙 _)
    (e : A.obj.obj.X.ι ≃ B.obj.obj.X.ι) (g : ∀ i, A.obj.obj.X.X i ⟶ B.obj.obj.X.X (e i)) : A ⟶ B :=
  ObjectProperty.homMk (fullMap hA hB (route e g))

end NatRange

namespace FrameCat

variable {U : FrameCat.Input} {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P)

/-- **A route of opened arrows passing the crossing of the pair cut by `P` satisfies the naturality equation for the
detector `Z`** of the frame ambient. -/
theorem zDetector_natural_of_route {A B : Ambient U pair} (hA : A.obj.obj.p = 𝟙 _) (hB : B.obj.obj.p = 𝟙 _)
    (e : A.obj.obj.X.ι ≃ B.obj.obj.X.ι) (g : ∀ i, A.obj.obj.X.X i ⟶ B.obj.obj.X.X (e i))
    {M : ∀ i, Word.Mat U.F₁.dim (word (A.obj.obj.X.X i)) (word (B.obj.obj.X.X (e i)))}
    (hg : ∀ i, U.B.frameMat U.D U.m U.hD (g i).hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M i)
    (hcut : ∀ i, U.Φ.passage.c pair (word (B.obj.obj.X.X (e i))) ⬝ (P ⊗ₖ M i) =
      (M i ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair (word (A.obj.obj.X.X i)) ⬝
        (P ⊗ₖ (1 : Word.Mat U.F₁.dim (word (A.obj.obj.X.X i)) (word (A.obj.obj.X.X i))))) :
    (zDetector hP hPP hPs).Natural (natRangeRoute hA hB e g) :=
  natRangeDetector_natural_of_cut _ (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP) (zProj_natural hP) _
    (detector_envelope_cut_route (wordDetector U pair) (objOld hP) e g fun i =>
      frame_cut (V := word (A.obj.obj.X.X i)) (W := word (B.obj.obj.X.X (e i))) hP (hg i) (hcut i))

/-- **An opened arrow between the summands of two objects of the frame ambient with one summand each and the identity
projection, passing the crossing of the pair cut by `P`, gives an arrow satisfying the naturality equation for `Z`.** -/
theorem zDetector_natural_single {A B : Ambient U pair} (hA : A.obj.obj.p = 𝟙 _) (hB : B.obj.obj.p = 𝟙 _)
    [Subsingleton A.obj.obj.X.ι] [Subsingleton B.obj.obj.X.ι] (i₀ : A.obj.obj.X.ι) (j₀ : B.obj.obj.X.ι)
    {h : A.obj.obj.X.X i₀ ⟶ B.obj.obj.X.X j₀}
    {M : Word.Mat U.F₁.dim (word (A.obj.obj.X.X i₀)) (word (B.obj.obj.X.X j₀))}
    (hh : U.B.frameMat U.D U.m U.hD h.hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ M)
    (hcut : U.Φ.passage.c pair (word (B.obj.obj.X.X j₀)) ⬝ (P ⊗ₖ M) =
      (M ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair (word (A.obj.obj.X.X i₀)) ⬝
        (P ⊗ₖ (1 : Word.Mat U.F₁.dim (word (A.obj.obj.X.X i₀)) (word (A.obj.obj.X.X i₀))))) :
    (zDetector hP hPP hPs).Natural
      (natRangeRoute hA hB (singleEquiv i₀ j₀) (singleEntry (A := A.obj.obj.X) (B := B.obj.obj.X) i₀ j₀ h)) := by
  have key : ∀ i, i₀ = i → ∃ Mi : Word.Mat U.F₁.dim (word (A.obj.obj.X.X i))
      (word (B.obj.obj.X.X (singleEquiv i₀ j₀ i))),
      U.B.frameMat U.D U.m U.hD (singleEntry (A := A.obj.obj.X) (B := B.obj.obj.X) i₀ j₀ h i).hom =
        (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ Mi ∧
      U.Φ.passage.c pair (word (B.obj.obj.X.X (singleEquiv i₀ j₀ i))) ⬝ (P ⊗ₖ Mi) =
        (Mi ⊗ₖ (1 : Word.Mat U.F₁.dim pair pair)) ⬝ U.Φ.passage.c pair (word (A.obj.obj.X.X i)) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (word (A.obj.obj.X.X i)) (word (A.obj.obj.X.X i)))) := by
    rintro i rfl
    have e1 : singleEntry (A := A.obj.obj.X) (B := B.obj.obj.X) i₀ j₀ h i₀ = h := Category.id_comp h
    refine ⟨M, ?_, hcut⟩
    rw [e1]
    exact hh
  choose M' hM' hcut' using fun i => key i (Subsingleton.elim i₀ i)
  exact zDetector_natural_of_route hP hPP hPs hA hB _ _ hM' hcut'

end FrameCat

end SymPlGH.Evaluation.Frames
