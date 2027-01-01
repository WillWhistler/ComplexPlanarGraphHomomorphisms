module

public import SymPlGH.Evaluation.Odd.Fine.CodedStrand
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion

/-!
# The library of an opened strand with its opened code (Lemmas 13.19 and 15.16)

Lemma 15.16 (the pointwise powers of `U`, formed with the code COPY and the
code exchanges, are images of actual tensors at one fixed boundary (Lemma 13.19), so they lie on
finitely many rays; `t` is a code-only morphism of the opening, and its Schur powers, formed with the
ordinary COPY of `F(K)`, are images of actual tensors at one fixed boundary under one fixed linear map
(Lemma 13.19), so they lie on finitely many rays).

`StrandLibrary` collects, for a special dagger Frobenius algebra `A` with readers `Π_a` in a monoidal
dagger category with a positive read: an object `K` (the opened code) with points `q_a` (the copies
`δ_a`), a class of arrows with finitely many rays at every closed boundary (Lemma 13.19), containing
the product and unit of `A`, the whole reader `ρ: K ⊗ A → A` with `ρ (q_a ⊗ 1) = Π_a`, the code COPY
copying the points, the passages of the points through `A` and through `K` (Lemma 15.16), and closed
under adjoints; and closed coded values are scalars (Lemma 15.16: they lie in the passing
centre, scalar on a minimal passing component). The cup table and the Gram table are reads of closed
coded families (`cupRead_coded`, `gramRead_coded`), so their pointwise powers lie on finitely many
rays (`StrandLibrary.powersU`, `StrandLibrary.powersG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The library of an opened strand with its opened code** (Lemmas 13.19 and 15.16). -/
structure StrandLibrary (R : PositiveRead D) (A : FrobeniusAlgebra D) (ι : Type) [Fintype ι]
    (proj : ι → (A.obj ⟶ A.obj)) where
  K : C
  q : ι → (𝟙_ C ⟶ K)
  cls : PointClass K ι q
  adjoint_mem : ∀ {X Y : C} {f : X ⟶ Y}, cls.mem f → cls.mem (D.adjoint f)
  unit_mem : cls.mem A.unit
  mul_mem : cls.mem A.mul
  reader : K ⊗ A.obj ⟶ A.obj
  reader_mem : cls.mem reader
  reader_point : ∀ a, (λ_ A.obj).inv ≫ (q a ▷ A.obj) ≫ reader = proj a
  passStrand : cls.PointPass A.obj
  passCode : cls.PointPass K
  copy : K ⟶ K ⊗ K
  copy_mem : cls.mem copy
  copy_point : ∀ a, q a ≫ copy = ptensor (q a) (q a)
  counit : K ⟶ 𝟙_ C
  counit_mem : cls.mem counit
  counit_point : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C)
  unitSum_mem : cls.mem (∑ a, q a)
  finite : ∀ X : C, (projectiveRay ℂ '' {f : X ⟶ 𝟙_ C | cls.mem f}).Finite
  scalar : ∀ (s : TagShape) (T : shapeObj K s ⟶ 𝟙_ C), cls.mem T → ∀ w,
    shapePoint q s w ≫ T = R.read (shapePoint q s w ≫ T) • 𝟙 (𝟙_ C)

namespace StrandLibrary

variable {R : PositiveRead D} {A : FrobeniusAlgebra D} {ι : Type} [Fintype ι] [DecidableEq ι]
  {proj : ι → (A.obj ⟶ A.obj)} (L : StrandLibrary R A ι proj)

/-- A closed coded family is the points followed by one closed arrow of the class. -/
theorem coded_closed {s : TagShape} {κ : Type*} {σ : κ → s.Lab ι} {F : κ → (𝟙_ C ⟶ 𝟙_ C)}
    (h : L.cls.CodedAt s σ F) :
    ∃ T : shapeObj L.K s ⟶ 𝟙_ C, L.cls.mem T ∧ ∀ w, F w = shapePoint L.q s (σ w) ≫ T := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(ρ_ _).inv ≫ T, L.cls.comp (L.cls.rightUnitor_inv _) hT, fun w => ?_⟩
  rw [hF w, ← Category.assoc, ← Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality,
    Category.assoc]

/-- **The pointwise powers of the reads of a closed coded family lie on finitely many rays**
(for Lemma 17.15). -/
theorem finitePowers_of_coded {s : TagShape} {κ : Type*} {σ : κ → s.Lab ι}
    {F : κ → (𝟙_ C ⟶ 𝟙_ C)} (h : L.cls.CodedAt s σ F) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ => (fun w => R.read (F w)) ^ (n + 1))).Finite := by
  obtain ⟨T, hT, hF⟩ := L.coded_closed h
  let Q : ClosedCopy (shapeObj L.K s) (s.Lab ι) :=
    { P := shapePoint L.q s
      mem := fun f => L.cls.mem f
      cp := L.cls.shapeCopy L.copy L.passCode s
      cp_point := fun w => L.cls.shapeCopy_point L.copy L.copy_point L.passCode s w
      power_mem := fun hf hg => L.cls.comp (L.cls.shapeCopy_mem L.copy L.copy_mem L.passCode s)
        (L.cls.comp (L.cls.tensorHom hf hg) (L.cls.leftUnitor_hom _))
      finite := L.finite _ }
  have e : (fun w => R.read (F w)) = fun w => R.read (Q.P (σ w) ≫ T) := by
    funext w; rw [hF w]
  rw [e]
  exact Q.finitePowers R T hT σ (fun w => L.scalar s T hT (σ w))

/-- The readers as a coded family. -/
theorem coded_reader {κ : Type*} (σ : κ → ι) : L.cls.CodedAt .point σ (fun w => proj (σ w)) :=
  ⟨L.reader, L.reader_mem, fun w => (L.reader_point (σ w)).symm⟩

/-- **The cup table is the read of a closed coded family.** -/
theorem cupRead_coded : ∃ (s : TagShape) (σ : ι × ι → s.Lab ι), L.cls.CodedAt s σ (fun p : ι × ι =>
    (letI := frobeniusPairing A; η_ A.obj A.obj ≫ (proj p.1 ⊗ₘ proj p.2) ≫ D.adjoint (η_ A.obj A.obj))) := by
  let _ := frobeniusPairing A
  have cup : L.cls.mem (η_ A.obj A.obj) := L.cls.comp L.unit_mem (L.adjoint_mem L.mul_mem)
  have hP1 := L.cls.coded_whiskerRight _ A.obj (L.coded_reader (fun p : ι × ι => p.1))
  have hP2 := L.cls.coded_whiskerLeft _ L.passStrand (L.coded_reader (fun p : ι × ι => p.2))
  have h12 := L.cls.coded_comp _ _ hP1 hP2
  have h0 := L.cls.coded_comp _ _ (L.cls.coded_const (κ := ι × ι) _ cup) h12
  have h3 := L.cls.coded_comp _ _ h0 (L.cls.coded_const (κ := ι × ι) _ (L.adjoint_mem cup))
  have e : (fun p : ι × ι => η_ A.obj A.obj ≫ (proj p.1 ⊗ₘ proj p.2) ≫ D.adjoint (η_ A.obj A.obj)) =
      fun w => (η_ A.obj A.obj ≫ proj w.1 ▷ A.obj ≫ A.obj ◁ proj w.2) ≫ D.adjoint (η_ A.obj A.obj) := by
    funext p
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
  rw [e]
  exact ⟨_, _, h3⟩

include L in
/-- **The pointwise powers of the cup table lie on finitely many rays** (for Lemma 17.15). -/
theorem powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
    (fun p : ι × ι => (letI := frobeniusPairing A; cupRead R proj p.1 p.2)) ^ (n + 1))).Finite := by
  obtain ⟨s, σ, h⟩ := L.cupRead_coded
  exact L.finitePowers_of_coded h

/-- **The Gram table is the read of a closed coded family.** -/
theorem gramRead_coded :
    ∃ (s : TagShape) (σ : ι × ι × ι → s.Lab ι), L.cls.CodedAt s σ (fun p : ι × ι × ι =>
      (letI := frobeniusPairing A; η_ A.obj A.obj ≫ (proj p.1 ≫ (D.adjoint A.mul ≫
        (proj p.2.1 ⊗ₘ proj p.2.2) ≫ D.adjoint (D.adjoint A.mul)) ≫ proj p.1) ▷ A.obj ≫
          D.adjoint (η_ A.obj A.obj))) := by
  let _ := frobeniusPairing A
  have cup : L.cls.mem (η_ A.obj A.obj) := L.cls.comp L.unit_mem (L.adjoint_mem L.mul_mem)
  have comul : L.cls.mem (D.adjoint A.mul) := L.adjoint_mem L.mul_mem
  have mul' : L.cls.mem (D.adjoint (D.adjoint A.mul)) := L.adjoint_mem comul
  have hA := L.cls.coded_whiskerRight _ A.obj (L.coded_reader (fun p : ι × ι × ι => p.2.1))
  have hB := L.cls.coded_whiskerLeft _ L.passStrand (L.coded_reader (fun p : ι × ι × ι => p.2.2))
  have hAB := L.cls.coded_comp _ _ hA hB
  have hM := L.cls.coded_comp _ _ (L.cls.coded_comp _ _ (L.cls.coded_const (κ := ι × ι × ι) _ comul) hAB)
    (L.cls.coded_const (κ := ι × ι × ι) _ mul')
  have hC := L.coded_reader (fun p : ι × ι × ι => p.1)
  have hX := L.cls.coded_comp _ _ (L.cls.coded_comp _ _ hC hM) hC
  have hW := L.cls.coded_whiskerRight _ A.obj hX
  have h0 := L.cls.coded_comp _ _ (L.cls.coded_const (κ := ι × ι × ι) _ cup) hW
  have h3 := L.cls.coded_comp _ _ h0 (L.cls.coded_const (κ := ι × ι × ι) _ (L.adjoint_mem cup))
  have e : (fun p : ι × ι × ι => η_ A.obj A.obj ≫ (proj p.1 ≫ (D.adjoint A.mul ≫
        (proj p.2.1 ⊗ₘ proj p.2.2) ≫ D.adjoint (D.adjoint A.mul)) ≫ proj p.1) ▷ A.obj ≫
          D.adjoint (η_ A.obj A.obj)) =
      fun w => (η_ A.obj A.obj ≫ ((proj w.1 ≫ ((D.adjoint A.mul ≫ (proj w.2.1 ▷ A.obj ≫
        A.obj ◁ proj w.2.2)) ≫ D.adjoint (D.adjoint A.mul))) ≫ proj w.1) ▷ A.obj) ≫
          D.adjoint (η_ A.obj A.obj) := by
    funext p
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
  rw [e]
  exact ⟨_, _, h3⟩

include L in
/-- **The pointwise powers of the Gram table lie on finitely many rays** (for Lemma 17.15). -/
theorem powersG (hadj : ∀ a, D.adjoint (proj a) = proj a)
    (hmul : ∀ a b, proj a ≫ proj b = if a = b then proj a else 0) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun p : ι × ι × ι => (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) p)) ^
        (n + 1))).Finite := by
  let _ := frobeniusPairing A
  obtain ⟨s, σ, h⟩ := L.gramRead_coded
  have e : (fun p : ι × ι × ι => gramRead R proj (D.adjoint A.mul) p) = fun p =>
      R.read (η_ A.obj A.obj ≫ (proj p.1 ≫ (D.adjoint A.mul ≫ (proj p.2.1 ⊗ₘ proj p.2.2) ≫
        D.adjoint (D.adjoint A.mul)) ≫ proj p.1) ▷ A.obj ≫ D.adjoint (η_ A.obj A.obj)) := by
    funext p
    exact gramRead_eq R proj hadj hmul _ p.1 p.2.1 p.2.2
  rw [e]
  exact L.finitePowers_of_coded h

/-- The shape of the closed Gram family. -/
abbrev gramShape : TagShape :=
  .node .leaf (.node (.node .point (.node (.node .leaf (.node (.node .point .point) .leaf)) .point)) .leaf)

/-- The closed Gram family `η ((Π_c Δ (Π_a ⊗ Π_b) m Π_c) ⊗ 1) η^*` with the labels as functions. -/
theorem gram_codedAt {κ : Type*} (fc fa fb : κ → ι) :
    L.cls.CodedAt gramShape (fun w : κ => ((), ((fc w, ((), ((fb w, fa w), ())), fc w)), ()))
      (fun w => (letI := frobeniusPairing A; (η_ A.obj A.obj ≫ ((proj (fc w) ≫ (D.adjoint A.mul ≫
        proj (fa w) ▷ A.obj ≫ A.obj ◁ proj (fb w)) ≫ D.adjoint (D.adjoint A.mul)) ≫ proj (fc w)) ▷
          A.obj) ≫ D.adjoint (η_ A.obj A.obj))) := by
  let _ := frobeniusPairing A
  have cup : L.cls.mem (η_ A.obj A.obj) := L.cls.comp L.unit_mem (L.adjoint_mem L.mul_mem)
  have comul : L.cls.mem (D.adjoint A.mul) := L.adjoint_mem L.mul_mem
  have mul' : L.cls.mem (D.adjoint (D.adjoint A.mul)) := L.adjoint_mem comul
  exact L.cls.coded_comp _ _ (L.cls.coded_comp _ _ (L.cls.coded_const (κ := κ) _ cup)
      (L.cls.coded_whiskerRight _ A.obj (L.cls.coded_comp _ _ (L.cls.coded_comp _ _ (L.coded_reader fc)
        (L.cls.coded_comp _ _ (L.cls.coded_comp _ _ (L.cls.coded_const (κ := κ) _ comul)
          (L.cls.coded_comp _ _ (L.cls.coded_whiskerRight _ A.obj (L.coded_reader fa))
            (L.cls.coded_whiskerLeft _ L.passStrand (L.coded_reader fb))))
          (L.cls.coded_const (κ := κ) _ mul'))) (L.coded_reader fc))))
      (L.cls.coded_const (κ := κ) _ (L.adjoint_mem cup))

include L in
/-- **The pointwise powers of the count of commuting positions lie on finitely many rays**
(Lemma 15.16: `z(a)`, the sum over `b`, `c` of `t(a, b, c) t(b, a, c)`, is a code-only unary, built from
two thetas, the code COPY, the literal exchange of the opened codes and the counit, so by
Lemma 13.19 it is an actual function of one opened position of fixed-boundary finite type). -/
theorem powersZ (hadj : ∀ a, D.adjoint (proj a) = proj a)
    (hmul : ∀ a b, proj a ≫ proj b = if a = b then proj a else 0) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun a : ι => ∑ b, ∑ c,
        (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) (c, a, b)) *
        (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) (c, b, a))) ^ (n + 1))).Finite := by
  let _ := frobeniusPairing A
  -- the closed Gram families with the labels `(a, (b, c))`
  have g1 := L.gram_codedAt (κ := ι × ι × ι) (fun w => w.2.2) (fun w => w.1) (fun w => w.2.1)
  have g2 := L.gram_codedAt (κ := ι × ι × ι) (fun w => w.2.2) (fun w => w.2.1) (fun w => w.1)
  have J := L.cls.coded_comp _ _ g1 g2
  -- relabel by `((a, b), c)`
  let pA : ShapePos (.node (.node .point .point) .point) := .left (.left .here)
  let pB : ShapePos (.node (.node .point .point) .point) := .left (.right .here)
  let pC : ShapePos (.node (.node .point .point) .point) := .right .here
  let selG : ShapePos (.node (.node .point .point) .point) → ShapePos (.node (.node .point .point) .point) →
      ShapeSel (.node (.node .point .point) .point) gramShape := fun px py => ((), ((pC, (((), ((px, py), ())), pC)), ()))
  have J' := L.cls.coded_select L.counit_mem L.counit_point L.copy L.copy_mem L.copy_point L.passCode J
    (selG pA pB, selG pB pA) (fun w => ((w.1, w.2.1), w.2.2)) (fun w => rfl)
  have J'' := L.cls.coded_reindex _ (fun v : (ι × ι) × ι => (v.1.1, (v.1.2, v.2))) J'
  have J3 : L.cls.CodedAt (.node (.node .point .point) .point)
      (fun w : (ι × ι) × ι => ((fun v : ι × ι => (v.1, v.2)) w.1, w.2)) _ := J''
  have S1 := L.cls.coded_sum (s := .node .point .point) (σ := fun v : ι × ι => (v.1, v.2)) L.unitSum_mem J3
  have S1' : L.cls.CodedAt (.node .point .point) (fun w : ι × ι => ((fun a : ι => a) w.1, w.2)) _ := S1
  have S2 := L.cls.coded_sum (s := .point) (σ := fun a : ι => a) L.unitSum_mem S1'
  have fin := L.finitePowers_of_coded S2
  refine (congrArg (fun f : ι → ℂ => (projectiveRay ℂ '' Set.range fun n : ℕ => f ^ (n + 1)).Finite)
    ?_).mpr fin
  funext a
  simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨T, hT, hF⟩ := L.coded_closed g1
  have sc := L.scalar _ T hT (((), ((c, ((), ((b, a), ())), c)), ()))
  have e1 := hF (a, (b, c))
  dsimp only at e1 ⊢
  rw [e1, sc, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul, ← e1,
    gramRead_eq R proj hadj hmul, gramRead_eq R proj hadj hmul]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]

end StrandLibrary

end SymPlGH.Evaluation.Odd.Fine
