module

public import SymPlGH.Evaluation.Odd.Fine.LetterCutCrossings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Carrying a cut along a realization of words between two balanced word categories (Lemma 15.17)

See Lemmas 13.19 and 15.17.

Two families of letters `A`, `A'` on the same letters give two balanced word categories with the same words
(`wcast`). A **word bridge** (`WordBridge`) is a class of maps between words of the first category (the realizable
ones), closed under the operations of the monoidal dagger category, with a realization of each of its maps between
the same words of the second category: functorial, linear, monoidal on the nose, compatible with the adjoints,
and multiplying the read of the closed arrows by a positive scale.

* `WordBridge.frobenius`: a Frobenius algebra with a realizable product and unit is carried to a Frobenius algebra;
* `WordBridge.strand`: a strand component with a realizable product, unit and positions is carried to a strand
  component, its closure read multiplied by the scale (the power tables are scaled, so their rays are kept);
* `WordBridge.cutStrands`: a cut with a realizable passage `τ` is carried to a cut;
* `WordBridge.letterPassages`, `WordBridge.letterLaws`: passages of the strands through the letters with realizable
  passages are carried, and so are their laws on the letters, the scalar closed arrows of the second category being an
  input (`cutLetter_scalar` at a passing component); `CutLetterLaws.crossings` then gives the crossings of the carried
  cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains

attribute [local instance] StrandComponent.positionGroup

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} (A' : L → BimCat F')

/-- The same word in the second family of letters. -/
abbrev wcast (X : BalObj A) : BalObj A' := ⟨X.word⟩

variable (A) in
/-- **A realization of words between two balanced word categories** (Lemma 15.17): a class of
realizable maps closed under the operations, and their realizations between the same words, functorial, linear,
monoidal and compatible with the adjoints, multiplying the reads of the closed arrows by a positive scale. -/
structure WordBridge (R : PositiveRead (BalObj.monoidalDagger A)) (R' : PositiveRead (BalObj.monoidalDagger A')) where
  Nat : ∀ {X Y : BalObj A}, (X ⟶ Y) → Prop
  map : ∀ {X Y : BalObj A} (f : X ⟶ Y), Nat f → (wcast A' X ⟶ wcast A' Y)
  nat_id : ∀ X : BalObj A, Nat (𝟙 X)
  nat_comp : ∀ {X Y Z : BalObj A} {f : X ⟶ Y} {g : Y ⟶ Z}, Nat f → Nat g → Nat (f ≫ g)
  nat_zero : ∀ X Y : BalObj A, Nat (0 : X ⟶ Y)
  nat_add : ∀ {X Y : BalObj A} {f g : X ⟶ Y}, Nat f → Nat g → Nat (f + g)
  nat_smul : ∀ {X Y : BalObj A} (c : ℂ) {f : X ⟶ Y}, Nat f → Nat (c • f)
  nat_whiskerLeft : ∀ (X : BalObj A) {Y Y' : BalObj A} {f : Y ⟶ Y'}, Nat f → Nat (X ◁ f)
  nat_whiskerRight : ∀ {X X' : BalObj A} {f : X ⟶ X'} (Y : BalObj A), Nat f → Nat (f ▷ Y)
  nat_assoc : ∀ X Y Z : BalObj A, Nat (α_ X Y Z).hom
  nat_assoc_inv : ∀ X Y Z : BalObj A, Nat (α_ X Y Z).inv
  nat_leftUnitor : ∀ X : BalObj A, Nat (λ_ X).hom
  nat_leftUnitor_inv : ∀ X : BalObj A, Nat (λ_ X).inv
  nat_rightUnitor : ∀ X : BalObj A, Nat (ρ_ X).hom
  nat_rightUnitor_inv : ∀ X : BalObj A, Nat (ρ_ X).inv
  nat_adjoint : ∀ {X Y : BalObj A} {f : X ⟶ Y}, Nat f → Nat ((BalObj.monoidalDagger A).adjoint f)
  map_id : ∀ (X : BalObj A) (h : Nat (𝟙 X)), map (𝟙 X) h = 𝟙 _
  map_comp : ∀ {X Y Z : BalObj A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Nat f) (hg : Nat g) (h : Nat (f ≫ g)),
    map (f ≫ g) h = map f hf ≫ map g hg
  map_add : ∀ {X Y : BalObj A} {f g : X ⟶ Y} (hf : Nat f) (hg : Nat g) (h : Nat (f + g)),
    map (f + g) h = map f hf + map g hg
  map_smul : ∀ {X Y : BalObj A} (c : ℂ) {f : X ⟶ Y} (hf : Nat f) (h : Nat (c • f)), map (c • f) h = c • map f hf
  map_whiskerLeft : ∀ (X : BalObj A) {Y Y' : BalObj A} {f : Y ⟶ Y'} (hf : Nat f) (h : Nat (X ◁ f)),
    map (X ◁ f) h = wcast A' X ◁ map f hf
  map_whiskerRight : ∀ {X X' : BalObj A} {f : X ⟶ X'} (Y : BalObj A) (hf : Nat f) (h : Nat (f ▷ Y)),
    map (f ▷ Y) h = map f hf ▷ wcast A' Y
  map_assoc : ∀ (X Y Z : BalObj A) (h : Nat (α_ X Y Z).hom),
    map (α_ X Y Z).hom h = (α_ (wcast A' X) (wcast A' Y) (wcast A' Z)).hom
  map_assoc_inv : ∀ (X Y Z : BalObj A) (h : Nat (α_ X Y Z).inv),
    map (α_ X Y Z).inv h = (α_ (wcast A' X) (wcast A' Y) (wcast A' Z)).inv
  map_leftUnitor : ∀ (X : BalObj A) (h : Nat (λ_ X).hom), map (λ_ X).hom h = (λ_ (wcast A' X)).hom
  map_leftUnitor_inv : ∀ (X : BalObj A) (h : Nat (λ_ X).inv), map (λ_ X).inv h = (λ_ (wcast A' X)).inv
  map_rightUnitor : ∀ (X : BalObj A) (h : Nat (ρ_ X).hom), map (ρ_ X).hom h = (ρ_ (wcast A' X)).hom
  map_rightUnitor_inv : ∀ (X : BalObj A) (h : Nat (ρ_ X).inv), map (ρ_ X).inv h = (ρ_ (wcast A' X)).inv
  map_adjoint : ∀ {X Y : BalObj A} {f : X ⟶ Y} (hf : Nat f) (h : Nat ((BalObj.monoidalDagger A).adjoint f)),
    map ((BalObj.monoidalDagger A).adjoint f) h = (BalObj.monoidalDagger A').adjoint (map f hf)
  scale : ℝ
  scale_pos : 0 < scale
  read_map : ∀ (z : 𝟙_ (BalObj A) ⟶ 𝟙_ (BalObj A)) (h : Nat z), R'.read (map z h) = (scale : ℂ) * R.read z

namespace WordBridge

variable {A'} {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R')

/-- Equal realizable maps have equal realizations. -/
theorem map_eq {X Y : BalObj A} {f g : X ⟶ Y} (hf : B.Nat f) (hg : B.Nat g) (e : f = g) :
    B.map f hf = B.map g hg := by
  subst e
  rfl

/-! ### Folding a realized diagram into the realization of the diagram -/

theorem fold_comp {X Y Z : BalObj A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : B.Nat f) (hg : B.Nat g) :
    B.map f hf ≫ B.map g hg = B.map (f ≫ g) (B.nat_comp hf hg) :=
  (B.map_comp hf hg _).symm

theorem fold_comp_assoc {X Y Z : BalObj A} {W : BalObj A'} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : B.Nat f)
    (hg : B.Nat g) (k : wcast A' Z ⟶ W) :
    B.map f hf ≫ B.map g hg ≫ k = B.map (f ≫ g) (B.nat_comp hf hg) ≫ k := by
  rw [← Category.assoc, B.fold_comp]

theorem fold_whiskerLeft (X : BalObj A) {Y Y' : BalObj A} {f : Y ⟶ Y'} (hf : B.Nat f) :
    wcast A' X ◁ B.map f hf = B.map (X ◁ f) (B.nat_whiskerLeft X hf) :=
  (B.map_whiskerLeft X hf _).symm

theorem fold_whiskerRight {X X' : BalObj A} {f : X ⟶ X'} (Y : BalObj A) (hf : B.Nat f) :
    B.map f hf ▷ wcast A' Y = B.map (f ▷ Y) (B.nat_whiskerRight Y hf) :=
  (B.map_whiskerRight Y hf _).symm

theorem nat_tensorHom {X X' Y Y' : BalObj A} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : B.Nat f) (hg : B.Nat g) :
    B.Nat (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact B.nat_comp (B.nat_whiskerRight _ hf) (B.nat_whiskerLeft _ hg)

theorem fold_tensorHom {X X' Y Y' : BalObj A} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : B.Nat f) (hg : B.Nat g) :
    B.map f hf ⊗ₘ B.map g hg = B.map (f ⊗ₘ g) (B.nat_tensorHom hf hg) := by
  rw [MonoidalCategory.tensorHom_def, B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_comp]
  exact B.map_eq _ _ (MonoidalCategory.tensorHom_def f g).symm

theorem fold_id (X : BalObj A) : 𝟙 (wcast A' X) = B.map (𝟙 X) (B.nat_id X) := (B.map_id X _).symm

theorem fold_assoc (X Y Z : BalObj A) :
    (α_ (wcast A' X) (wcast A' Y) (wcast A' Z)).hom = B.map (α_ X Y Z).hom (B.nat_assoc X Y Z) :=
  (B.map_assoc X Y Z _).symm

theorem fold_assoc_inv (X Y Z : BalObj A) :
    (α_ (wcast A' X) (wcast A' Y) (wcast A' Z)).inv = B.map (α_ X Y Z).inv (B.nat_assoc_inv X Y Z) :=
  (B.map_assoc_inv X Y Z _).symm

theorem fold_leftUnitor (X : BalObj A) : (λ_ (wcast A' X)).hom = B.map (λ_ X).hom (B.nat_leftUnitor X) :=
  (B.map_leftUnitor X _).symm

theorem fold_leftUnitor_inv (X : BalObj A) :
    (λ_ (wcast A' X)).inv = B.map (λ_ X).inv (B.nat_leftUnitor_inv X) :=
  (B.map_leftUnitor_inv X _).symm

theorem fold_rightUnitor (X : BalObj A) : (ρ_ (wcast A' X)).hom = B.map (ρ_ X).hom (B.nat_rightUnitor X) :=
  (B.map_rightUnitor X _).symm

theorem fold_rightUnitor_inv (X : BalObj A) :
    (ρ_ (wcast A' X)).inv = B.map (ρ_ X).inv (B.nat_rightUnitor_inv X) :=
  (B.map_rightUnitor_inv X _).symm

theorem fold_adjoint {X Y : BalObj A} {f : X ⟶ Y} (hf : B.Nat f) :
    (BalObj.monoidalDagger A').adjoint (B.map f hf) =
      B.map ((BalObj.monoidalDagger A).adjoint f) (B.nat_adjoint hf) :=
  (B.map_adjoint hf _).symm

theorem fold_smul {X Y : BalObj A} (c : ℂ) {f : X ⟶ Y} (hf : B.Nat f) :
    c • B.map f hf = B.map (c • f) (B.nat_smul c hf) :=
  (B.map_smul c hf _).symm

theorem map_zero {X Y : BalObj A} (h : B.Nat (0 : X ⟶ Y)) : B.map (0 : X ⟶ Y) h = 0 := by
  rw [B.map_eq h (B.nat_smul 0 h) (zero_smul ℂ (0 : X ⟶ Y)).symm, B.map_smul 0 h, zero_smul]

theorem nat_sum {X Y : BalObj A} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) (hf : ∀ i, B.Nat (f i)) :
    B.Nat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact B.nat_zero X Y
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact B.nat_add (hf a) ih

theorem map_sum {X Y : BalObj A} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) (hf : ∀ i, B.Nat (f i))
    (h : B.Nat (∑ i ∈ s, f i)) : B.map (∑ i ∈ s, f i) h = ∑ i ∈ s, B.map (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact B.map_zero _
  | insert a s ha ih =>
    rw [B.map_eq h (B.nat_add (hf a) (B.nat_sum s f hf)) (Finset.sum_insert ha),
      B.map_add (hf a) (B.nat_sum s f hf), ih, Finset.sum_insert ha]

/-! ### Frobenius algebras -/

/-- **A Frobenius algebra with a realizable product and unit is carried to a Frobenius algebra.** -/
abbrev frobenius (P : FrobeniusAlgebra (BalObj.monoidalDagger A)) (hm : B.Nat P.mul) (hu : B.Nat P.unit) :
    FrobeniusAlgebra (BalObj.monoidalDagger A') where
  obj := wcast A' P.obj
  mul := B.map P.mul hm
  unit := B.map P.unit hu
  mul_assoc := by
    rw [B.fold_whiskerRight, B.fold_comp, B.fold_whiskerLeft, B.fold_comp, B.fold_assoc, B.fold_comp]
    exact B.map_eq _ _ P.mul_assoc
  unit_mul := by
    rw [B.fold_whiskerRight, B.fold_comp, B.fold_leftUnitor_inv, B.fold_comp, B.fold_id]
    exact B.map_eq _ _ P.unit_mul
  mul_unit := by
    rw [B.fold_whiskerLeft, B.fold_comp, B.fold_rightUnitor_inv, B.fold_comp, B.fold_id]
    exact B.map_eq _ _ P.mul_unit
  special := by
    rw [B.fold_adjoint, B.fold_comp, B.fold_id]
    exact B.map_eq _ _ P.special
  frobenius := by
    rw [B.fold_adjoint, B.fold_whiskerLeft, B.fold_whiskerRight, B.fold_assoc_inv, B.fold_comp, B.fold_comp,
      B.fold_comp]
    exact B.map_eq _ _ P.frobenius


/-! ### Strand components -/

/-- The rays of the powers of a table are those of the powers of any nonzero multiple of it. -/
theorem finite_rays_mul {α : Type} (c : ℂ) (hc : c ≠ 0) (f : α → ℂ)
    (hfin : (projectiveRay ℂ '' Set.range (fun n : ℕ => f ^ (n + 1))).Finite) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ => (fun x => c * f x) ^ (n + 1))).Finite := by
  have e : (fun n : ℕ => projectiveRay ℂ ((fun x => c * f x) ^ (n + 1))) =
      fun n : ℕ => projectiveRay ℂ (f ^ (n + 1)) := by
    funext n
    have h : (fun x => c * f x) ^ (n + 1) = c ^ (n + 1) • f ^ (n + 1) := by
      funext x
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [h, projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hc)]
  rw [← Set.range_comp] at hfin ⊢
  change (Set.range fun n : ℕ => projectiveRay ℂ ((fun x => c * f x) ^ (n + 1))).Finite
  rw [e]
  exact hfin

theorem read_fold {z : 𝟙_ (BalObj A) ⟶ 𝟙_ (BalObj A)} (h : B.Nat z) {z' : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A')}
    (e : z' = B.map z h) : R'.read z' = (B.scale : ℂ) * R.read z := by
  rw [e, B.read_map]

variable (P : FrobeniusAlgebra (BalObj.monoidalDagger A)) {ι : Type}

theorem nat_coev (hm : B.Nat P.mul) (hu : B.Nat P.unit) : B.Nat (letI := frobeniusPairing P; η_ P.obj P.obj) :=
  B.nat_comp hu (B.nat_adjoint hm)

theorem coev_frobenius (hm : B.Nat P.mul) (hu : B.Nat P.unit) :
    (letI := frobeniusPairing (B.frobenius P hm hu); η_ (B.frobenius P hm hu).obj (B.frobenius P hm hu).obj) =
      B.map (letI := frobeniusPairing P; η_ P.obj P.obj) (B.nat_coev P hm hu) := by
  change B.map P.unit hu ≫ (BalObj.monoidalDagger A').adjoint (B.map P.mul hm) = _
  rw [B.fold_adjoint, B.fold_comp]
  rfl

theorem closureRead_map (hm : B.Nat P.mul) (hu : B.Nat P.unit) {Y : P.obj ⟶ P.obj} (hY : B.Nat Y) :
    (letI := frobeniusPairing (B.frobenius P hm hu);
      closureRead R' (B.map Y hY : (B.frobenius P hm hu).obj ⟶ (B.frobenius P hm hu).obj)) =
      (B.scale : ℂ) * (letI := frobeniusPairing P; closureRead R Y) := by
  unfold closureRead
  rw [B.coev_frobenius P hm hu]
  refine B.read_fold (B.nat_comp (B.nat_coev P hm hu) (B.nat_comp (B.nat_whiskerRight _ hY)
    (B.nat_adjoint (B.nat_coev P hm hu)))) ?_
  rw [B.fold_adjoint, B.fold_whiskerRight, B.fold_comp, B.fold_comp]

theorem cupRead_map (hm : B.Nat P.mul) (hu : B.Nat P.unit) (Q : ι → (P.obj ⟶ P.obj)) (hQ : ∀ a, B.Nat (Q a))
    (a b : ι) :
    (letI := frobeniusPairing (B.frobenius P hm hu);
      cupRead R' (V := (B.frobenius P hm hu).obj) (fun a => B.map (Q a) (hQ a)) a b) =
      (B.scale : ℂ) * (letI := frobeniusPairing P; cupRead R Q a b) := by
  unfold cupRead
  rw [B.coev_frobenius P hm hu]
  refine B.read_fold (B.nat_comp (B.nat_coev P hm hu) (B.nat_comp (B.nat_tensorHom (hQ a) (hQ b))
    (B.nat_adjoint (B.nat_coev P hm hu)))) ?_
  rw [B.fold_adjoint, B.fold_tensorHom, B.fold_comp, B.fold_comp]

theorem gramRead_map (hm : B.Nat P.mul) (hu : B.Nat P.unit) (Q : ι → (P.obj ⟶ P.obj)) (hQ : ∀ a, B.Nat (Q a))
    (p : ι × ι × ι) :
    (letI := frobeniusPairing (B.frobenius P hm hu);
      gramRead R' (V := (B.frobenius P hm hu).obj) (fun a => B.map (Q a) (hQ a))
        ((BalObj.monoidalDagger A').adjoint (B.frobenius P hm hu).mul) p) =
      (B.scale : ℂ) * (letI := frobeniusPairing P;
        gramRead R Q ((BalObj.monoidalDagger A).adjoint P.mul) p) := by
  unfold gramRead
  rw [B.coev_frobenius P hm hu]
  have hd : B.Nat (Q p.1 ≫ (BalObj.monoidalDagger A).adjoint P.mul ≫ (Q p.2.1 ⊗ₘ Q p.2.2)) :=
    B.nat_comp (hQ _) (B.nat_comp (B.nat_adjoint hm) (B.nat_tensorHom (hQ _) (hQ _)))
  refine B.read_fold (B.nat_comp (B.nat_coev P hm hu) (B.nat_comp
    (B.nat_whiskerRight _ (B.nat_comp hd (B.nat_adjoint hd))) (B.nat_adjoint (B.nat_coev P hm hu)))) ?_
  change _ = B.map _ _
  rw [show (B.frobenius P hm hu).mul = B.map P.mul hm from rfl, B.fold_adjoint, B.fold_tensorHom, B.fold_comp,
    B.fold_comp, B.fold_adjoint, B.fold_comp, B.fold_whiskerRight, B.fold_adjoint, B.fold_comp, B.fold_comp]

/-- **A strand component with a realizable product, unit and positions is carried to a strand component**, its
closure read multiplied by the scale. -/
abbrev strand (K : StrandComponent R) (hm : B.Nat K.A.mul) (hu : B.Nat K.A.unit) (hp : ∀ a, B.Nat (K.proj a)) :
    StrandComponent R' where
  A := B.frobenius K.A hm hu
  ι := K.ι
  proj a := B.map (K.proj a) (hp a)
  vac := K.vac
  s := K.s
  d := B.scale * K.d
  s_pos := K.s_pos
  d_pos := mul_pos B.scale_pos K.d_pos
  adj a := by
    rw [B.fold_adjoint]
    exact B.map_eq _ _ (K.adj a)
  mul a b := by
    rw [B.fold_comp]
    by_cases e : a = b
    · subst e
      rw [ite_eq_left rfl]
      exact B.map_eq _ _ ((K.mul a a).trans (ite_eq_left rfl))
    · rw [ite_eq_right e, B.map_eq _ (B.nat_zero _ _) ((K.mul a b).trans (ite_eq_right e)), B.map_zero]
  sum := by
    rw [← B.map_sum Finset.univ _ hp (B.nat_sum Finset.univ _ hp), B.map_eq _ (B.nat_id _) K.sum, B.map_id]
  closure a := by
    rw [B.closureRead_map K.A hm hu (hp a), K.closure a]
    push_cast
    rfl
  exposed a := by
    change (BalObj.monoidalDagger A').adjoint (B.map K.A.mul hm) ≫ (B.map (K.proj a) (hp a) ▷ wcast A' K.A.obj) ≫
      B.map K.A.mul hm = _
    rw [B.fold_adjoint, B.fold_whiskerRight, B.fold_comp, B.fold_comp, B.fold_id, B.fold_smul]
    exact B.map_eq _ _ (K.exposed a)
  unit_vac := by
    change B.map K.A.unit hu ≫ B.map (K.proj K.vac) (hp K.vac) = B.map K.A.unit hu
    rw [B.fold_comp]
    exact B.map_eq _ _ K.unit_vac
  vacuum a := by
    change (BalObj.monoidalDagger A').adjoint (B.map K.A.mul hm) ≫
      (B.map (K.proj a) (hp a) ⊗ₘ B.map (K.proj K.vac) (hp K.vac)) ≫ B.map K.A.mul hm = _
    rw [B.fold_adjoint, B.fold_tensorHom, B.fold_comp, B.fold_comp, B.fold_smul]
    exact B.map_eq _ _ (K.vacuum a)
  powersU := by
    have e : (fun p : K.ι × K.ι => (letI := frobeniusPairing (B.frobenius K.A hm hu);
        cupRead R' (fun a => B.map (K.proj a) (hp a)) p.1 p.2)) =
        fun p => (B.scale : ℂ) * (letI := frobeniusPairing K.A; cupRead R K.proj p.1 p.2) :=
      funext fun p => B.cupRead_map K.A hm hu K.proj hp p.1 p.2
    rw [e]
    exact finite_rays_mul _ (by exact_mod_cast B.scale_pos.ne') _ K.powersU
  powersG := by
    have e : (fun p : K.ι × K.ι × K.ι => (letI := frobeniusPairing (B.frobenius K.A hm hu);
        gramRead R' (fun a => B.map (K.proj a) (hp a))
          ((BalObj.monoidalDagger A').adjoint (B.frobenius K.A hm hu).mul) p)) =
        fun p => (B.scale : ℂ) * (letI := frobeniusPairing K.A;
          gramRead R K.proj ((BalObj.monoidalDagger A).adjoint K.A.mul) p) :=
      funext fun p => B.gramRead_map K.A hm hu K.proj hp p
    rw [e]
    exact finite_rays_mul _ (by exact_mod_cast B.scale_pos.ne') _ K.powersG
  powersZ := by
    have e : (fun a : K.ι => ∑ b, ∑ c, (letI := frobeniusPairing (B.frobenius K.A hm hu);
        gramRead R' (fun a => B.map (K.proj a) (hp a))
          ((BalObj.monoidalDagger A').adjoint (B.frobenius K.A hm hu).mul) (c, a, b)) *
        (letI := frobeniusPairing (B.frobenius K.A hm hu);
        gramRead R' (fun a => B.map (K.proj a) (hp a))
          ((BalObj.monoidalDagger A').adjoint (B.frobenius K.A hm hu).mul) (c, b, a))) =
        fun a => ((B.scale : ℂ) * (B.scale : ℂ)) * ∑ b, ∑ c,
          (letI := frobeniusPairing K.A; gramRead R K.proj ((BalObj.monoidalDagger A).adjoint K.A.mul) (c, a, b)) *
          (letI := frobeniusPairing K.A; gramRead R K.proj ((BalObj.monoidalDagger A).adjoint K.A.mul) (c, b, a)) := by
      funext a
      simp only [B.gramRead_map K.A hm hu K.proj hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e]
    have hs : (B.scale : ℂ) ≠ 0 := by exact_mod_cast B.scale_pos.ne'
    exact finite_rays_mul _ (mul_ne_zero hs hs) _ K.powersZ

theorem strand_proj (K : StrandComponent R) (hm : B.Nat K.A.mul) (hu : B.Nat K.A.unit)
    (hp : ∀ a, B.Nat (K.proj a)) (a : K.ι) : (B.strand K hm hu hp).proj a = B.map (K.proj a) (hp a) := rfl

theorem strand_A (K : StrandComponent R) (hm : B.Nat K.A.mul) (hu : B.Nat K.A.unit)
    (hp : ∀ a, B.Nat (K.proj a)) : (B.strand K hm hu hp).A = B.frobenius K.A hm hu := rfl


/-! ### Cuts -/

/-- **A cut with realizable products, units, positions and passage `τ` is carried to a cut.** -/
def cutStrands (K : CutStrands R) (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit)
    (hpR : ∀ a, B.Nat (K.KR.proj a)) (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit)
    (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ) : CutStrands R' where
  KR := B.strand K.KR hmR huR hpR
  KL := B.strand K.KL hmL huL hpL
  τ := B.map K.τ hτ
  τ_unitary := by
    rw [B.fold_adjoint, B.fold_comp]
    exact (B.map_eq _ (B.nat_id _) K.τ_unitary).trans (B.map_id _ _)
  τ_cov g h := by
    rw [B.fold_tensorHom, B.fold_tensorHom, B.fold_comp, B.fold_comp]
    exact B.map_eq _ _ (K.τ_cov g h)

theorem cutStrands_τ (K : CutStrands R) (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit)
    (hpR : ∀ a, B.Nat (K.KR.proj a)) (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit)
    (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ) :
    (B.cutStrands K hmR huR hpR hmL huL hpL hτ).τ = B.map K.τ hτ := rfl

/-! ### Passages through the letters -/

section Detector

variable (Z : BalObj A) (lp : ∀ l, Z ⊗ letterObj A l ⟶ letterObj A l ⊗ Z) (hlp : ∀ l, B.Nat (lp l))

/-- The realized passages through the letters. -/
abbrev mapLp (l : L) : wcast A' Z ⊗ letterObj A' l ⟶ letterObj A' l ⊗ wcast A' Z := B.map (lp l) (hlp l)

theorem nat_cablePass' {U W : BalObj A} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z} (ha : B.Nat a) (hb : B.Nat b) :
    B.Nat (cablePass' a b) :=
  B.nat_comp (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_whiskerRight _ ha) (B.nat_comp (B.nat_assoc _ _ _)
    (B.nat_comp (B.nat_whiskerLeft _ hb) (B.nat_assoc_inv _ _ _))))

theorem fold_cablePass' {U W : BalObj A} {a : Z ⊗ U ⟶ U ⊗ Z} {b : Z ⊗ W ⟶ W ⊗ Z} (ha : B.Nat a) (hb : B.Nat b) :
    cablePass' (Z := wcast A' Z) (U := wcast A' U) (W := wcast A' W) (B.map a ha) (B.map b hb) =
      B.map (cablePass' a b) (B.nat_cablePass' Z ha hb) := by
  unfold cablePass'
  rw [B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_assoc_inv, B.fold_assoc, B.fold_assoc_inv, B.fold_comp,
    B.fold_comp, B.fold_comp, B.fold_comp]

include hlp in
theorem nat_wordPass : ∀ w : Word L, B.Nat (wordPass Z lp w)
  | .empty => B.nat_comp (B.nat_rightUnitor _) (B.nat_leftUnitor_inv _)
  | .letter l => hlp l
  | .tensor U W => B.nat_cablePass' Z (nat_wordPass U) (nat_wordPass W)

theorem map_wordPass : ∀ w : Word L,
    wordPass (wcast A' Z) (B.mapLp Z lp hlp) w = B.map (wordPass Z lp w) (B.nat_wordPass Z lp hlp w)
  | .empty => by
    change (ρ_ (wcast A' Z)).hom ≫ (λ_ (wcast A' Z)).inv = _
    rw [B.fold_rightUnitor, B.fold_leftUnitor_inv, B.fold_comp]
    rfl
  | .letter l => rfl
  | .tensor U W => by
    change cablePass' (wordPass (wcast A' Z) (B.mapLp Z lp hlp) U) (wordPass (wcast A' Z) (B.mapLp Z lp hlp) W) = _
    rw [map_wordPass U, map_wordPass W]
    exact B.fold_cablePass' Z (U := ⟨U⟩) (W := ⟨W⟩) _ _

variable (hu : ∀ l, (BalObj.monoidalDagger A).adjoint (lp l) ≫ lp l = 𝟙 _)
  (hu' : ∀ l, lp l ≫ (BalObj.monoidalDagger A).adjoint (lp l) = 𝟙 _)

include hu in
theorem mapLp_unitary (l : L) :
    (BalObj.monoidalDagger A').adjoint (B.mapLp Z lp hlp l) ≫ B.mapLp Z lp hlp l = 𝟙 _ := by
  rw [B.fold_adjoint, B.fold_comp]
  exact (B.map_eq _ (B.nat_id _) (hu l)).trans (B.map_id _ _)

include hu' in
theorem mapLp_unitary' (l : L) :
    B.mapLp Z lp hlp l ≫ (BalObj.monoidalDagger A').adjoint (B.mapLp Z lp hlp l) = 𝟙 _ := by
  rw [B.fold_adjoint, B.fold_comp]
  exact (B.map_eq _ (B.nat_id _) (hu' l)).trans (B.map_id _ _)

/-- The realized detector. -/
abbrev mapDetector : DetectorPassage (BalObj.monoidalDagger A') :=
  wordDetector (wcast A' Z) (B.mapLp Z lp hlp) (B.mapLp_unitary Z lp hlp hu) (B.mapLp_unitary' Z lp hlp hu')

include hlp in
theorem nat_detPass (T : BalObj A) : B.Nat ((wordDetector Z lp hu hu').pass T) := B.nat_wordPass Z lp hlp T.word

theorem mapDetector_pass (T : BalObj A) :
    (B.mapDetector Z lp hlp hu hu').pass (wcast A' T) =
      B.map ((wordDetector Z lp hu hu').pass T) (B.nat_detPass Z lp hlp hu hu' T) :=
  B.map_wordPass Z lp hlp T.word

theorem natural_map {T T' : BalObj A} {f : T ⟶ T'} (hf : B.Nat f) (h : (wordDetector Z lp hu hu').Natural f) :
    (B.mapDetector Z lp hlp hu hu').Natural (B.map f hf) := by
  unfold DetectorPassage.Natural at h ⊢
  dsimp only [mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.map_wordPass, B.fold_whiskerLeft, B.fold_whiskerRight, B.fold_comp, B.fold_comp]
  exact B.map_eq _ _ h

theorem unitFlip_map {e : 𝟙_ (BalObj A) ⟶ Z} (he : B.Nat e) (T : BalObj A)
    (h : (wordDetector Z lp hu hu').UnitFlip e T) :
    (B.mapDetector Z lp hlp hu hu').UnitFlip (B.map e he) (wcast A' T) := by
  unfold DetectorPassage.UnitFlip at h ⊢
  dsimp only [mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.fold_whiskerRight, B.fold_leftUnitor_inv, B.fold_whiskerLeft, B.fold_rightUnitor_inv,
    B.fold_comp, B.fold_comp, B.fold_comp]
  exact B.map_eq _ _ h

theorem endoFlip_map {e : Z ⟶ Z} (he : B.Nat e) (T : BalObj A)
    (h : (wordDetector Z lp hu hu').EndoFlip e T) :
    (B.mapDetector Z lp hlp hu hu').EndoFlip (B.map e he) (wcast A' T) := by
  unfold DetectorPassage.EndoFlip at h ⊢
  dsimp only [mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_comp, B.fold_comp]
  exact B.map_eq _ _ h

theorem mulFlip_map {m : Z ⊗ Z ⟶ Z} (hm : B.Nat m) (T : BalObj A)
    (h : (wordDetector Z lp hu hu').MulFlip m T) :
    (B.mapDetector Z lp hlp hu hu').MulFlip (B.map m hm) (wcast A' T) := by
  unfold DetectorPassage.MulFlip DetectorPassage.cablePass at h ⊢
  dsimp only [mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_whiskerLeft, B.fold_whiskerRight,
    B.fold_assoc, B.fold_assoc_inv, B.fold_assoc, B.fold_comp, B.fold_comp, B.fold_comp, B.fold_comp, B.fold_comp,
    B.fold_comp]
  exact B.map_eq _ _ h

theorem monodromy_map {g : Z ⊗ Z ⟶ Z ⊗ Z} (hg : B.Nat g)
    (h : g ≫ (wordDetector Z lp hu hu').pass Z ≫ (wordDetector Z lp hu hu').pass Z = g) :
    B.map g hg ≫ (B.mapDetector Z lp hlp hu hu').pass (wcast A' Z) ≫
      (B.mapDetector Z lp hlp hu hu').pass (wcast A' Z) = B.map g hg := by
  dsimp only [mapDetector, wordDetector] at h ⊢
  rw [B.map_wordPass, B.fold_comp, B.fold_comp]
  exact B.map_eq _ _ h

end Detector


/-! ### The crossings of a carried cut -/

section Cut

variable (K : CutStrands R) (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)
  (P : CutLetterPassages K) (hlp : ∀ p l, B.Nat (P.lp p l))

/-- **The passages of the strands of a carried cut through the letters**: the realized passages. -/
def letterPassages : CutLetterPassages (B.cutStrands K hmR huR hpR hmL huL hpL hτ) where
  lp p l := match p with
    | true => B.mapLp K.KR.A.obj (P.lp true) (hlp true) l
    | false => B.mapLp K.KL.A.obj (P.lp false) (hlp false) l
  unitary p l := match p with
    | true => B.mapLp_unitary K.KR.A.obj (P.lp true) (hlp true) (P.unitary true) l
    | false => B.mapLp_unitary K.KL.A.obj (P.lp false) (hlp false) (P.unitary false) l
  unitary' p l := match p with
    | true => B.mapLp_unitary' K.KR.A.obj (P.lp true) (hlp true) (P.unitary' true) l
    | false => B.mapLp_unitary' K.KL.A.obj (P.lp false) (hlp false) (P.unitary' false) l

theorem letterPassages_detector_true :
    (B.letterPassages K hmR huR hpR hmL huL hpL hτ P hlp).detector true =
      B.mapDetector K.KR.A.obj (P.lp true) (hlp true) (P.unitary true) (P.unitary' true) := rfl

theorem letterPassages_detector_false :
    (B.letterPassages K hmR huR hpR hmL huL hpL hτ P hlp).detector false =
      B.mapDetector K.KL.A.obj (P.lp false) (hlp false) (P.unitary false) (P.unitary' false) := rfl

/-- **The laws of a carried cut on the letters** (Lemma 15.17): all laws but the scalar closed arrows
are carried; those of the second category are an input. -/
theorem letterLaws (h : CutLetterLaws P)
    (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ P hlp).detector p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _) :
    CutLetterLaws (B.letterPassages K hmR huR hpR hmL huL hpL hτ P hlp) where
  twist := (B.mapDetector_pass K.KL.A.obj (P.lp false) (hlp false) (P.unitary false) (P.unitary' false)
    K.KR.A.obj).trans (B.map_eq _ hτ h.twist)
  twistBack := (B.mapDetector_pass K.KR.A.obj (P.lp true) (hlp true) (P.unitary true) (P.unitary' true)
    K.KL.A.obj).trans ((B.map_eq _ (B.nat_adjoint hτ) h.twistBack).trans (B.map_adjoint hτ _))
  natMul p p' := by
    cases p <;> cases p'
    · exact B.natural_map _ _ _ _ _ hmL (h.natMul false false)
    · exact B.natural_map _ _ _ _ _ hmR (h.natMul false true)
    · exact B.natural_map _ _ _ _ _ hmL (h.natMul true false)
    · exact B.natural_map _ _ _ _ _ hmR (h.natMul true true)
  natUnit p p' := by
    cases p <;> cases p'
    · exact B.natural_map _ _ _ _ _ huL (h.natUnit false false)
    · exact B.natural_map _ _ _ _ _ huR (h.natUnit false true)
    · exact B.natural_map _ _ _ _ _ huL (h.natUnit true false)
    · exact B.natural_map _ _ _ _ _ huR (h.natUnit true true)
  natProj p p' g := by
    cases p <;> cases p'
    · exact B.natural_map _ _ _ _ _ (hpL g) (h.natProj false false g)
    · exact B.natural_map _ _ _ _ _ (hpR g) (h.natProj false true g)
    · exact B.natural_map _ _ _ _ _ (hpL g) (h.natProj true false g)
    · exact B.natural_map _ _ _ _ _ (hpR g) (h.natProj true true g)
  braid p p' l := by
    cases p <;> cases p'
    · exact B.natural_map _ _ _ _ _ (hlp false l) (h.braid false false l)
    · exact B.natural_map _ _ _ _ _ (hlp true l) (h.braid false true l)
    · exact B.natural_map _ _ _ _ _ (hlp false l) (h.braid true false l)
    · exact B.natural_map _ _ _ _ _ (hlp true l) (h.braid true true l)
  flipUnit p l := by
    cases p
    · exact B.unitFlip_map _ _ _ _ _ huL (letterObj A l) (h.flipUnit false l)
    · exact B.unitFlip_map _ _ _ _ _ huR (letterObj A l) (h.flipUnit true l)
  flipMul p l := by
    cases p
    · exact B.mulFlip_map _ _ _ _ _ hmL (letterObj A l) (h.flipMul false l)
    · exact B.mulFlip_map _ _ _ _ _ hmR (letterObj A l) (h.flipMul true l)
  flipVac p l := by
    cases p
    · exact B.endoFlip_map _ _ _ _ _ (hpL _) (letterObj A l) (h.flipVac false l)
    · exact B.endoFlip_map _ _ _ _ _ (hpR _) (letterObj A l) (h.flipVac true l)
  vacuumLeft p := by
    cases p
    · have e := B.monodromy_map K.KL.A.obj (P.lp false) (hlp false) (P.unitary false) (P.unitary' false)
        (B.nat_whiskerRight _ (hpL K.KL.vac)) (h.vacuumLeft false)
      rw [B.map_whiskerRight _ (hpL K.KL.vac)] at e
      exact e
    · have e := B.monodromy_map K.KR.A.obj (P.lp true) (hlp true) (P.unitary true) (P.unitary' true)
        (B.nat_whiskerRight _ (hpR K.KR.vac)) (h.vacuumLeft true)
      rw [B.map_whiskerRight _ (hpR K.KR.vac)] at e
      exact e
  vacuumRight p := by
    cases p
    · have e := B.monodromy_map K.KL.A.obj (P.lp false) (hlp false) (P.unitary false) (P.unitary' false)
        (B.nat_whiskerLeft _ (hpL K.KL.vac)) (h.vacuumRight false)
      rw [B.map_whiskerLeft _ (hpL K.KL.vac)] at e
      exact e
    · have e := B.monodromy_map K.KR.A.obj (P.lp true) (hlp true) (P.unitary true) (P.unitary' true)
        (B.nat_whiskerLeft _ (hpR K.KR.vac)) (h.vacuumRight true)
      rw [B.map_whiskerLeft _ (hpR K.KR.vac)] at e
      exact e
  scalar := hscalar

end Cut

end WordBridge

end SymPlGH.Evaluation.Odd.Fine
