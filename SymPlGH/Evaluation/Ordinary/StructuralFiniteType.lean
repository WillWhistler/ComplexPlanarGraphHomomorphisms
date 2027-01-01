module

public import SymPlGH.Evaluation.Ordinary.ClassPlacement
public import SymPlGH.Evaluation.Ordinary.StructuralAlphabet
public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Finite raw type of the structural alphabet

Section 17: every generated
map of the structural alphabet of an ordinary sheet at the normal form, read
on the flat ports of its words, is placed in the class library
(`exists_placed_read`); hence finite raw type of the physical table gives
finitely many rays of the generated maps between any two words
(`structural_finiteRawType`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The number of letters of a word in one letter. -/
def wlen : Word Unit → ℕ
  | .empty => 0
  | .letter _ => 1
  | .tensor X Y => wlen X + wlen Y

/-- The coordinates of a word as its flat ports. -/
def flat (n : ℕ) : ∀ W : Word Unit, Index (fun _ : Unit => n) W ≃ (Fin (wlen W) → Fin n)
  | .empty => Equiv.ofUnique Unit (Fin 0 → Fin n)
  | .letter _ => (Equiv.funUnique (Fin 1) (Fin n)).symm
  | .tensor X Y => ((flat n X).prodCongr (flat n Y)).trans (Fin.appendEquiv (wlen X) (wlen Y))

/-- A matrix between words read on flat ports. -/
def rectOf (n : ℕ) {X Y : Word Unit} (A : Matrix (Index (fun _ : Unit => n) Y)
    (Index (fun _ : Unit => n) X) ℂ) : Matrix (Fin (wlen Y) → Fin n) (Fin (wlen X) → Fin n) ℂ :=
  A.submatrix (flat n Y).symm (flat n X).symm

/-- The rectangular form of a product is the product of the rectangular forms. -/
theorem rectOf_mul (n : ℕ) {X Y Z : Word Unit} (A : Matrix (Index (fun _ : Unit => n) Y)
    (Index (fun _ : Unit => n) X) ℂ) (B : Matrix (Index (fun _ : Unit => n) Z)
    (Index (fun _ : Unit => n) Y) ℂ) : rectOf n (B * A) = rectOf n B * rectOf n A := by
  unfold rectOf
  rw [Matrix.submatrix_mul_equiv]

/-- The rectangular form of an adjoint is the adjoint of the rectangular form. -/
theorem rectOf_conjTranspose (n : ℕ) {X Y : Word Unit} (A : Matrix (Index (fun _ : Unit => n) Y)
    (Index (fun _ : Unit => n) X) ℂ) : rectOf n Aᴴ = ((rectOf n A).map star)ᵀ := by
  ext y x
  rfl

/-- The rectangular form of a Kronecker product is the Kronecker product of the rectangular forms,
    reindexed by `Fin.appendEquiv`. -/
theorem rectOf_kronecker (n : ℕ) {X Y Z W : Word Unit} (A : Matrix (Index (fun _ : Unit => n) Y)
    (Index (fun _ : Unit => n) X) ℂ) (B : Matrix (Index (fun _ : Unit => n) W)
    (Index (fun _ : Unit => n) Z) ℂ) :
    rectOf n (X := .tensor X Z) (Y := .tensor Y W) (A ⊗ₖ B) =
      (rectOf n A ⊗ₖ rectOf n B).submatrix (Fin.appendEquiv (wlen Y) (wlen W)).symm
        (Fin.appendEquiv (wlen X) (wlen Z)).symm := by
  ext y x
  rfl

/-- The rectangular form of the identity is the identity. -/
theorem rectOf_one (n : ℕ) (X : Word Unit) :
    rectOf n (X := X) (Y := X) 1 = 1 := by
  unfold rectOf
  exact Matrix.submatrix_one_equiv _

/-- A coordinate equivalence that is the identity on flat ports reads as a
retyped identity. -/
theorem rectOf_ofEquiv (n : ℕ) {X Y : Word Unit}
    (e : Index (fun _ : Unit => n) X ≃ Index (fun _ : Unit => n) Y) (h : wlen X = wlen Y)
    (he : ∀ x, flat n Y (e ((flat n X).symm x)) = x ∘ Fin.cast h.symm) :
    rectOf n (ofEquiv e) =
      (1 : Matrix (Fin (wlen X) → Fin n) (Fin (wlen X) → Fin n) ℂ).submatrix
        (fun y : Fin (wlen Y) → Fin n => y ∘ Fin.cast h) id := by
  ext y x
  simp only [rectOf, submatrix_apply, ofEquiv_apply, Matrix.one_apply, id]
  have key : ((flat n Y).symm y = e ((flat n X).symm x)) ↔ y ∘ Fin.cast h = x := by
    rw [Equiv.symm_apply_eq, he]
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  simp only [key]

/-- Flattening an index of a tensor word appends the flattened parts. -/
theorem flat_tensor (n : ℕ) (X Y : Word Unit) (u : Index (fun _ : Unit => n) X)
    (v : Index (fun _ : Unit => n) Y) :
    flat n (.tensor X Y) (u, v) = (Fin.append (flat n X u) (flat n Y v) :
      Fin (wlen X + wlen Y) → Fin n) :=
  rfl

/-- Flattening commutes with the associator. -/
theorem flat_assoc (n : ℕ) (X Y Z : Word Unit) (x : Fin (wlen (.tensor (.tensor X Y) Z)) → Fin n) :
    flat n (.tensor X (.tensor Y Z)) (Equiv.prodAssoc _ _ _ ((flat n (.tensor (.tensor X Y) Z)).symm x)) =
      x ∘ Fin.cast (Nat.add_assoc (wlen X) (wlen Y) (wlen Z)).symm := by
  obtain ⟨⟨⟨u, v⟩, w⟩, rfl⟩ : ∃ t, flat n (.tensor (.tensor X Y) Z) t = x := ⟨_, Equiv.apply_symm_apply _ x⟩
  rw [Equiv.symm_apply_apply]
  show Fin.append (flat n X u) (Fin.append (flat n Y v) (flat n Z w)) =
    Fin.append (Fin.append (flat n X u) (flat n Y v)) (flat n Z w) ∘ Fin.cast _
  rw [Fin.append_assoc]
  funext i
  simp

/-- Flattening commutes with the left unitor. -/
theorem flat_unitL (n : ℕ) (X : Word Unit) (x : Fin (wlen (.tensor .empty X)) → Fin n) :
    flat n X (Equiv.uniqueProd _ Unit ((flat n (.tensor .empty X)).symm x)) =
      x ∘ Fin.cast (Nat.zero_add (wlen X)).symm := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ t, flat n (.tensor .empty X) t = x := ⟨_, Equiv.apply_symm_apply _ x⟩
  rw [Equiv.symm_apply_apply]
  funext i
  show flat n X v i = Fin.append (m := 0) (flat n .empty u) (flat n X v) (Fin.cast _ i)
  have e : Fin.cast (Nat.zero_add (wlen X)).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
  rw [e]
  exact (Fin.append_right (flat n Word.empty u) (flat n X v) i).symm

/-- Flattening commutes with the right unitor. -/
theorem flat_unitR (n : ℕ) (X : Word Unit) (x : Fin (wlen (.tensor X .empty)) → Fin n) :
    flat n X (Equiv.prodUnique _ Unit ((flat n (.tensor X .empty)).symm x)) =
      x ∘ Fin.cast (Nat.add_zero (wlen X)).symm := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ t, flat n (.tensor X .empty) t = x := ⟨_, Equiv.apply_symm_apply _ x⟩
  rw [Equiv.symm_apply_apply]
  funext i
  show flat n X u i = Fin.append (n := 0) (flat n X u) (flat n .empty v) (Fin.cast _ i)
  have e : Fin.cast (Nat.add_zero (wlen X)).symm i = Fin.castAdd 0 i := Fin.ext (by simp)
  rw [e]
  exact (Fin.append_left (flat n X u) (flat n Word.empty v) i).symm

/-- On the left part, the operator contour reads `x` in reverse order: position `i` gives `x
    (Fin.rev i)`. -/
theorem contour_left {a b : ℕ} {α : Type} (x : Fin a → α) (y : Fin b → α) (i : Fin a) :
    TwoSorted.operatorContour x y (Fin.castAdd b i) = x (Fin.rev i) :=
  Fin.append_left _ _ i

/-- On the right part, the operator contour reads `y` in order: position `j` gives `y j`. -/
theorem contour_right {a b : ℕ} {α : Type} (x : Fin a → α) (y : Fin b → α) (j : Fin b) :
    TwoSorted.operatorContour x y (Fin.natAdd a j) = y j :=
  Fin.append_right _ _ j

section Placement

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- Divide the normalized read by a nonzero scalar. -/
def unscale {a b : ℕ} {A : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ} {c : ℂ} (hc : c ≠ 0)
    (F : PR (c • A)) : PR A where
  table := F.table
  actual := F.actual
  scale := F.scale * c
  nonzero := mul_ne_zero F.nonzero hc
  read := by rw [F.read, smul_smul]

/-- Complex conjugation of a placement. -/
def conjPlace
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    {a b : ℕ} {A : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ} (F : PR A) :
    PR (A.map star) where
  table := F.table.map star
  actual := hstar _ _ F.actual
  scale := star F.scale
  nonzero := star_ne_zero.mpr F.nonzero
  read := by
    ext y x
    have := congrArg (fun M : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ => M y x) F.read
    simp only [Matrix.map_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [this, star_mul]
    ring

/-- A placement from an actual boundary tensor read as a rectangle. -/
def boundaryPlace {a b : ℕ} (f : (Fin (a + b) → Fin n) → ℂ) (hf : f ∈ Lib.values (a + b)) :
    PR (ordinaryRectangularTable f) where
  table := ordinaryRectangularTable f
  actual := Lib.rectangular_of_boundary f hf
  scale := 1
  nonzero := one_ne_zero
  read := by
    ext y x
    simp

variable (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
  (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)

/-- The unit as a rectangle with no input and one output. -/
def unitPlace : PR (Matrix.of fun (_ : Fin 1 → Fin n) (_ : Fin 0 → Fin n) => (1 : ℂ)) :=
  (boundaryPlace (a := 0) (b := 1) (fun _ => 1) hunit).congr (by
    ext y x
    rfl)

/-- The empty identity, from the unit and its transpose. -/
def emptyPlace (hn : 0 < n) : PR (1 : Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) ℂ) := by
  refine unscale (c := (n : ℂ)) (by exact_mod_cast hn.ne') ?_
  refine ((unitPlace hunit).series (unitPlace hunit).transpose).congr ?_
  ext y x
  have : y = x := Subsingleton.elim _ _
  subst this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one,
    nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]

/-- The wire as a rectangle with one input and one output. -/
def wirePlace : PR (1 : Matrix (Fin 1 → Fin n) (Fin 1 → Fin n) ℂ) :=
  (boundaryPlace (a := 1) (b := 1) _ hwire).congr (by
    ext y x
    have e1 : TwoSorted.operatorContour x y 1 = y 0 := contour_right x y 0
    have e0 : TwoSorted.operatorContour x y 0 = x 0 := contour_left x y 0
    show (if TwoSorted.operatorContour x y 1 = TwoSorted.operatorContour x y 0 then (1 : ℂ) else 0) =
      (1 : Matrix (Fin 1 → Fin n) (Fin 1 → Fin n) ℂ) y x
    rw [e1, e0, Matrix.one_apply]
    have iff : y 0 = x 0 ↔ y = x :=
      ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h, fun e => congrFun e 0⟩
    simp only [iff])

/-- The identity on `k` flat ports. -/
def idPlace (hn : 0 < n) : ∀ k : ℕ, PR (1 : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ)
  | 0 => emptyPlace hunit hn
  | k + 1 => ((idPlace hn k).parallel (wirePlace hwire)).congr (by
      rw [Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv _)

/-- A retyped identity. -/
def castPlace (hn : 0 < n) {a b : ℕ} (h : a = b) :
    PR ((1 : Matrix (Fin a → Fin n) (Fin a → Fin n) ℂ).submatrix
      (fun y : Fin b → Fin n => y ∘ Fin.cast h) id) :=
  ((idPlace hunit hwire hn a).castArity rfl h).congr (by
    ext y x
    rfl)

end Placement

section Structural

variable {n : ℕ} (D : TriangleData n) {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- COPY placed from its gadget. -/
def copyPlace
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3) :
    PR (rectOf n (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
      ((structuralAlphabet D).read StructuralGen.copy)) :=
  (boundaryPlace (a := 1) (b := 2) _ hcopy).congr (by
    ext y x
    have e0 : TwoSorted.operatorContour x y 0 = x 0 := contour_left x y 0
    have e1 : TwoSorted.operatorContour x y 1 = y 0 := contour_right x y 0
    have e2 : TwoSorted.operatorContour x y 2 = y 1 := contour_right x y 1
    show (if TwoSorted.operatorContour x y 1 = TwoSorted.operatorContour x y 0 ∧
        TwoSorted.operatorContour x y 2 = TwoSorted.operatorContour x y 0 then (1 : ℂ) else 0) =
      (if y 0 = x 0 ∧ y 1 = x 0 then 1 else 0)
    rw [e0, e1, e2])

/-- The unit placed from its gadget. -/
def unitStructPlace (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1) :
    PR (rectOf n (X := .empty) (Y := .letter ())
      ((structuralAlphabet D).read StructuralGen.unit)) :=
  (unitPlace hunit).congr (by
    ext y x
    rfl)

/-- The four-cycle placed from its gadget. -/
def fourPlace (hn : 0 < n)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4) :
    PR (rectOf n (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      ((structuralAlphabet D).read StructuralGen.four)) := by
  refine unscale (c := (n : ℂ)) (by exact_mod_cast hn.ne')
    ((boundaryPlace (a := 2) (b := 2) _ hfour).congr ?_)
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = x 1 := contour_left x y 0
  have e1 : TwoSorted.operatorContour x y 1 = x 0 := contour_left x y 1
  have e2 : TwoSorted.operatorContour x y 2 = y 0 := contour_right x y 0
  have e3 : TwoSorted.operatorContour x y 3 = y 1 := contour_right x y 1
  let c := TwoSorted.operatorContour x y
  show D.H (c 2) (c 3) * D.H (c 1) (c 0) * star (D.H (c 2) (c 1)) * star (D.H (c 3) (c 0)) =
    (n : ℂ) * (D.H (y 0) (y 1) * D.H (x 0) (x 1) * star (D.H (y 0) (x 0)) *
      star (D.H (y 1) (x 1)) / n)
  simp only [c]
  rw [e0, e1, e2, e3]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn']

/-- **Every generated map of the structural alphabet is placed**, read on flat
ports, in a library holding the wire, the unit, COPY and the four-cycle and
closed under conjugation. -/
theorem exists_placed_read (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    {X Y : Word Unit} (d : Diagram (structuralAlphabet D).Gen X Y) :
    Nonempty (PR (rectOf n ((structuralAlphabet D).read' d))) := by
  induction d with
  | gen g =>
    cases g with
    | copy => exact ⟨copyPlace D hcopy⟩
    | unit => exact ⟨unitStructPlace D hunit⟩
    | four => exact ⟨fourPlace D hn hfour⟩
  | id X =>
    exact ⟨(idPlace hunit hwire hn (wlen X)).congr (rectOf_one n X).symm⟩
  | assoc X Y Z =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_assoc (wlen X) (wlen Y) (wlen Z))).congr
      (rectOf_ofEquiv n _ _ (flat_assoc n X Y Z)).symm⟩
  | unitL X =>
    exact ⟨(castPlace hunit hwire hn (Nat.zero_add (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitL n X)).symm⟩
  | unitR X =>
    exact ⟨(castPlace hunit hwire hn (Nat.add_zero (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitR n X)).symm⟩
  | comp g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.series Fh).congr (rectOf_mul n _ _).symm⟩
  | tensor g h ihg ihh =>
    obtain ⟨Fg⟩ := ihg
    obtain ⟨Fh⟩ := ihh
    exact ⟨(Fg.parallel Fh).congr (rectOf_kronecker n _ _).symm⟩
  | adjoint g ih =>
    obtain ⟨F⟩ := ih
    exact ⟨(conjPlace hstar F).transpose.congr (rectOf_conjTranspose n _).symm⟩

/-- The flat boundary tensor of a matrix between words. -/
def flatTensor (n : ℕ) (X Y : Word Unit) :
    Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ →ₗ[ℂ]
      ((Fin (wlen X + wlen Y) → Fin n) → ℂ) where
  toFun A := ordinaryRectangularTensor (rectOf n A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flattening tensor indices is injective. -/
theorem flatTensor_injective (n : ℕ) (X Y : Word Unit) : Function.Injective (flatTensor n X Y) := by
  intro A B h
  ext i j
  have := congrFun h (TwoSorted.operatorContour (flat n X j) (flat n Y i))
  change ordinaryRectangularTensor (rectOf n A) _ = ordinaryRectangularTensor (rectOf n B) _ at this
  rw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour] at this
  simpa [rectOf] using this

end Structural

section ClassLibrary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

end ClassLibrary

end SymPlGH.Evaluation.Ordinary
