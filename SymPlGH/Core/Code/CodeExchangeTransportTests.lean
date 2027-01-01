module

public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.OpenReferenceTypedNaturality
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# Original column tests on a transported exchange

The same reference cable passes both marked columns. When
the original exchange equates the columns, its transport
equates them after the old host has been removed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {X A B U : Type*} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [Fintype U] [DecidableEq U]

local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- Transport retains an equality on a transparent test column,
including all labels carried by the test. -/
theorem TypedReferenceNatural.transport_test [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    {C T : Matrix B A ℂ} (slide : TypedReferenceNatural f g C T)
    {h : Matrix (X × U) (U × X) ℂ} (onto : h * hᴴ = 1)
    {L : Matrix A U ℂ} {R : Matrix B U ℂ}
    (before : MatrixPassNatural h f L) (after : MatrixPassNatural h g R) (test : C * L = R) :
    T * L = R := by
  change g * (C ⊗ₖ Id[X]) = (Id[X] ⊗ₖ T) * f at slide
  change f * (L ⊗ₖ Id[X]) = (Id[X] ⊗ₖ L) * h at before
  change g * (R ⊗ₖ Id[X]) = (Id[X] ⊗ₖ R) * h at after
  have sandwich : (Id[X] ⊗ₖ (T * L)) * h = (Id[X] ⊗ₖ R) * h := calc
    _ = (Id[X] ⊗ₖ T) * ((Id[X] ⊗ₖ L) * h) := by
      rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    _ = g * ((C ⊗ₖ Id[X]) * (L ⊗ₖ Id[X])) := by
      rw [← before,← Matrix.mul_assoc,← slide,Matrix.mul_assoc]
    _ = _ := by first | rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,test,after] | (rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, test]; dsimp only; rw [after])
  have equal := congrArg (· * hᴴ) sandwich
  simp only [Matrix.mul_assoc,onto,Matrix.mul_one] at equal
  obtain ⟨x⟩ := ‹Nonempty X›
  ext b u
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul] using
    congrFun (congrFun equal (x,b)) (x,u)

variable [DecidableEq B]

omit [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [Fintype U] [DecidableEq U] in
/-- Insert the indicated code column to the left of a retained
coordinate of the other code. -/
def leftCodeColumn (ξ : A → ℂ) : Matrix (A × B) B ℂ :=
  Matrix.of fun z b => ξ z.1 * Id[B] z.2 b

omit [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [Fintype U] [DecidableEq U] in
/-- Insert the indicated code column to the right of a retained
coordinate of the other code. -/
def rightCodeColumn (ξ : A → ℂ) : Matrix (B × A) B ℂ :=
  Matrix.of fun z b => Id[B] z.1 b * ξ z.2

omit [Fintype U] [DecidableEq U] in
/-- A transparent point on the left strand passes with the exact
original coordinate of the other strand. -/
theorem leftCodeColumn_natural (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (ξ : A → ℂ) (point : MatrixPassNatural unitCarrierPassage f (Matrix.of fun a (_ : Unit) => ξ a)) :
    MatrixPassNatural g (successiveCablePassage f g) (leftCodeColumn (B := B) ξ) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨a,b⟩ i
  change (∑ z : A × B, (ξ z.1 * Id[B] z.2 i) • (passageBlock f a z.1 * passageBlock g b z.2)) =
    ∑ j : B, (ξ a * Id[B] b j) • passageBlock g j i
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_smul,zero_smul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [← Matrix.smul_mul,← Matrix.sum_mul]
  have row := (matrixPassNatural_unitPoint_iff f _).mp point a
  change (∑ j, ξ j • passageBlock f a j) = ξ a • Id[X] at row
  first | rw [row,Matrix.smul_mul,Matrix.one_mul] | (rw [row]; dsimp only; rw [Matrix.smul_mul, Matrix.one_mul])

omit [Fintype U] [DecidableEq U] in
/-- The test uses the right point and the original left coordinate
in the opposite ordered cable. -/
theorem rightCodeColumn_natural (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ)
    (ξ : A → ℂ) (point : MatrixPassNatural unitCarrierPassage f (Matrix.of fun a (_ : Unit) => ξ a)) :
    MatrixPassNatural g (successiveCablePassage g f) (rightCodeColumn (B := B) ξ) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨b,a⟩ i
  change (∑ z : B × A, (Id[B] z.1 i * ξ z.2) • (passageBlock g b z.1 * passageBlock f a z.2)) =
    ∑ j : B, (Id[B] b j * ξ a) • passageBlock g j i
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [← Matrix.mul_smul,← Matrix.mul_sum]
  have row := (matrixPassNatural_unitPoint_iff f _).mp point a
  change (∑ j, ξ j • passageBlock f a j) = ξ a • Id[X] at row
  first | rw [row,Matrix.mul_smul,Matrix.mul_one] | (rw [row]; dsimp only; rw [Matrix.mul_smul, Matrix.mul_one])

omit [Fintype U] [DecidableEq U] in
/-- The exchange transported through the letter still flips any
point on the first code that passes the old letter literally. -/
theorem TypedReferenceNatural.transport_leftCodeColumn [Nonempty X] {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (onto : g * gᴴ = 1) (ξ : A → ℂ)
    (point : MatrixPassNatural unitCarrierPassage f (Matrix.of fun a (_ : Unit) => ξ a))
    (flip : C * leftCodeColumn ξ = rightCodeColumn ξ) :
    T * leftCodeColumn ξ = rightCodeColumn ξ :=
  slide.transport_test onto (leftCodeColumn_natural f g ξ point) (rightCodeColumn_natural f g ξ point) flip

variable [DecidableEq A]

omit [Fintype U] [DecidableEq U] [DecidableEq B] in
/-- The independently positioned point of the second code passes
in the original opposite order as well. -/
theorem TypedReferenceNatural.transport_rightCodeColumn [Nonempty X] {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (onto : f * fᴴ = 1) (ξ : B → ℂ)
    (point : MatrixPassNatural unitCarrierPassage g (Matrix.of fun a (_ : Unit) => ξ a))
    (flip : C * rightCodeColumn ξ = leftCodeColumn ξ) :
    T * rightCodeColumn ξ = leftCodeColumn ξ :=
  slide.transport_test onto (rightCodeColumn_natural g f ξ point) (leftCodeColumn_natural g f ξ point) flip

omit [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] in
private theorem probeExchangeUnits_iff_columns (C : Matrix (B × A) (A × B) ℂ) :
    ProbeExchangeUnits C ↔
      (C * leftCodeColumn (fun _ : A => (1 : ℂ)) : Matrix (B × A) B ℂ) = rightCodeColumn (fun _ : A => (1 : ℂ)) ∧
      (C * rightCodeColumn (fun _ : B => (1 : ℂ)) : Matrix (B × A) A ℂ) = leftCodeColumn (fun _ : B => (1 : ℂ)) := by
  have first (u : B) (v : A) (b : B) :
      (C * leftCodeColumn (B := B) (fun _ : A => (1 : ℂ)) : Matrix (B × A) B ℂ) (u,v) b = ∑ a, C (u,v) (a,b) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,leftCodeColumn,Matrix.one_apply,mul_ite]
  have second (u : B) (v a : A) :
      (C * rightCodeColumn (B := A) (fun _ : B => (1 : ℂ)) : Matrix (B × A) A ℂ) (u,v) a = ∑ b, C (u,v) (a,b) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp [rightCodeColumn,Matrix.one_apply,mul_ite]
  constructor
  · intro units
    constructor
    · ext ⟨u,v⟩ b
      exact (first u v b).trans (by
        simpa only [rightCodeColumn,Matrix.of_apply,mul_one,Matrix.one_apply] using units.first u v b)
    · ext ⟨u,v⟩ a
      exact (second u v a).trans (by
        simpa only [leftCodeColumn,Matrix.of_apply,one_mul,Matrix.one_apply] using units.second u v a)
  · rintro ⟨firstRead,secondRead⟩
    constructor
    · intro u v b
      refine (first u v b).symm.trans ((congrFun (congrFun firstRead (u,v)) b).trans ?_)
      simp only [rightCodeColumn,Matrix.of_apply,mul_one,Matrix.one_apply]
    · intro u v a
      refine (second u v a).symm.trans ((congrFun (congrFun secondRead (u,v)) a).trans ?_)
      simp only [leftCodeColumn,Matrix.of_apply,one_mul,Matrix.one_apply]

omit [Fintype U] [DecidableEq U] in
/-- Both code unit flips are retained by an exact whole-host
factorization of the original exchange. -/
theorem TypedReferenceNatural.transport_exchangeUnits [Nonempty X] {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (ontoF : f * fᴴ = 1) (ontoG : g * gᴴ = 1)
    (first : ∀ a, ∑ j, passageBlock f a j = 1) (second : ∀ b, ∑ j, passageBlock g b j = 1)
    (units : ProbeExchangeUnits C) : ProbeExchangeUnits T := by
  obtain ⟨left, right⟩ := (probeExchangeUnits_iff_columns C).mp units
  have firstPoint : MatrixPassNatural unitCarrierPassage f (Matrix.of fun (_ : A) (_ : Unit) => (1 : ℂ)) :=
    (matrixPassNatural_unitPoint_iff f _).mpr (fun a => by simpa only [Matrix.of_apply,one_smul] using first a)
  have secondPoint : MatrixPassNatural unitCarrierPassage g (Matrix.of fun (_ : B) (_ : Unit) => (1 : ℂ)) :=
    (matrixPassNatural_unitPoint_iff g _).mpr (fun b => by simpa only [Matrix.of_apply,one_smul] using second b)
  exact (probeExchangeUnits_iff_columns T).mpr
    ⟨slide.transport_leftCodeColumn ontoG _ firstPoint left,slide.transport_rightCodeColumn ontoF _ secondPoint right⟩

omit [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U] in
/-- A transported self exchange fixes the copied diagonal whenever
the original exchange fixes its COPY columns. -/
theorem TypedReferenceNatural.transport_copiedDiagonal [Nonempty X] {f : Matrix (X × A) (A × X) ℂ}
    {C T : Matrix (A × A) (A × A) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f f) (successiveCablePassage f f) C T)
    (onto : f * fᴴ = 1)
    (copy : MatrixPassNatural f (successiveCablePassage f f) (coordinateCopy (C := A)))
    (fixes : C * coordinateCopy = coordinateCopy) : T * coordinateCopy = coordinateCopy :=
  slide.transport_test onto copy copy fixes

omit [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [Fintype U] [DecidableEq U] in
private theorem leftCodeColumn_at_anchor (a : A) (b : B) :
    (leftCodeColumn (B := B) (Pi.single a 1)).col b = (Pi.single (a,b) 1 : A × B → ℂ) := by
  funext ⟨j,k⟩
  by_cases first : j = a <;> by_cases second : k = b <;>
    simp [leftCodeColumn,Matrix.one_apply,Pi.single_apply,first,second,Prod.ext_iff]

omit [Fintype X] [DecidableEq X] [Fintype A] [Fintype B] [Fintype U] [DecidableEq U] in
private theorem rightCodeColumn_at_anchor (a : A) (b : B) :
    (rightCodeColumn (B := B) (Pi.single a 1)).col b = (Pi.single (b,a) 1 : B × A → ℂ) := by
  funext ⟨k,j⟩
  by_cases first : j = a <;> by_cases second : k = b <;>
    simp [rightCodeColumn,Matrix.one_apply,Pi.single_apply,first,second,Prod.ext_iff]

omit [Fintype U] [DecidableEq U] in
/-- A marked point in the first code still flips every coordinate
of the other code after crossing the signed letter. -/
theorem TypedReferenceNatural.transport_anchor [Nonempty X] {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (onto : g * gᴴ = 1) (a : A)
    (point : MatrixPassNatural unitCarrierPassage f (Matrix.of fun i (_ : Unit) => (Pi.single a 1 : A → ℂ) i))
    (flip : ∀ b : B, C *ᵥ (Pi.single (a,b) 1 : A × B → ℂ) = (Pi.single (b,a) 1 : B × A → ℂ))
    (b : B) :
    T *ᵥ (Pi.single (a,b) 1 : A × B → ℂ) = (Pi.single (b,a) 1 : B × A → ℂ) := by
  have test : C * leftCodeColumn (Pi.single a 1) = rightCodeColumn (Pi.single a 1) := by
    ext q d
    have cols : (C * leftCodeColumn (B := B) (Pi.single a 1)).col d =
        (rightCodeColumn (B := B) (Pi.single a 1)).col d := by
      rw [Matrix.col_mul_eq_mulVec_col,leftCodeColumn_at_anchor,rightCodeColumn_at_anchor]
      exact flip d
    exact congrFun cols q
  have carried := slide.transport_leftCodeColumn onto (Pi.single a 1) point test
  rw [← leftCodeColumn_at_anchor a b,← rightCodeColumn_at_anchor a b,← Matrix.col_mul_eq_mulVec_col]
  exact congrArg (fun M : Matrix (B × A) B ℂ => M.col b) carried

end SymPlGH.CopyPartition
