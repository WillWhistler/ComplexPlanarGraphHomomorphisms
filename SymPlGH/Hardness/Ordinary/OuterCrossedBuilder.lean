module

public import SymPlGH.Hardness.Ordinary.OuterCrossedTest
public import SymPlGH.Problem.CableFamilyLift
public import SymPlGH.Problem.RealPresentation

/-!
# The crossed test of width two from drawn atoms

* `eqFam`, `crossFam`, `seedFam`, `atomFamily`: the equality, the crossing and
  the seed of a family of matrices indexed by blocks, as a family of palettes
  on the classes.
* `eqLift_table`, `crossLift_table`, `seedLift_table`: their lifted tables on
  pair colours.
* `eq_match`, `cross_match`, `seed_match`: the drawn atoms read the lifted
  tables exactly.
* `rankOne_of_atoms`: the crossed test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Real SymPlGH.Core SymPlGH.Statement
open scoped BigOperators ComplexConjugate Classical

section Family

variable {K : Type} [Field K] {m : ℕ} {B : Type}

/-- The equality of arity two, the same at every block. -/
def eqFam (K B : Type) [Field K] (m : ℕ) : SigFamily K B m := ⟨2, fun _ a => if a 0 = a 1 then 1 else 0⟩

/-- The crossing of arity four, the same at every block. -/
def crossFam (K B : Type) [Field K] (m : ℕ) : SigFamily K B m :=
  ⟨4, fun _ a => if a 0 = a 2 ∧ a 1 = a 3 then 1 else 0⟩

/-- The seed of a family of matrices. -/
def seedFam (NB : B → Fin m → Fin m → K) : SigFamily K B m :=
  ⟨4, fun β a => if a 0 = a 3 ∧ a 1 = a 2 then NB β (a 0) (a 1) else 0⟩

/-- The family of palettes: left equality, right crossing and seed. -/
def atomFamily (NB : B → Fin m → Fin m → K) : FamilyPalette K B m :=
  ⟨[eqFam K B m], [crossFam K B m, seedFam NB]⟩

variable {D : ℕ} {C : Type}

/-- The lifted equality signature is `w⁻²` times the indicator of equal classes on the block, and
    zero off it. -/
theorem eqLift_table (κ' : Fin D → Fin m) (w : K) (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (x : Fin 2 → Fin D) :
    (familyLiftedSignature κ' w⁻¹ blockOf colour β₀ (eqFam K B m)).table x =
      if ∀ p q, blockOf (colour (x p)) = blockOf (colour (x q)) then
        w⁻¹ ^ 2 * (if κ' (x 0) = κ' (x 1) then 1 else 0) else 0 := rfl

/-- The lifted crossing signature is the crossing indicator of the classes on the block, and zero
    off it. -/
theorem crossLift_table (κ' : Fin D → Fin m) (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (x : Fin 4 → Fin D) :
    (familyLiftedSignature κ' (1 : K) blockOf colour β₀ (crossFam K B m)).table x =
      if ∀ p q, blockOf (colour (x p)) = blockOf (colour (x q)) then
        (if κ' (x 0) = κ' (x 2) ∧ κ' (x 1) = κ' (x 3) then 1 else 0) else 0 := by
  show (if _ then (1 : K) ^ 4 * _ else 0) = _
  rw [one_pow, one_mul]
  rfl

/-- The lifted seed signature is the seed binary of the classes on the block, and zero off it. -/
theorem seedLift_table (κ' : Fin D → Fin m) (blockOf : C → B) (colour : Fin D → C) (β₀ : B)
    (NB : B → Fin m → Fin m → K) (x : Fin 4 → Fin D) :
    (familyLiftedSignature κ' (1 : K) blockOf colour β₀ (seedFam NB)).table x =
      if ∀ p q, blockOf (colour (x p)) = blockOf (colour (x q)) then
        (if κ' (x 0) = κ' (x 3) ∧ κ' (x 1) = κ' (x 2) then NB (blockOf (colour (x 0))) (κ' (x 0)) (κ' (x 1))
          else 0) else 0 := by
  show (if _ then (1 : K) ^ 4 * _ else 0) = _
  rw [one_pow, one_mul]
  rfl

end Family


section Match

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- **The left equality atom reads its lifted table.** -/
theorem eq_match (F : PlanarCounting.Statement.ExactFieldPresentation) (hsym : ∀ i j, H i j = H j i)
    (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    {b nT : ℕ} (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι F.K) (k : LabelKit b nT)
    (reads : k.Reads F.complexEmbedding H X (hadamardColumnDual H hH X) Ts M) (β₀ : Quotient X)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → ι))) :
    (realSubfield F).subtype ((familyLiftedSignature (outerClass (hadamardColumnDual H hH X))
      (((a * e : ℕ) : realSubfield F))⁻¹ (Quotient.mk X) (fun x => pairColour ι x 0) β₀
      (eqFam (realSubfield F) (Quotient X) _)).table x) =
      (eqGadget k.hp k.hm k.hm k.avX k.avE).value M
        ![pairColour ι (x 0) 0, pairColour ι (x 0) 1, pairColour ι (x 1) 0, pairColour ι (x 1) 1] := by
  apply F.complexEmbedding.injective
  rw [eqLift_table, eqAtom_value hH X F.complexEmbedding hsym a e wX wE sat Ts M k reads x]
  by_cases ht : ∀ p q, Quotient.mk X (pairColour ι (x p) 0) = Quotient.mk X (pairColour ι (x q) 0)
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases hk : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 1)
    · rw [ite_eq_left hk, ite_eq_left hk]
      simp
    · rw [ite_eq_right hk, ite_eq_right hk]
      simp
  · rw [ite_eq_right ht, ite_eq_right ht]
    simp

/-- **A right crossing atom reads its lifted table.** -/
theorem cross_match (F : PlanarCounting.Statement.ExactFieldPresentation) {b : ℕ}
    (M : Fin b → Matrix ι ι F.K) (g : Gadget b 8)
    (hv : ∀ y : Fin 8 → ι, F.complexEmbedding (g.value M y) =
      if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
        (hadamardColumnDual H hH X).r (y 0) (y 4) ∧ (hadamardColumnDual H hH X).r (y 2) (y 6) then 1 else 0)
    (β₀ : Quotient X) (x : Fin 4 → Fin (Fintype.card (Fin 2 → ι))) :
    (realSubfield F).subtype ((familyLiftedSignature (outerClass (hadamardColumnDual H hH X))
      (1 : realSubfield F) (Quotient.mk X) (fun x => pairColour ι x 0) β₀
      (crossFam (realSubfield F) (Quotient X) _)).table x) =
      g.value M ![pairColour ι (x 0) 1, pairColour ι (x 0) 0, pairColour ι (x 1) 1, pairColour ι (x 1) 0,
        pairColour ι (x 2) 1, pairColour ι (x 2) 0, pairColour ι (x 3) 1, pairColour ι (x 3) 0] := by
  apply F.complexEmbedding.injective
  have hv' : F.complexEmbedding (g.value M ![pairColour ι (x 0) 1, pairColour ι (x 0) 0, pairColour ι (x 1) 1, pairColour ι (x 1) 0,
        pairColour ι (x 2) 1, pairColour ι (x 2) 0, pairColour ι (x 3) 1, pairColour ι (x 3) 0]) =
      if X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 2) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 3) 1) then 1 else 0 := by
    rw [hv]; rfl
  rw [crossLift_table, hv']
  have ht := tied_iff X (fun p => pairColour ι (x p) 0)
  have h02 : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 2) ↔
      (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 2) 1) := setoidIndex_eq_iff _ _ _
  have h13 : outerClass (hadamardColumnDual H hH X) (x 1) = outerClass (hadamardColumnDual H hH X) (x 3) ↔
      (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 3) 1) := setoidIndex_eq_iff _ _ _
  by_cases hb : ∀ p q, Quotient.mk X (pairColour ι (x p) 0) = Quotient.mk X (pairColour ι (x q) 0)
  · obtain ⟨b1, b2, b3⟩ := ht.mp hb
    rw [ite_eq_left hb]
    by_cases hk : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 2) ∧
        outerClass (hadamardColumnDual H hH X) (x 1) = outerClass (hadamardColumnDual H hH X) (x 3)
    · have hR : X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 2) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 3) 1) := ⟨b1, b2, b3, h02.mp hk.1, h13.mp hk.2⟩
      rw [ite_eq_left hk, ite_eq_left hR]
      simp
    · have hR : ¬ (X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 2) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 3) 1)) := fun h => hk ⟨h02.mpr h.2.2.2.1, h13.mpr h.2.2.2.2⟩
      rw [ite_eq_right hk, ite_eq_right hR]
      simp
  · have hR : ¬ (X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 2) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 3) 1)) := fun h => hb (ht.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [ite_eq_right hb, ite_eq_right hR]
    simp

/-- **A right seed atom reads its lifted table.** -/
theorem seed_match (F : PlanarCounting.Statement.ExactFieldPresentation) {b : ℕ}
    (M : Fin b → Matrix ι ι F.K) (g : Gadget b 8)
    (NB : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → ℝ)
    (hv : ∀ y : Fin 8 → ι, F.complexEmbedding (g.value M y) =
      if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
        (hadamardColumnDual H hH X).r (y 0) (y 6) ∧ (hadamardColumnDual H hH X).r (y 2) (y 4)
      then ((NB (Quotient.mk X (y 1)) (setoidIndex _ (y 0)) (setoidIndex _ (y 2)) : ℝ) : ℂ) else 0)
    (NBK : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → realSubfield F)
    (hK : ∀ γ i j, F.complexEmbedding (NBK γ i j : F.K) = ((NB γ i j : ℝ) : ℂ))
    (β₀ : Quotient X) (x : Fin 4 → Fin (Fintype.card (Fin 2 → ι))) :
    (realSubfield F).subtype ((familyLiftedSignature (outerClass (hadamardColumnDual H hH X))
      (1 : realSubfield F) (Quotient.mk X) (fun x => pairColour ι x 0) β₀ (seedFam NBK)).table x) =
      g.value M ![pairColour ι (x 0) 1, pairColour ι (x 0) 0, pairColour ι (x 1) 1, pairColour ι (x 1) 0,
        pairColour ι (x 2) 1, pairColour ι (x 2) 0, pairColour ι (x 3) 1, pairColour ι (x 3) 0] := by
  apply F.complexEmbedding.injective
  have hv' : F.complexEmbedding (g.value M ![pairColour ι (x 0) 1, pairColour ι (x 0) 0, pairColour ι (x 1) 1, pairColour ι (x 1) 0,
        pairColour ι (x 2) 1, pairColour ι (x 2) 0, pairColour ι (x 3) 1, pairColour ι (x 3) 0]) =
      if X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 3) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 2) 1) then
        ((NB (Quotient.mk X (pairColour ι (x 0) 0)) (outerClass _ (x 0)) (outerClass _ (x 1)) : ℝ) : ℂ)
      else 0 := by
    rw [hv]; rfl
  rw [seedLift_table, hv']
  have ht := tied_iff X (fun p => pairColour ι (x p) 0)
  have h03 : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 3) ↔
      (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 3) 1) := setoidIndex_eq_iff _ _ _
  have h12 : outerClass (hadamardColumnDual H hH X) (x 1) = outerClass (hadamardColumnDual H hH X) (x 2) ↔
      (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 2) 1) := setoidIndex_eq_iff _ _ _
  by_cases hb : ∀ p q, Quotient.mk X (pairColour ι (x p) 0) = Quotient.mk X (pairColour ι (x q) 0)
  · obtain ⟨b1, b2, b3⟩ := ht.mp hb
    rw [ite_eq_left hb]
    by_cases hk : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 3) ∧
        outerClass (hadamardColumnDual H hH X) (x 1) = outerClass (hadamardColumnDual H hH X) (x 2)
    · have hR : X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 3) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 2) 1) := ⟨b1, b2, b3, h03.mp hk.1, h12.mp hk.2⟩
      rw [ite_eq_left hk, ite_eq_left hR]
      show F.complexEmbedding (NBK _ _ _ : F.K) = _
      rw [hK]
    · have hR : ¬ (X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 3) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 2) 1)) := fun h => hk ⟨h03.mpr h.2.2.2.1, h12.mpr h.2.2.2.2⟩
      rw [ite_eq_right hk, ite_eq_right hR]
      simp
  · have hR : ¬ (X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0) ∧ X.r (pairColour ι (x 1) 0) (pairColour ι (x 2) 0) ∧
        X.r (pairColour ι (x 2) 0) (pairColour ι (x 3) 0) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 3) 1) ∧
        (hadamardColumnDual H hH X).r (pairColour ι (x 1) 1) (pairColour ι (x 2) 1)) := fun h => hb (ht.mpr ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [ite_eq_right hb, ite_eq_right hR]
    simp

end Match


section Builder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- Representative pins of a seed entry. -/
def seedPins (E : Setoid ι) (γ : Quotient X) (k₁ k₂ : Fin (setoidCount E)) : Fin 8 → ι :=
  ![setoidRep E k₁, γ.out, setoidRep E k₂, γ.out, setoidRep E k₂, γ.out, setoidRep E k₁, γ.out]

open SymPlGH.Hardness.Ordinary.Quotient in
/-- **The crossed test of width two from drawn atoms.** At a level with
access to a nonhard host, given a right crossing atom and a right seed atom
built from the labels of a kit, reading the crossing
`[b₀ ~X b₁ ~X b₂ ~X b₃][o₀ ~E o₂][o₁ ~E o₃]` and the seed
`[b₀ ~X b₁ ~X b₂ ~X b₃][o₀ ~E o₃][o₁ ~E o₂] NB_{[b₀]}(o₀, o₁)` of a family of real
matrices on the classes of `E` indexed by the classes of `X`, every `NB_β`
that is symmetric, nonnegative and has nonzero diagonal at its nonzero
entries satisfies the rank-one equation. -/
theorem rankOne_of_atoms {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hsym : ∀ i j, H i j = H j i) (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av)
    (a e : ℕ) (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (sat : a * e = Fintype.card ι)
    (avX : Av (matrixClassAverage X)) (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (avXa : Av ((a : ℝ) • matrixClassAverage X))
    (avEe : Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)))
    {nT : ℕ} (Ts : Fin nT → Matrix ι ι ℝ) (avT : ∀ i, Av (Ts i))
    (crossAtom : ∀ {b : ℕ}, LabelKit b nT → Gadget b 8)
    (crossValue : ∀ {b : ℕ} {K : Type} [Field K] (ce : K →+* ℂ) (M : Fin b → Matrix ι ι K)
      (k : LabelKit b nT), k.Reads ce H X (hadamardColumnDual H hH X) Ts M → ∀ y : Fin 8 → ι,
        ce ((crossAtom k).value M y) =
          if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
            (hadamardColumnDual H hH X).r (y 0) (y 4) ∧ (hadamardColumnDual H hH X).r (y 2) (y 6)
          then 1 else 0)
    (crossLinked : ∀ {b : ℕ} (k : LabelKit b nT), Linked (crossAtom k))
    (crossTallied : ∀ {b : ℕ} (k : LabelKit b nT) (charge : Fin b → ℤ), k.Charged charge →
      Tallied (crossAtom k) charge (fun _ => 0))
    (NB : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → ℝ)
    (seedAtom : ∀ {b : ℕ}, LabelKit b nT → Gadget b 8)
    (seedValue : ∀ {b : ℕ} {K : Type} [Field K] (ce : K →+* ℂ) (M : Fin b → Matrix ι ι K)
      (k : LabelKit b nT), k.Reads ce H X (hadamardColumnDual H hH X) Ts M → ∀ y : Fin 8 → ι,
        ce ((seedAtom k).value M y) =
          if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
            (hadamardColumnDual H hH X).r (y 0) (y 6) ∧ (hadamardColumnDual H hH X).r (y 2) (y 4)
          then ((NB (Quotient.mk X (y 1)) (setoidIndex _ (y 0)) (setoidIndex _ (y 2)) : ℝ) : ℂ) else 0)
    (seedLinked : ∀ {b : ℕ} (k : LabelKit b nT), Linked (seedAtom k))
    (seedTallied : ∀ {b : ℕ} (k : LabelKit b nT) (charge : Fin b → ℤ), k.Charged charge →
      Tallied (seedAtom k) charge (fun _ => 0))
    (symm : ∀ β i j, NB β i j = NB β j i) (nonneg : ∀ β i j, 0 ≤ NB β i j)
    (diag : ∀ β i j, NB β i j ≠ 0 → NB β i i ≠ 0) :
    ∀ β i j, NB β i j ≠ 0 → NB β i j * NB β j i = NB β i i * NB β j j := by
  intro β
  induction β using Quotient.inductionOn with
  | h c₀ =>
  intro i j hne
  have ha : a ≠ 0 := width_ne_zero X a wX c₀
  have he : e ≠ 0 := width_ne_zero _ e wE c₀
  obtain ⟨F, b, M, charge, k, acc, reads, chg⟩ :=
    exists_labelKit host H hH Av access X a e wX wE ha he avX avE avXa avEe Ts avT
  have rX : ∀ u, X.r u u := X.refl
  have rE : ∀ u, (hadamardColumnDual H hH X).r u u := (hadamardColumnDual H hH X).refl
  have readRep : ∀ γ k₁ k₂, F.complexEmbedding ((seedAtom k).value M
      (seedPins X (hadamardColumnDual H hH X) γ k₁ k₂)) = ((NB γ k₁ k₂ : ℝ) : ℂ) := by
    intro γ k₁ k₂
    rw [seedValue F.complexEmbedding M k reads]
    simp only [seedPins, Matrix.cons_val, Fin.isValue, rX, rE, and_self, ite_true, Quotient.out_eq,
      setoidIndex_setoidRep]
  let NBK : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → realSubfield F := fun γ k₁ k₂ =>
    ⟨(seedAtom k).value M (seedPins X (hadamardColumnDual H hH X) γ k₁ k₂), by
      show (F.complexEmbedding _).im = 0
      rw [readRep]; simp⟩
  have hK : ∀ γ k₁ k₂, F.complexEmbedding (NBK γ k₁ k₂ : F.K) = ((NB γ k₁ k₂ : ℝ) : ℂ) := readRep
  have realK : ∀ γ k₁ k₂, realize F (NBK γ k₁ k₂) = NB γ k₁ k₂ := by
    intro γ k₁ k₂
    apply Complex.ofReal_injective
    rw [realize_complex]
    exact hK γ k₁ k₂
  have zeroK : ∀ γ k₁ k₂, NBK γ k₁ k₂ = 0 ↔ NB γ k₁ k₂ = 0 := by
    intro γ k₁ k₂
    rw [← realK, ← map_zero (realize F), (realize_injective F).eq_iff]
  let fam := atomFamily NBK
  let β₀ : Quotient X := Quotient.mk X c₀
  let P := realPresentation F (fam.at β₀)
  let L := familyLiftedPresentation P fam (outerClass (hadamardColumnDual H hH X)) (a * e) (Quotient.mk X)
    (fun x => pairColour ι x 0) β₀
  let κ'' : Fin (Fintype.card (blockColours X c₀)) → Fin (setoidCount (hadamardColumnDual H hH X)) :=
    fun y => outerClass (hadamardColumnDual H hH X) (blockEquiv X c₀ y).val
  let ιP : L.K →+* F.K := realInclusion F (fam.at β₀)
  have hmatch : restrictPresentation L (Quotient.mk X) (fun x => pairColour ι x 0) β₀ (blockEquiv X c₀) =
      pullbackPresentation P κ'' (a * e) :=
    restrictPresentation_familyLifted P fam rfl (outerClass (hadamardColumnDual H hH X)) (a * e)
      (Quotient.mk X) (fun x => pairColour ι x 0) (blockEquiv X c₀)
  have blockLocal := familyLifted_blockLocal P fam (outerClass (hadamardColumnDual H hH X)) (a * e)
    (pairColour ι) (Quotient.mk X) β₀
  have fib : ∀ j', Fintype.card {i' // κ'' i' = j'} = a * e :=
    fun j' => card_outerClass_fibre X _ a e wX wE c₀ j'
  have hw : ((a * e : ℕ) : P.K) ≠ 0 := by
    show ((a * e : ℕ) : realSubfield F) ≠ 0
    exact_mod_cast Nat.mul_ne_zero ha he
  have hbt : ∀ u v, M k.indX u v = if Quotient.mk X u = Quotient.mk X v then 1 else 0 := by
    intro u v
    apply F.complexEmbedding.injective
    rw [reads.indX]
    by_cases huv : X.r u v
    · have hq : Quotient.mk X u = Quotient.mk X v := Quotient.sound huv
      simp [huv, hq]
    · have hq : Quotient.mk X u ≠ Quotient.mk X v := fun h => huv (Quotient.exact h)
      simp [huv, hq]
  -- the left atom
  have hnL : ∀ i', (L.palette.left.get i').arity * 2 = 4 := by
    intro i'
    rcases i' with ⟨_ | n, hn⟩
    · rfl
    · exact absurd hn (show ¬ (n + 1 < 1) by omega)
  have hvL : ∀ i' x, ιP ((L.palette.left.get i').table x) = (eqGadget k.hp k.hm k.hm k.avX k.avE).value M
      (fun q => strandPins (pairColour ι) false x (Fin.cast (hnL i').symm q)) := by
    intro i' x
    rcases i' with ⟨_ | n, hn⟩
    swap
    · exact absurd hn (show ¬ (n + 1 < 1) by omega)
    · have h := eq_match hH X F hsym a e wX wE sat Ts M k reads β₀ x
      rw [← leftPins_eq x rfl] at h
      exact h
  let drawLeft : ∀ i', CableDrawing 2 ιP M (pairColour ι) false (L.palette.left.get i') := fun i' =>
    (eqGadget k.hp k.hm k.hm k.avX k.avE).toCable false _ (hnL i') (hvL i')
  -- the right atoms
  let gR : Fin L.palette.right.length → Gadget b 8 := fun i' => if i'.val = 0 then crossAtom k else seedAtom k
  have hnR : ∀ i', (L.palette.right.get i').arity * 2 = 8 := by
    intro i'
    rcases i' with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · exact absurd hn (show ¬ (n + 2 < 2) by omega)
  have hvR : ∀ i' x, ιP ((L.palette.right.get i').table x) = (gR i').value M
      (fun q => strandPins (pairColour ι) true x (Fin.cast (hnR i').symm q)) := by
    intro i' x
    rcases i' with ⟨_ | _ | n, hn⟩
    · have h := cross_match hH X F M (crossAtom k) (crossValue F.complexEmbedding M k reads) β₀ x
      rw [← rightPins_eq x rfl] at h
      exact h
    · have h := seed_match hH X F M (seedAtom k) NB (seedValue F.complexEmbedding M k reads) NBK hK β₀ x
      rw [← rightPins_eq x rfl] at h
      exact h
    · exact absurd hn (show ¬ (n + 2 < 2) by omega)
  let drawRight : ∀ i', CableDrawing 2 ιP M (pairColour ι) true (L.palette.right.get i') := fun i' =>
    (gR i').toCable true _ (hnR i') (hvR i')
  have linkedR : ∀ i', Linked (gR i') := fun i' => by
    show Linked (if i'.val = 0 then crossAtom k else seedAtom k)
    split_ifs
    · exact crossLinked k
    · exact seedLinked k
  have talliedR : ∀ i', Tallied (gR i') charge (fun _ => -charge k.one) := fun i' => by
    show Tallied (if i'.val = 0 then crossAtom k else seedAtom k) charge _
    rw [chg.one, neg_zero]
    split_ifs
    · exact crossTallied k charge chg
    · exact seedTallied k charge chg
  have connL : ∀ i', DrawingConn (drawLeft i').graph := fun i' =>
    toCable_conn _ _ _ _ _ (drawingConn_of_linked _ (eqGadget_linked _ _ _ _ _))
  have connR : ∀ i', DrawingConn (drawRight i').graph := fun i' =>
    toCable_conn _ _ _ _ _ (drawingConn_of_linked _ (linkedR i'))
  have balL : ∀ i', (drawLeft i').Balanced charge (charge k.one) := fun i' =>
    toCable_balanced _ _ _ _ _ charge _
      ((eqGadget_tallied charge _ _ _ _ _ (by rw [chg.hp, chg.hm]; norm_num)
        (by rw [chg.hp, chg.hm]; norm_num) chg.avX chg.avE).congr charge (by funext p; rw [chg.one]; rfl))
  have balR : ∀ i', (drawRight i').Balanced charge (charge k.one) := fun i' =>
    toCable_balanced _ _ _ _ _ charge _ (talliedR i')
  have rank := rankOne_of_cableLift' host L P (pairColour ι) (Quotient.mk X) β₀ (blockEquiv X c₀) κ'' (a * e)
    M charge ιP drawLeft drawRight nonhard fib hw hmatch blockLocal acc (realRecode F (fam.at β₀))
    (realRecode_run F (fam.at β₀)) k.one k.indX k.one
    (by ext u v; rw [reads.one]; by_cases huv : u = v <;> simp [huv, Matrix.one_apply])
    (fun u v => by
      rw [hbt]
      by_cases hq : Quotient.mk X u = Quotient.mk X v <;> simp [hq]) chg.indX
    (fun u v => by rw [reads.one]; by_cases huv : u = v <;> simp [huv]) chg.one
    connL connR balL balR c₀ rfl (NBK β₀) ⟨0, show 0 < 2 by norm_num⟩ rfl (fun _ => rfl)
    ⟨1, show 1 < 2 by norm_num⟩ rfl (fun _ => rfl) ⟨0, show 0 < 1 by norm_num⟩ rfl (fun _ => rfl)
    (realize F) (realize_injective F)
    (fun i' j' => (realize_injective F) (by rw [realK, realK, symm]))
    (fun i' j' => le_of_le_of_eq (nonneg _ _ _) (realK β₀ i' j').symm)
    (fun i' j' h' => fun h0 => (diag _ _ _ ((zeroK _ _ _).not.mp h')) ((zeroK _ _ _).mp h0))
  have this := congrArg (fun z : realSubfield F => realize F z) (rank i j ((zeroK _ _ _).not.mpr hne))
  have e1 : realize F (NBK β₀ i j * NBK β₀ j i) = NB β₀ i j * NB β₀ j i := by rw [map_mul, realK, realK]
  have e2 : realize F (NBK β₀ i i * NBK β₀ j j) = NB β₀ i i * NB β₀ j j := by rw [map_mul, realK, realK]
  exact e1.symm.trans (this.trans e2)

end Builder

end SymPlGH.Hardness.Ordinary.Outer
