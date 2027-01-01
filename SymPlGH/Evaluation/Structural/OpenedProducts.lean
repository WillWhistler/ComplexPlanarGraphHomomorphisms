module

public import SymPlGH.Evaluation.Structural.OpenedVacuum
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Products of the opened projectors

Theorem 13.16: the opened points multiply as the coordinate points,
`μ_K(p_a ⊗ p_b) = [a = b] p_a`, and the normalized reader is an action of the code, so the opened
projectors `P̂_a` are orthogonal idempotents (`openedPoint_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The reader is an action of the code** on the code sector, normalized: the composite of two
readings is `d^(-1/2)` times the reading of the product Lemma 17.6 and Theorem 13.16. -/
def ReaderAction (d : ℕ) : Prop :=
  δ (centralImage K.J) K.code K.code ▷ Φ.strandRange ≫
      (α_ ((centralImage K.J).obj K.code) ((centralImage K.J).obj K.code) Φ.strandRange).hom ≫
        (centralImage K.J).obj K.code ◁ K.reader ≫ K.reader =
    (((Real.sqrt d : ℝ) : ℂ))⁻¹ • ((centralImage K.J).map K.mul ▷ Φ.strandRange ≫ K.reader)

/-- `[K, ρ, p_a] ∘ [K, ρ, p_b] = d^(-1/2) [a = b] [K, ρ, p_b]` in the coend. -/
theorem of_reader_comp (d : ℕ) (h : K.ReaderAction d) (a b : K.Point) :
    comp (of (I := centralImage K.J) (F := K.fib) K.code K.reader (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange)
      (of K.code K.reader (K.point b)) =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (if b = a then of K.code K.reader (K.point b) else 0) := by
  rw [comp_of, compPure]
  change of (K.code ⊗ K.code) (δ (centralImage K.J) K.code K.code ▷ Φ.strandRange ≫
      (α_ _ _ _).hom ≫ (centralImage K.J).obj K.code ◁ K.reader ≫ K.reader) _ = _
  rw [h, of_smul_left, of_balance]
  congr 1
  have hm := K.mul_point b a
  change (K.fib.map K.mul) ((μ K.fib K.code K.code) (K.point b ⊗ₜ[ℂ] K.point a)) = _ at hm
  rw [hm]
  split_ifs <;> simp [of_zero_right]

/-- The monoidal structure on `K.Opened₁`. -/
local instance opInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal

/-- **The opened projectors are orthogonal idempotents** (Theorem 13.16). -/
theorem openedProjector_mul (d : ℕ) (hd : 0 < d) (h : K.ReaderAction d) (a b : K.Point) :
    K.openedProjector d a ≫ K.openedProjector d b =
      if a = b then K.openedProjector d a else 0 := by
  have hs : (((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  have hc : (show K.openedStrand ⟶ K.openedStrand from of K.code K.reader (K.point a)) ≫
      (show K.openedStrand ⟶ K.openedStrand from of K.code K.reader (K.point b)) =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (if b = a then
        (show K.openedStrand ⟶ K.openedStrand from of K.code K.reader (K.point b)) else 0) :=
    of_reader_comp K d h a b
  rw [openedProjector_of, openedProjector_of, Linear.smul_comp, Linear.comp_smul, smul_smul, hc,
    smul_smul]
  split_ifs with h1 h2 h2
  · subst h2
    dsimp only
    congr 1
    field_simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [smul_zero]

/-- **The unit of the code reads trivially**, normalized: `ρ(η_K ⊗ v) = d^(-1/2) v` on the code
sector Lemma 17.6 and Theorem 13.16. -/
def UnitReading (d : ℕ) : Prop :=
  (centralImage K.J).map K.unit ▷ Φ.strandRange ≫ K.reader =
    (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (η (centralImage K.J) ▷ Φ.strandRange ≫ (λ_ Φ.strandRange).hom)

/-- The opened points sum to the unit. -/
theorem of_sum_points :
    ∑ a, (of (I := centralImage K.J) (F := K.fib) K.code K.reader (K.point a) :
      CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange) =
      of K.code K.reader (∑ a, K.point a) := by
  induction (Finset.univ : Finset K.Point) using Finset.induction_on with
  | empty => simp [of_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, of_add_right]

/-- **The opened projectors resolve the strand** (Theorem 13.16): `∑_a P̂_a = 1`. -/
theorem openedProjector_sum (d : ℕ) (hd : 0 < d) (h : K.UnitReading d) :
    ∑ a, K.openedProjector d a = 𝟙 K.openedStrand := by
  have hs : (((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  simp_rw [openedProjector_of]
  rw [← Finset.smul_sum]
  erw [of_sum_points]
  rw [← K.unit_point]
  change _ • of K.code K.reader ((K.fib.map K.unit) ((ε K.fib) (1 : ℂ))) = _
  rw [← of_balance, h, of_smul_left, smul_smul, mul_inv_cancel₀ hs, one_smul]
  change of (𝟙_ K.S) _ _ = source (I := centralImage K.J) (F := K.fib) (𝟙 Φ.strandRange)
  first | rw [source, sourceCoefficient, Category.comp_id] | (rw [source]; dsimp only; rw [sourceCoefficient, Category.comp_id])

/-- The unit of the code reads trivially on the code input itself, normalized. -/
def UnitReadingKin (d : ℕ) : Prop :=
  unitRange Φ Kin ▷ Φ.strandRange ≫ readerRange Φ Kin =
    (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (λ_ Φ.strandRange).hom

/-- The unit reading of the code gives the unit reading on the component. -/
theorem unitReading_of (d : ℕ) (hk : UnitReadingKin (Kin := Kin) d) :
    K.UnitReading d := by
  have hu : (centralImage K.J).map K.unit ≫ K.codeIso.hom = η (centralImage K.J) ≫ unitRange Φ Kin := by
    rw [← K.unit_real, Category.assoc, Functor.Monoidal.η_ε_assoc]
  unfold UnitReading
  rw [K.reader_real, ← comp_whiskerRight_assoc, hu, comp_whiskerRight_assoc, hk, Linear.comp_smul]

/-- The reader is an action of the code on the code input itself, normalized. -/
def ReaderActionKin (d : ℕ) : Prop :=
  mulRange Φ Kin ▷ Φ.strandRange ≫ readerRange Φ Kin =
    ((Real.sqrt d : ℝ) : ℂ) • ((α_ (codeRange Φ Kin) (codeRange Φ Kin) Φ.strandRange).hom ≫
      codeRange Φ Kin ◁ readerRange Φ Kin ≫ readerRange Φ Kin)

/-- For `d > 0`, the reader action of the code gives the reader action on the component. -/
theorem readerAction_of (d : ℕ) (hd : 0 < d)
    (hk : ReaderActionKin (Kin := Kin) d) : K.ReaderAction d := by
  have hs : (((Real.sqrt d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  have hm : δ (centralImage K.J) K.code K.code ≫ (K.codeIso.hom ⊗ₘ K.codeIso.hom) ≫ mulRange Φ Kin =
      (centralImage K.J).map K.mul ≫ K.codeIso.hom := by
    rw [← K.mul_real, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  have hk' : (α_ (codeRange Φ Kin) (codeRange Φ Kin) Φ.strandRange).hom ≫
      codeRange Φ Kin ◁ readerRange Φ Kin ≫ readerRange Φ Kin =
      (((Real.sqrt d : ℝ) : ℂ))⁻¹ • (mulRange Φ Kin ▷ Φ.strandRange ≫ readerRange Φ Kin) := by
    rw [hk, smul_smul, inv_mul_cancel₀ hs, one_smul]
  unfold ReaderAction
  rw [K.reader_real]
  calc δ (centralImage K.J) K.code K.code ▷ Φ.strandRange ≫
        (α_ ((centralImage K.J).obj K.code) ((centralImage K.J).obj K.code) Φ.strandRange).hom ≫
          (centralImage K.J).obj K.code ◁ (K.codeIso.hom ▷ Φ.strandRange ≫ readerRange Φ Kin) ≫
            K.codeIso.hom ▷ Φ.strandRange ≫ readerRange Φ Kin
      = δ (centralImage K.J) K.code K.code ▷ Φ.strandRange ≫
          ((K.codeIso.hom ⊗ₘ K.codeIso.hom) ▷ Φ.strandRange) ≫
            ((α_ (codeRange Φ Kin) (codeRange Φ Kin) Φ.strandRange).hom ≫
              codeRange Φ Kin ◁ readerRange Φ Kin ≫ readerRange Φ Kin) := by
        simp only [whiskerLeft_comp, Category.assoc]
        congr 1
        rw [whisker_exchange_assoc, ← Category.assoc ((centralImage K.J).obj K.code ◁ _),
          ← MonoidalCategory.tensorHom_def', ← MonoidalCategory.tensorHom_id K.codeIso.hom,
          ← Category.assoc (α_ _ _ _).hom, ← associator_naturality, MonoidalCategory.tensorHom_id,
          Category.assoc]
    _ = _ := by
        rw [hk', Linear.comp_smul, Linear.comp_smul, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, Category.assoc, hm, comp_whiskerRight_assoc]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
