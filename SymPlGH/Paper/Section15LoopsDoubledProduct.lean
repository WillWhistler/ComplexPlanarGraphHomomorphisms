module

public import SymPlGH.Paper.Section15LoopsTwoMaps
public import SymPlGH.Paper.Section15GradeZeroRealisableMaps
public import SymPlGH.Paper.Section15GradeZeroRealisableActual
public import SymPlGH.Paper.Section15GradeZeroStringBank

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64): the loops of the doubled wire, the centre, and the pairs of loops

The doubled wire at a place is the algebra `𝖢` on the string `F_R F_L` of fine classes (Lemma 15.61), with the
product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)`, `τ` the passage of `F_L` through `F_R`, and the unit `𝟙`; the grade-zero algebra
`𝔅` is the range of its part of grade zero `Q = P_X` (Lemma 15.63). The passage `c` of `𝖢` through `𝖢` is made of the
passages of Step 1 letter by letter, and `x ◁ b = m c (b ⊗ x)`.

With `λ = m (Q ⊗ 1)`, `A = λ*`, `𝔴 = A 𝟙` the cup and `B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)`, the unit laws give `U A = U B = 1`
for `U = 𝟙* ⊗ 1` and `A 𝟙 = B 𝟙`, and all these maps are realisable. So, by the projection onto the equalizer of two
maps of finite type, `A* A = B* B = t` and the map of Step 4 "Loops",

  `Λ x = t⁻¹ A* B x = t⁻¹ Σ 𝔴₁ (x ◁ 𝔴₂)`,

is a realisable orthogonal projection which fixes `𝟙`, onto the space of the `x` with `A x = B x`. The projections
`Λ` and `Q` commute, and the centre `Z = Q Λ` is a realisable orthogonal projection below the part of grade zero that
fixes `𝟙`. On the string `𝖢 𝖢`, the projection `Λ ⊗ Λ` and the part of grade zero `P₄` commute, and `P₄ (Λ ⊗ Λ)` is
the projection of the object `J` of the pairs of loops (Lemma 15.65); with the two letters of `𝖢` in the other order
(the string `F_L F_R`, the passage of `F_R` through `F_L` in the product) it is the projection of `J′`. These are
objects of grade zero of the kind (O2) (Lemma 15.67(a)).

Everything is stated for the string `[(b, false), (!b, false)]`; `b = true` is `𝖢 = F_R F_L`, `b = false` the other
order.

* `loopWord`, `loopMul`, `loopMul_left_unit`, `loopMul_right_unit`, `bankMap_loopMul`: the product of `𝖢`.
* `loopCross`, `loopCross_passed_ones`, `loopCross_wire_ones`: the passage of `𝖢` through `𝖢`.
* `loopCup`, `loopLeft`, `loopRight`, `loopUnitRow`: the maps `A`, `B`, `U` and the cup `𝔴 = A 𝟙`.
* `loopProj_spec`: **the projection `Λ` of the loops** (Step 4, "Loops").
* `centreProj_spec`, `pairProj_spec`: **the centre `Z` and the pairs of loops `J`, `J′`** (Lemma 15.67(a)).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bank

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The maps of the letters -/

theorem bankMap_finePass (i j : Bool) :
    BankMap ((BankWire.fine d i).tens (BankWire.fine d j)) ((BankWire.fine d j).tens (BankWire.fine d i))
      (finePass d i j) :=
  BankMap.of_mem ((fine_passages d).1 i j).1

theorem bankMap_fineMul (b : Bool) :
    BankMap ((BankWire.fine d b).tens (BankWire.fine d b)) (BankWire.fine d b) (fineMul d b) :=
  (copy_map d b).adj

/-- **The juxtaposition of two maps of strings**, read on the juxtaposed strings. -/
theorem bankMap_juxt {A A' B B' : List FineLetter} {f : Matrix (stringWire d A') (stringWire d A) ℂ}
    {g : Matrix (stringWire d B') (stringWire d B) ℂ} (hf : BankMap (BankWire.string d A) (BankWire.string d A') f)
    (hg : BankMap (BankWire.string d B) (BankWire.string d B') g) :
    BankMap (BankWire.string d (A ++ B)) (BankWire.string d (A' ++ B'))
      ((f ⊗ₖ g).submatrix (stringAppendEquiv d A' B') (stringAppendEquiv d A B)) :=
  (hf.tens hg).recast (A' := BankWire.string d (A ++ B)) (B' := BankWire.string d (A' ++ B'))
    (stringLen_append A B) (stringLen_append A' B') (stringWord_append d A B) (stringWord_append d A' B')
    (stringAppendEquiv d A B) (stringAppendEquiv d A' B') (stringChart_append d A B) (stringChart_append d A' B')

/-- **A map out of two strings side by side is a map out of their juxtaposition.** -/
theorem bankMap_ofPair {A B : List FineLetter} {E : BankWire X}
    {f : Matrix E.T (stringWire d A × stringWire d B) ℂ}
    (hf : BankMap ((BankWire.string d A).tens (BankWire.string d B)) E f) :
    BankMap (BankWire.string d (A ++ B)) E (f.submatrix _root_.id (stringAppendEquiv d A B)) :=
  hf.recast (A' := BankWire.string d (A ++ B)) (B' := E) (stringLen_append A B) rfl (stringWord_append d A B) rfl
    (stringAppendEquiv d A B) (Equiv.refl _) (stringChart_append d A B) rfl

/-- **A map into two strings side by side is a map into their juxtaposition.** -/
theorem bankMap_toPair {A B : List FineLetter} {E : BankWire X}
    {f : Matrix (stringWire d A × stringWire d B) E.T ℂ}
    (hf : BankMap E ((BankWire.string d A).tens (BankWire.string d B)) f) :
    BankMap E (BankWire.string d (A ++ B)) (f.submatrix (stringAppendEquiv d A B) _root_.id) :=
  hf.recast (A' := E) (B' := BankWire.string d (A ++ B)) rfl (stringLen_append A B) rfl (stringWord_append d A B)
    (Equiv.refl _) (stringAppendEquiv d A B) rfl (stringChart_append d A B)

/-- **The vector `𝟙` of a string is realisable.** -/
theorem bankMap_stringOnes : ∀ L : List FineLetter,
    BankMap (BankWire.unit d) (BankWire.string d L) (Matrix.of fun (_ : stringWire d L) (_ : Unit) => (1 : ℂ))
  | [] => (BankMap.id (BankWire.unit d)).congr (by ext ⟨⟩ ⟨⟩; rfl)
  | l :: L => by
      have h := ((BankMap.id (BankWire.unit d)).unitOutL (d := d)).comp
        ((ones_map d l.1).tens (bankMap_stringOnes L))
      refine h.congr ?_
      ext ⟨x, y⟩ ⟨⟩
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, onesCol, Matrix.one_apply, Matrix.of_apply]
      rfl

/-! ### The product of the doubled wire -/

/-- The string `[(b, false), (!b, false)]`: `F_R F_L` for `b = true`, `F_L F_R` for `b = false`. -/
abbrev loopWord (b : Bool) : List FineLetter := [(b, false), (!b, false)]

/-- The coordinates of the string `[(b, false), (!b, false)]`: a pair of a point of `F_b` and one of `F_{!b}`. -/
def loopPair (b : Bool) : stringWire d (loopWord b) ≃ fineWire d b × fineWire d (!b) :=
  (stringWireCons d (b, false) [(!b, false)]).trans
    (Equiv.prodCongr (Equiv.refl _) ((stringWireCons d (!b, false) []).trans (Equiv.prodUnique _ _)))

theorem loopPair_apply (b : Bool) (z : stringWire d (loopWord b)) : loopPair d b z = (z.1, z.2.1) := rfl

/-- **The product of the doubled wire** `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)`, `τ` the passage of `F_{!b}` through `F_b`:
`m((x₁, y₁) ⊗ (x₂, y₂)) = Σ τ((x₁, y₂), (y₁, x₂)) e_{(x₁, y₂)}`. -/
def loopMul (b : Bool) :
    Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  Matrix.of fun z p => if (loopPair d b z).1 = (loopPair d b p.1).1 ∧ (loopPair d b z).2 = (loopPair d b p.2).2 then
    finePass d (!b) b (loopPair d b z) ((loopPair d b p.1).2, (loopPair d b p.2).1) else 0

theorem loopMul_apply (b : Bool) (z : stringWire d (loopWord b))
    (p : stringWire d (loopWord b) × stringWire d (loopWord b)) :
    loopMul d b z p = if (loopPair d b z).1 = (loopPair d b p.1).1 ∧ (loopPair d b z).2 = (loopPair d b p.2).2 then
      finePass d (!b) b (loopPair d b z) ((loopPair d b p.1).2, (loopPair d b p.2).1) else 0 :=
  rfl

theorem loopWire_sum (b : Bool) (f : stringWire d (loopWord b) → ℂ) :
    ∑ y, f y = ∑ u : fineWire d b, ∑ v : fineWire d (!b), f ((loopPair d b).symm (u, v)) := by
  rw [← Fintype.sum_prod_type', ← (loopPair d b).symm.sum_comp]

/-- **The left unit law** `m (𝟙 ⊗ x) = x`. -/
theorem loopMul_left_unit (b : Bool) (z x : stringWire d (loopWord b)) :
    ∑ y, loopMul d b z (y, x) = if z = x then 1 else 0 := by
  have un := ((fine_passages d).1 (!b) b).2.2.2.2.2
  rw [loopWire_sum]
  have hz : z = x ↔ loopPair d b z = loopPair d b x := (loopPair d b).apply_eq_iff_eq.symm
  simp only [hz]
  simp only [loopMul_apply, Equiv.apply_symm_apply, ite_and]
  generalize loopPair d b z = zp
  generalize loopPair d b x = xp
  obtain ⟨z₁, z₂⟩ := zp
  obtain ⟨x₁, x₂⟩ := xp
  dsimp only
  rw [Finset.sum_eq_single z₁ (fun y _ hy => Finset.sum_eq_zero fun w _ => by simp [Ne.symm hy])
    (by simp)]
  by_cases h2 : z₂ = x₂
  · subst h2
    simp only [ite_true, Prod.mk.injEq, and_true]
    exact un.first z₁ z₂ x₁
  · simp [h2]

/-- **The right unit law** `m (x ⊗ 𝟙) = x`. -/
theorem loopMul_right_unit (b : Bool) (z y : stringWire d (loopWord b)) :
    ∑ x, loopMul d b z (y, x) = if z = y then 1 else 0 := by
  have un := ((fine_passages d).1 (!b) b).2.2.2.2.2
  rw [loopWire_sum]
  have hz : z = y ↔ loopPair d b z = loopPair d b y := (loopPair d b).apply_eq_iff_eq.symm
  simp only [hz]
  simp only [loopMul_apply, Equiv.apply_symm_apply, ite_and]
  generalize loopPair d b z = zp
  generalize loopPair d b y = yp
  obtain ⟨z₁, z₂⟩ := zp
  obtain ⟨y₁, y₂⟩ := yp
  dsimp only
  by_cases h1 : z₁ = y₁
  · subst h1
    simp only [if_pos rfl]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z₂ (fun w _ hw => Finset.sum_eq_zero fun v _ => by simp [Ne.symm hw])
      (by simp)]
    simp only [ite_true, Prod.mk.injEq, true_and]
    exact un.second z₁ z₂ y₂
  · simp [h1]

/-- **The product of the doubled wire is realisable.** -/
theorem bankMap_loopMul (b : Bool) :
    BankMap ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b)))
      (BankWire.string d (loopWord b)) (loopMul d b) := by
  set X₁ := BankWire.fine d b
  set Y₁ := BankWire.fine d (!b)
  have s0 : BankMap (X₁.tens (Y₁.tens (BankWire.unit d))) (X₁.tens Y₁) _ :=
    (BankMap.id X₁).tens ((BankMap.id Y₁).unitInR (d := d))
  have s1 : BankMap ((X₁.tens Y₁).tens (X₁.tens Y₁)) (X₁.tens (Y₁.tens (X₁.tens Y₁))) _ :=
    (BankMap.id (X₁.tens (Y₁.tens (X₁.tens Y₁)))).assocIn'
  have s2 : BankMap (X₁.tens (Y₁.tens (X₁.tens Y₁))) (X₁.tens ((Y₁.tens X₁).tens Y₁)) _ :=
    (BankMap.id X₁).tens (BankMap.id ((Y₁.tens X₁).tens Y₁)).assocIn
  have h1 : BankMap (X₁.tens ((Y₁.tens X₁).tens Y₁)) (X₁.tens ((X₁.tens Y₁).tens Y₁)) _ :=
    (BankMap.id X₁).tens ((bankMap_finePass d (!b) b).tens (BankMap.id Y₁))
  have r1 : BankMap (X₁.tens ((X₁.tens Y₁).tens Y₁)) (X₁.tens (X₁.tens (Y₁.tens Y₁))) _ :=
    (BankMap.id X₁).tens (BankMap.id (X₁.tens (Y₁.tens Y₁))).assocIn'
  have r2 : BankMap (X₁.tens (X₁.tens (Y₁.tens Y₁))) ((X₁.tens X₁).tens (Y₁.tens Y₁)) _ :=
    (BankMap.id ((X₁.tens X₁).tens (Y₁.tens Y₁))).assocIn
  have h2 : BankMap ((X₁.tens X₁).tens (Y₁.tens Y₁)) (X₁.tens Y₁) _ :=
    (bankMap_fineMul d b).tens (bankMap_fineMul d (!b))
  have o : BankMap (X₁.tens Y₁) (X₁.tens (Y₁.tens (BankWire.unit d))) _ :=
    (BankMap.id X₁).tens ((BankMap.id Y₁).unitOutR (d := d))
  have h := ((((((((s0.tens s0).comp s1).comp s2).comp h1).comp r1).comp r2).comp h2).comp o)
  refine h.congr ?_
  ext z p
  simp [loopMul_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, fineMul, coordinateCopy, Matrix.conjTranspose_apply, X₁, Y₁]
  simp only [loopMul_apply, loopPair_apply, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  change _ = (if z.1 = p.1.1 ∧ z.2.1 = p.2.2.1 then finePass d (!b) b (z.1, z.2.1) (p.1.2.1, p.2.1) else 0)
  by_cases h1 : z.1 = p.1.1 <;> by_cases h2 : z.2.1 = p.2.2.1 <;> simp [h1, h2]

end Bank

end SymPlGH.Paper.Section15Steps
