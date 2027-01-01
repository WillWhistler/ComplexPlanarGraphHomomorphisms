module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCapRead

/-!
# The leaf law through the cap at one pair of labels

See Section 17.

The leaf law through the cap (`RegularFibre.leaf_cap_law`) at one pair of labels `(p, c)` uses its hypotheses only at
the labels it sees: the cap at `(p, c)`, the coupon to one letter at `(p, b)` for every `b`, and the two operators of
the strand only on the point `η` at every `(b, b)`, not as operators. So the law holds for families that agree on the
point without agreeing as operators, as the left and the right multiplications by a vector do on the unit, and for
families depending on the left label `p` (`RegularFibre.leaf_cap_law_at`, `leaf_cap_of_read_at`). Scaling a family
scales the operator at every position of a word (`RegularFibre.shapeAt_smul_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- **Scaling a family scales the operator at every position of a word.** -/
theorem shapeAt_smul_lt (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (s : ℂ) : ∀ (w : List (Fin n)) (k : ℕ), k < w.length → ∀ a c : Lab,
      shapeAt Pp.fibre σ (fun z a' b' => s • H z a' b') w k a c = s • shapeAt Pp.fibre σ H w k a c
  | [], _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: w, 0, _, a, c => by
    simp only [shapeAt, relKron, Matrix.smul_kronecker]
    have hb : ∀ K : ∀ b, Matrix (Pp.fibre.Idx (.letter (σ x)) a b × Pp.fibre.Idx (ofList σ w) b c)
        (Pp.fibre.Idx (.letter (σ x)) a b × Pp.fibre.Idx (ofList σ w) b c) ℂ,
        (blockDiagonal' fun b => s • K b) = s • blockDiagonal' K := fun K => blockDiagonal'_smul s K
    rw [hb, Matrix.mul_smul, Matrix.smul_mul]
  | x :: w, k + 1, hk, a, c => by
    have ih := shapeAt_smul_lt H s w k (by simp only [List.length_cons] at hk; omega)
    simp only [shapeAt]
    rw [show shapeAt Pp.fibre σ (fun z a' b' => s • H z a' b') w k =
      fun a' b' => s • shapeAt Pp.fibre σ H w k a' b' from funext fun a' => funext fun b' => ih a' b']
    simp only [relKron, Matrix.kronecker_smul]
    have hb : ∀ K : ∀ b, Matrix (Pp.fibre.Idx (.letter (σ x)) a b × Pp.fibre.Idx (ofList σ w) b c)
        (Pp.fibre.Idx (.letter (σ x)) a b × Pp.fibre.Idx (ofList σ w) b c) ℂ,
        (blockDiagonal' fun b => s • K b) = s • blockDiagonal' K := fun K => blockDiagonal'_smul s K
    rw [hb, Matrix.mul_smul, Matrix.smul_mul]

/-- **Operators agreeing on a point of a letter at `(c, c)` agree on the point beside a letter, at `(p, c)`.** -/
theorem pointBeside_shape_at {x a : Fin n} (η : F.homSpan .empty (ofList σ [a]))
    (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (p c : Lab)
    (hH : shapeAt Pp.fibre σ H [a] 0 c c * R.map η c c = shapeAt Pp.fibre σ H' [a] 0 c c * R.map η c c) :
    shapeAt Pp.fibre σ H [x, a] 1 p c * R.map (pointBeside (.letter (σ x)) η) p c =
      shapeAt Pp.fibre σ H' [x, a] 1 p c * R.map (pointBeside (.letter (σ x)) η) p c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v e => ?_
  have h1 : R.map (pointBeside (.letter (σ x)) η) p c *ᵥ (R.J (.letter (σ x)) .empty p c *ᵥ relTensorVec b v e) =
      R.J (.letter (σ x)) (ofList σ [a]) p c *ᵥ relTensorVec b v (R.map η b c *ᵥ e) := by
    have hn := R.j_natural ⟨1, F.one_mem (.letter (σ x))⟩ η p c b v e
    rw [R.map_one, one_mulVec] at hn
    exact hn
  have h2 : ∀ (K : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ),
      shapeAt Pp.fibre σ K [x, a] 1 p c *ᵥ (R.J (.letter (σ x)) (ofList σ [a]) p c *ᵥ
        relTensorVec b v (R.map η b c *ᵥ e)) =
      R.J (.letter (σ x)) (ofList σ [a]) p c *ᵥ relTensorVec b v (shapeAt Pp.fibre σ K [a] 0 b c *ᵥ
        (R.map η b c *ᵥ e)) :=
    fun K => RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ K x [a] 0 p c b v _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  erw [h1]
  rw [h2 H, h2 H']
  by_cases hb : b = c
  · subst hb
    simp only [mulVec_mulVec, hH]
  · rw [R.unit_vec_zero hb e, mulVec_zero, mulVec_zero, mulVec_zero]

/-- **Operators at the head agreeing after a map of the head letter at `(a, b)` for every `b` agree after the map
beside the rest, at `(a, c)`.** -/
theorem kronRest_shape_zero_at {x z : Fin n} (E : F.homSpan (.letter (σ x)) (.letter (σ z))) (w : List (Fin n))
    (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (a c : Lab)
    (hE : ∀ b, H z a b * R.map E a b = H' z a b * R.map E a b) :
    shapeAt Pp.fibre σ H (z :: w) 0 a c * R.map (kronRest σ E w) a c =
      shapeAt Pp.fibre σ H' (z :: w) 0 a c * R.map (kronRest σ E w) a c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v t => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine (congrArg (shapeAt Pp.fibre σ H (z :: w) 0 a c *ᵥ ·) (R.kronRest_mulVec σ E w a c b v t)).trans ?_
  refine Eq.trans ?_ (congrArg (shapeAt Pp.fibre σ H' (z :: w) 0 a c *ᵥ ·) (R.kronRest_mulVec σ E w a c b v t)).symm
  refine (RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H z w a c b (R.map E a b *ᵥ v) t).trans ?_
  refine Eq.trans ?_ (RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H' z w a c b (R.map E a b *ᵥ v) t).symm
  rw [mulVec_mulVec, mulVec_mulVec, hE]

/-- **The endpoint carries the right multiplication of its letter to the twisted left multiplication at `(p, c)`.** -/
theorem endPt_law_at {x z a : Fin n} (Fd : F.homSpan (ofList σ [x, a]) (ofList σ [z]))
    (η : F.homSpan .empty (ofList σ [a]))
    (HL HR HL' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (p c : Lab)
    (hFL : shapeAt Pp.fibre σ HL' [z] 0 p c * R.map Fd p c = R.map Fd p c * shapeAt Pp.fibre σ HL [x, a] 1 p c)
    (hFR : shapeAt Pp.fibre σ HR [z] 0 p c * R.map Fd p c = R.map Fd p c * shapeAt Pp.fibre σ HR [x, a] 1 p c)
    (hcen : shapeAt Pp.fibre σ HR [a] 0 c c * R.map η c c = shapeAt Pp.fibre σ HL [a] 0 c c * R.map η c c) :
    HR z p c * R.map (endPt σ Fd η) p c = HL' z p c * R.map (endPt σ Fd η) p c := by
  have key : shapeAt Pp.fibre σ HR [z] 0 p c * (R.map Fd p c * (R.map (pointBeside (.letter (σ x)) η) p c *
      R.map (unitRInv (.letter (σ x))) p c)) = shapeAt Pp.fibre σ HL' [z] 0 p c * (R.map Fd p c *
      (R.map (pointBeside (.letter (σ x)) η) p c * R.map (unitRInv (.letter (σ x))) p c)) := by
    calc _ = (shapeAt Pp.fibre σ HR [z] 0 p c * R.map Fd p c) * (R.map (pointBeside (.letter (σ x)) η) p c *
          R.map (unitRInv (.letter (σ x))) p c) := (Matrix.mul_assoc _ _ _).symm
      _ = R.map Fd p c * ((shapeAt Pp.fibre σ HR [x, a] 1 p c * R.map (pointBeside (.letter (σ x)) η) p c) *
          R.map (unitRInv (.letter (σ x))) p c) := by rw [hFR]; simp only [Matrix.mul_assoc]
      _ = R.map Fd p c * ((shapeAt Pp.fibre σ HL [x, a] 1 p c * R.map (pointBeside (.letter (σ x)) η) p c) *
          R.map (unitRInv (.letter (σ x))) p c) := by
            rw [R.pointBeside_shape_at σ Pp η HR HL p c hcen]
      _ = (shapeAt Pp.fibre σ HL' [z] 0 p c * R.map Fd p c) * (R.map (pointBeside (.letter (σ x)) η) p c *
          R.map (unitRInv (.letter (σ x))) p c) := by rw [hFL]; simp only [Matrix.mul_assoc]
      _ = _ := Matrix.mul_assoc _ _ _
  rw [R.map_endPt σ Fd η p c, ← Matrix.mul_assoc, R.unitR_shape_one σ Pp z HR p c, Matrix.mul_assoc, key,
    ← Matrix.mul_assoc, ← R.unitR_shape_one σ Pp z HL' p c, Matrix.mul_assoc]

/-- **The leaf law through the cap at `(p, c)`**, from the laws of the cap at `(p, c)`, of the coupon to one letter at
`(p, b)` and of the two families on the point at `(b, b)`. -/
theorem leaf_cap_law_at {Z : Word L} {x y z a : Fin n} (g : F.homSpan (ofList σ [x, y]) Z)
    (κ : F.homSpan (ofList σ [z, y]) Z) (Fd : F.homSpan (ofList σ [x, a]) (ofList σ [z]))
    (η : F.homSpan .empty (ofList σ [a])) (c₀ : ℂ) (hg : g.1 = c₀ • (κ.1 * (kronRest σ (endPt σ Fd η) [y]).1))
    (HL HR HL' HR' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (p c : Lab)
    (hK1 : R.map κ p c * shapeAt Pp.fibre σ HR [z, y] 0 p c = R.map κ p c * shapeAt Pp.fibre σ HL [z, y] 1 p c)
    (hK2 : R.map κ p c * shapeAt Pp.fibre σ HL' [z, y] 0 p c = R.map κ p c * shapeAt Pp.fibre σ HR' [z, y] 1 p c)
    (hFL : ∀ b, shapeAt Pp.fibre σ HL' [z] 0 p b * R.map Fd p b = R.map Fd p b * shapeAt Pp.fibre σ HL [x, a] 1 p b)
    (hFR : ∀ b, shapeAt Pp.fibre σ HR [z] 0 p b * R.map Fd p b = R.map Fd p b * shapeAt Pp.fibre σ HR [x, a] 1 p b)
    (hcen : ∀ b, shapeAt Pp.fibre σ HR [a] 0 b b * R.map η b b = shapeAt Pp.fibre σ HL [a] 0 b b * R.map η b b) :
    R.map g p c * shapeAt Pp.fibre σ HL [x, y] 1 p c = R.map g p c * shapeAt Pp.fibre σ HR' [x, y] 1 p c := by
  have hm : R.map g p c = c₀ • (R.map κ p c * R.map (kronRest σ (endPt σ Fd η) [y]) p c) := by
    rw [← R.map_comp, ← R.map_smul]
    exact congrArg (fun f => R.map f p c) (Subtype.ext hg)
  rw [hm, Matrix.smul_mul, Matrix.smul_mul]
  refine congrArg (c₀ • ·) ?_
  have s1 := R.kronRest_shape_succ σ Pp (endPt σ Fd η) [y] HL 0 p c
  have s2 := R.kronRest_shape_succ σ Pp (endPt σ Fd η) [y] HR' 0 p c
  simp only [zero_add] at s1 s2
  rw [Matrix.mul_assoc, s1, ← Matrix.mul_assoc, ← hK1, Matrix.mul_assoc,
    R.kronRest_shape_zero_at σ Pp _ [y] HR HL' p c
      (fun b => R.endPt_law_at σ Pp Fd η HL HR HL' p b (hFL b) (hFR b) (hcen b)), ← Matrix.mul_assoc,
    hK2, Matrix.mul_assoc, ← s2, ← Matrix.mul_assoc]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- **The leaf law through the cap from the readings, at one pair of labels.** -/
theorem leaf_cap_of_read_at [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Rg : RegularFibre F Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
    (Pp : PlainPalette Rg line neutral evenSort reader) {x y z a : Fin n} (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : List (Fin n))
    (h₁ : w₁ = [x, y]) (h₂ : w₂ = []) (h₃ : w₃ = [z, y]) (h₄ : w₄ = []) (h₅ : w₅ = [x, a]) (h₆ : w₆ = [z])
    (h₇ : w₇ = []) (h₈ : w₈ = [a]) (g : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (κ : F.homSpan (ofList σ w₃) (ofList σ w₄)) (Fd : F.homSpan (ofList σ w₅) (ofList σ w₆))
    (η : F.homSpan (ofList σ w₇) (ofList σ w₈)) (lg : Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ y)) ⟶ 𝟙_ Q)
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ 𝟙_ Q)
    (f : Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ z))) (e : 𝟙_ Q ⟶ Rd.w (.letter (σ a)))
    (hg : Rd.G g = (wordTwo Rd σ w₁ x y h₁).hom ≫ lg ≫ (wordZero Rd σ w₂ h₂).inv)
    (hκ : Rd.G κ = (wordTwo Rd σ w₃ z y h₃).hom ≫ k ≫ (wordZero Rd σ w₄ h₄).inv)
    (hF : Rd.G Fd = (wordTwo Rd σ w₅ x a h₅).hom ≫ f ≫ (wordOne Rd σ w₆ z h₆).inv)
    (hη : Rd.G η = (wordZero Rd σ w₇ h₇).hom ≫ e ≫ (wordOne Rd σ w₈ a h₈).inv)
    (hl : lg = (((ρ_ _).inv ≫ (_ ◁ e) ≫ f) ▷ _) ≫ k)
    (HL HR HL' HR' : ∀ x : Fin n, ∀ a b : Lab, Matrix (Rg.Idx (.letter (σ x)) a b) (Rg.Idx (.letter (σ x)) a b) ℂ)
    (p c : Lab)
    (hK1 : Rg.map κ p c * shapeAt Pp.fibre σ HR w₃ 0 p c = Rg.map κ p c * shapeAt Pp.fibre σ HL w₃ 1 p c)
    (hK2 : Rg.map κ p c * shapeAt Pp.fibre σ HL' w₃ 0 p c = Rg.map κ p c * shapeAt Pp.fibre σ HR' w₃ 1 p c)
    (hFL : ∀ b, shapeAt Pp.fibre σ HL' w₆ 0 p b * Rg.map Fd p b = Rg.map Fd p b * shapeAt Pp.fibre σ HL w₅ 1 p b)
    (hFR : ∀ b, shapeAt Pp.fibre σ HR w₆ 0 p b * Rg.map Fd p b = Rg.map Fd p b * shapeAt Pp.fibre σ HR w₅ 1 p b)
    (hcen : ∀ b, shapeAt Pp.fibre σ HR w₈ 0 b b * Rg.map η b b = shapeAt Pp.fibre σ HL w₈ 0 b b * Rg.map η b b) :
    Rg.map g p c * shapeAt Pp.fibre σ HL w₁ 1 p c = Rg.map g p c * shapeAt Pp.fibre σ HR' w₁ 1 p c := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hfac := leaf_factor_of_read Rd σ g κ Fd η (lg ≫ Rd.e₀.inv) (k ≫ Rd.e₀.inv) f e hg hκ hF hη
    (by rw [hl, Category.assoc])
  exact Rg.leaf_cap_law_at σ Pp g κ Fd η 1 (by rw [one_smul]; exact hfac) HL HR HL' HR' p c hK1 hK2 hFL hFR hcen

end SymPlGH.Evaluation.Ordinary.TypedRecord
