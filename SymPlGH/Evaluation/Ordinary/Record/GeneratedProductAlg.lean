module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedAdjoint
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreAlgEntries

/-!
# The generated product and unit of coupons with entries in a subfield

The generated product and unit of a coupon (`genMul`, `genUnit`) are composites of the coupon, its adjoint and the
unitors of a word of one letter, and so are the actions of coupons on an odd letter (`adj12`, `contract12`). Their
entries lie in every subfield of `ℂ` closed under conjugation that contains the entries of the coupons
(`genMul_entriesIn`, `genUnit_entriesIn`, `adj12_entriesIn`, `contract12_entriesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L) {K : Subfield ℂ} (hK : ∀ z ∈ K, star z ∈ K)

include hK in
/-- **The generated product of a coupon has its entries in a conjugation-closed subfield containing those of the
coupon.** -/
theorem genMul_entriesIn (w₁ w₂ : List (Fin n)) (x : Fin n) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) (hc : EntriesIn K c.1) :
    EntriesIn K (genMul σ w₁ w₂ x hw₁ hw₂ c).1 := by
  subst hw₁ hw₂
  exact (entriesIn_ofEquiv _).mul ((hc.conjTranspose hK).mul
    (entriesIn_one.kronecker ((entriesIn_ofEquiv _).conjTranspose hK)))

/-- **The generated unit of a coupon has its entries in a subfield containing those of the coupon.** -/
theorem genUnit_entriesIn (w₀ w₁ : List (Fin n)) (x : Fin n) (hw₀ : w₀ = []) (hw₁ : w₁ = [x])
    (c : F.homSpan (ofList σ w₀) (ofList σ w₁)) (hc : EntriesIn K c.1) :
    EntriesIn K (genUnit σ w₀ w₁ x hw₀ hw₁ c).1 := by
  subst hw₀ hw₁
  exact (entriesIn_ofEquiv _).mul hc

include hK in
/-- **The adjoint of a coupon between right unitors has its entries in a conjugation-closed subfield containing those
of the coupon.** -/
theorem adj12_entriesIn (w₁ w₂ : List (Fin n)) (x z y : Fin n) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) (hc : EntriesIn K c.1) :
    EntriesIn K (adj12 σ w₁ w₂ x z y hw₁ hw₂ c).1 := by
  subst hw₁ hw₂
  exact (entriesIn_ofEquiv _).mul ((hc.conjTranspose hK).mul
    (entriesIn_one.kronecker ((entriesIn_ofEquiv _).conjTranspose hK)))

include hK in
/-- **The contraction of a cup with a cap has its entries in a conjugation-closed subfield containing those of the
cup and the cap.** -/
theorem contract12_entriesIn (w₁ w₂ w₃ w₄ : List (Fin n)) (a x x' : Fin n) (h₁ : w₁ = [a]) (h₂ : w₂ = [x, x'])
    (h₃ : w₃ = [x', x]) (h₄ : w₄ = []) (cup : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (cap : F.homSpan (ofList σ w₃) (ofList σ w₄)) (hcu : EntriesIn K cup.1) (hca : EntriesIn K cap.1) :
    EntriesIn K (contract12 σ w₁ w₂ w₃ w₄ a x x' h₁ h₂ h₃ h₄ cup cap).1 := by
  subst h₁ h₂ h₃ h₄
  have hO : ∀ y : Fin n, EntriesIn K (oneRead (F := F) σ y).1 := fun y => entriesIn_ofEquiv _
  simp only [contract12, qcomp]
  refine (entriesIn_ofEquiv _).mul ((entriesIn_one.kronecker hca).mul ((entriesIn_one.kronecker
    (entriesIn_one.kronecker ((hO x).conjTranspose hK))).mul ((entriesIn_one.kronecker
      ((hO x').kronecker entriesIn_one)).mul ((entriesIn_ofEquiv _).mul ((hcu.kronecker entriesIn_one).mul
        (((hO a).conjTranspose hK).kronecker entriesIn_one))))))

end SymPlGH.Evaluation.Ordinary.TypedRecord
