module

public import SymPlGH.Paper.Section13DiagramsCentralMapsReading

/-!
# Idempotent states in coordinates (Section 13)

In coordinates of the diagrams with central maps every product is COPY. So a state of a code that is idempotent
under its product is read as a `0/1` column (`Coords.read_idempotentPoint`), and so is a state of a pair `a ⊗ a`
idempotent under the product of the pair, the two products after the exchange of the two middle letters
(`Coords.read_pairMul`, `Coords.read_idempotentState`): the product of the pair is read as COPY on the pairs of labels.

The count of the labels of a code over the pairs of labels of another one (`Coords.read_pairCount`) is restated with
its premises as identities of matrices between words (`Coords.read_pairCount_of_matrices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace FrobCodeFamily.CentralMaps

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {E : F.CentralMaps}

/-- **The product of a pair** `a ⊗ a`: the two middle letters exchanged, then the product of `a` on each half. -/
def pairProduct (E : F.CentralMaps) (a : σ) :
    (E.letter a ⊗ E.letter a) ⊗ (E.letter a ⊗ E.letter a) ⟶ E.letter a ⊗ E.letter a :=
  (show (E.letter a ⊗ E.letter a) ⊗ (E.letter a ⊗ E.letter a) ⟶ (E.letter a ⊗ E.letter a) ⊗ (E.letter a ⊗ E.letter a)
    from E.letter a ◁ (E.sym a a ▷ E.letter a)) ≫ (E.mul a ⊗ₘ E.mul a)

variable (C : E.Coords)

theorem leftUnitor_inv_unit : (λ_ (𝟙_ E.Diag)).inv = 𝟙 _ := by
  rw [Diag.leftUnitor_inv]
  rfl

/-- **A state idempotent under the product of its code is read as a `0/1` column.** -/
theorem Coords.read_idempotentPoint {s : σ} (x : 𝟙_ E.Diag ⟶ E.letter s)
    (hx : (λ_ (𝟙_ E.Diag)).inv ≫ (x ⊗ₘ x) ≫ E.mul s = x) (i : C.X s) :
    C.read [] [s] x ((wordOne C.X s).symm i) () = 0 ∨ C.read [] [s] x ((wordOne C.X s).symm i) () = 1 := by
  classical
  rw [leftUnitor_inv_unit, Category.id_comp] at hx
  have h := congrArg (C.read [] [s]) hx
  rw [C.read_comp] at h
  erw [C.read_mul s, C.read_kron x x] at h
  have e := congrFun (congrFun h ((wordOne C.X s).symm i)) ()
  erw [Matrix.mul_apply, ← (wordTwo C.X s s).symm.sum_comp] at e
  have hw : ∀ y y' : C.X s, wordAppend C.X [s] [s] ((wordTwo C.X s s).symm (y, y')) =
      ((wordOne C.X s).symm y, (wordOne C.X s).symm y') := fun _ _ => rfl
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, copyProduct, hw, Matrix.kroneckerMap_apply] at e
  rw [Fintype.sum_prod_type] at e
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] at e
  set r := C.read [] [s] x ((wordOne C.X s).symm i) ()
  have e' : r * (r - 1) = 0 := by
    have : r * r = r := e
    linear_combination this
  rcases mul_eq_zero.mp e' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- A point of the word of four letters `a a a a`. -/
def Coords.pt4 {a : σ} (i j k l : C.X a) : wordOf C.X [a, a, a, a] :=
  (wordAppend C.X [a, a] [a, a]).symm ((wordTwo C.X a a).symm (i, j), (wordTwo C.X a a).symm (k, l))

theorem Coords.pt4_surj {a : σ} (y : wordOf C.X [a, a, a, a]) : ∃ i j k l, y = C.pt4 i j k l := by
  obtain ⟨y1, y2, y3, y4, u⟩ := y
  exact ⟨y1, y2, y3, y4, rfl⟩

theorem Coords.pt4_inj {a : σ} {i j k l i' j' k' l' : C.X a} :
    C.pt4 i j k l = C.pt4 i' j' k' l' ↔ i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  constructor
  · intro h
    have h' := congrArg (fun y => (wordTwo C.X a a (wordAppend C.X [a, a] [a, a] y).1,
      wordTwo C.X a a (wordAppend C.X [a, a] [a, a] y).2)) h
    simp only [Coords.pt4, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact ⟨h'.1.1, h'.1.2, h'.2.1, h'.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- The product of `a` on each half of the word `a a a a`, in coordinates: COPY twice. -/
theorem Coords.read_mulMul_apply (a : σ) (i j z1 z2 z3 z4 : C.X a) :
    C.read [a, a, a, a] [a, a] (E.mul a ⊗ₘ E.mul a) ((wordTwo C.X a a).symm (i, j)) (C.pt4 z1 z2 z3 z4) =
      if z1 = i ∧ z2 = i ∧ z3 = j ∧ z4 = j then 1 else 0 := by
  rw [show C.read [a, a, a, a] [a, a] (E.mul a ⊗ₘ E.mul a) =
      C.read ([a, a] ++ [a, a]) ([a] ++ [a]) (E.mul a ⊗ₘ E.mul a) from rfl, C.read_kron, C.read_mul]
  show copyProduct (C.X a) i (z1, z2) * copyProduct (C.X a) j (z3, z4) = _
  simp only [copyProduct]
  by_cases h1 : z1 = i <;> by_cases h2 : z2 = i <;> by_cases h3 : z3 = j <;> by_cases h4 : z4 = j <;>
    simp [h1, h2, h3, h4]

/-- The exchange of the two middle letters of `a a a a`, in coordinates: the literal exchange. -/
theorem Coords.read_middle_apply (a : σ) (z1 z2 z3 z4 y1 y2 y3 y4 : C.X a) :
    C.read [a, a, a, a] [a, a, a, a] (𝟙 (E.letter a) ⊗ₘ (E.sym a a ⊗ₘ 𝟙 (E.letter a)))
        (C.pt4 z1 z2 z3 z4) (C.pt4 y1 y2 y3 y4) =
      if z1 = y1 ∧ z2 = y3 ∧ z3 = y2 ∧ z4 = y4 then 1 else 0 := by
  rw [show C.read [a, a, a, a] [a, a, a, a] (𝟙 (E.letter a) ⊗ₘ (E.sym a a ⊗ₘ 𝟙 (E.letter a))) =
      C.read ([a] ++ ([a, a] ++ [a])) ([a] ++ ([a, a] ++ [a]))
        (𝟙 (E.letter a) ⊗ₘ (E.sym a a ⊗ₘ 𝟙 (E.letter a))) from rfl, C.read_kron, C.read_kron,
    show C.read [a] [a] (𝟙 (E.letter a)) = 1 from C.read_id [a], C.read_sym]
  show (1 : Matrix (wordOf C.X [a]) (wordOf C.X [a]) ℂ) ((wordOne C.X a).symm z1) ((wordOne C.X a).symm y1) *
      ((coordinateCodeExchange (D := C.X a) (X := C.X a)) (z2, z3) (y2, y3) *
        (1 : Matrix (wordOf C.X [a]) (wordOf C.X [a]) ℂ) ((wordOne C.X a).symm z4) ((wordOne C.X a).symm y4)) = _
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
  by_cases h1 : z1 = y1 <;> by_cases h2 : z2 = y3 <;> by_cases h3 : z3 = y2 <;> by_cases h4 : z4 = y4 <;>
    simp [h1, h2, h3, h4]

theorem Coords.read_pairMul (a : σ) :
    C.read [a, a, a, a] [a, a] (E.pairProduct a) = C.read [a, a, a, a] [a, a] (E.mul a ⊗ₘ E.mul a) *
      C.read [a, a, a, a] [a, a, a, a] (𝟙 (E.letter a) ⊗ₘ (E.sym a a ⊗ₘ 𝟙 (E.letter a))) := by
  unfold pairProduct
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  exact C.read_comp _ _

/-- **The product of a pair is read as COPY on the pairs of labels**: the row of `(i, j)` is the point `(i, j, i, j)`
of the word of four letters. -/
theorem Coords.read_pairMul_apply (a : σ) (i j y1 y2 y3 y4 : C.X a) :
    C.read [a, a, a, a] [a, a] (E.pairProduct a) ((wordTwo C.X a a).symm (i, j)) (C.pt4 y1 y2 y3 y4) =
      if y1 = i ∧ y2 = j ∧ y3 = i ∧ y4 = j then 1 else 0 := by
  classical
  rw [C.read_pairMul, Matrix.mul_apply, Fintype.sum_eq_single (C.pt4 i i j j)]
  · rw [C.read_mulMul_apply, if_pos ⟨rfl, rfl, rfl, rfl⟩, one_mul, C.read_middle_apply]
    exact if_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩⟩ rfl rfl
  · intro z hz
    obtain ⟨z1, z2, z3, z4, rfl⟩ := C.pt4_surj z
    rw [C.read_mulMul_apply, if_neg, zero_mul]
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hz rfl

/-- **A state of a pair idempotent under the product of the pair is read as a `0/1` column** on the pairs of
labels. -/
theorem Coords.read_idempotentState {a : σ} (p : 𝟙_ E.Diag ⟶ E.letter a ⊗ E.letter a)
    (hp : (λ_ (𝟙_ E.Diag)).inv ≫ (p ⊗ₘ p) ≫ E.pairProduct a = p) (i j : C.X a) :
    C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) () = 0 ∨
      C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) () = 1 := by
  classical
  rw [leftUnitor_inv_unit, Category.id_comp] at hp
  have h : C.read [a, a, a, a] [a, a] (E.pairProduct a) * C.read [] [a, a, a, a] (p ⊗ₘ p) = C.read [] [a, a] p := by
    have h0 := congrArg (C.read [] [a, a]) hp
    erw [C.read_comp] at h0
    exact h0
  have e := congrFun (congrFun h ((wordTwo C.X a a).symm (i, j))) ()
  erw [Matrix.mul_apply] at e
  rw [Fintype.sum_eq_single (C.pt4 i j i j)] at e
  · rw [C.read_pairMul_apply, if_pos ⟨rfl, rfl, rfl, rfl⟩, one_mul,
      show C.read [] [a, a, a, a] (p ⊗ₘ p) = C.read ([] ++ []) ([a, a] ++ [a, a]) (p ⊗ₘ p) from rfl] at e
    erw [C.read_kron p p] at e
    set r := C.read [] [a, a] p ((wordTwo C.X a a).symm (i, j)) ()
    have hr : r * r = r := e
    have e' : r * (r - 1) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp e' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · intro y hy
    obtain ⟨y1, y2, y3, y4, rfl⟩ := C.pt4_surj y
    rw [C.read_pairMul_apply, if_neg, zero_mul]
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hy rfl

/-- **The count of the labels over the pairs of labels, from identities of matrices**: if two arrows
`φ_L, φ_R : a → b` keep the units and the products, `φ η_a = η_b` and `φ m_a = m_b (φ ⊗ φ)`, and
`η_b^* m_b (φ_L ⊗ φ_R) = κ (η_a^* ⊗ η_a^*)` as matrices between the words, then in coordinates the labels of `b` lie
over the pairs `(π_L x, π_R x)` of labels of `a`, `κ` of them over each pair (`Coords.read_pairCount`). -/
theorem Coords.read_pairCount_of_matrices {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : φL.1 * F.unitGen a = F.unitGen b)
    (hmL : φL.1 * F.mulGen a = F.mulGen b * (id (wordKron φL.1 φL.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    (huR : φR.1 * F.unitGen a = F.unitGen b)
    (hmR : φR.1 * F.mulGen a = F.mulGen b * (id (wordKron φR.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    (κ : ℂ)
    (hD : (F.unitGen b)ᴴ * F.mulGen b * (id (wordKron φL.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ) =
      κ • (id (wordKron (F.unitGen a)ᴴ (F.unitGen a)ᴴ) : Matrix (F.word []) (F.word [a, a]) ℂ)) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∀ i j, ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = κ := by
  refine C.read_pairCount φL φR (Diag.hom_ext huL) (Diag.hom_ext hmL) (Diag.hom_ext huR) (Diag.hom_ext hmR) κ
    (Diag.hom_ext ?_)
  have hl : (λ_ (𝟙_ E.Diag)).hom = 𝟙 _ := by
    rw [Diag.leftUnitor_hom]
    rfl
  rw [hl, Category.comp_id]
  exact hD

/-- **The state of the count** of two arrows `φ_L, φ_R : a → b`: `p = (κ^*)^{-1} (η_b^* m_b (φ_L ⊗ φ_R))^*`, so that
`η_b^* m_b (φ_L ⊗ φ_R) = κ p^*`. -/
def countState {a b : σ} (φL φR : E.letter a ⟶ E.letter b) (κ : ℂ) : 𝟙_ E.Diag ⟶ E.letter a ⊗ E.letter a :=
  (star κ)⁻¹ • (Diag.monoidalDagger E).adjoint ((φL ⊗ₘ φR) ≫ E.mul b ≫ (Diag.monoidalDagger E).adjoint (E.unit b))

theorem countState_val {a b : σ} (φL φR : E.letter a ⟶ E.letter b) (κ : ℂ) :
    (countState φL φR κ).1 = (star κ)⁻¹ • ((F.unitGen b)ᴴ * F.mulGen b *
      (id (wordKron φL.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))ᴴ := rfl

/-- The count of two arrows is `κ` times the adjoint of their state of the count. -/
theorem count_eq_smul_countState {a b : σ} (φL φR : E.letter a ⟶ E.letter b) {κ : ℂ} (hκ : κ ≠ 0) :
    (φL ⊗ₘ φR) ≫ E.mul b ≫ (Diag.monoidalDagger E).adjoint (E.unit b) =
      κ • (Diag.monoidalDagger E).adjoint (countState φL φR κ) := by
  refine Diag.hom_ext ?_
  show _ = κ • ((star κ)⁻¹ • ((F.unitGen b)ᴴ * F.mulGen b *
      (id (wordKron φL.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))ᴴ)ᴴ
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, smul_smul, star_inv₀, star_star,
    mul_inv_cancel₀ hκ, one_smul]
  rfl

/-- **The count over the classes**: if two arrows `φ_L, φ_R : a → b` keep the units and the products and their state of
the count `p` is idempotent under the product of the pair, then in coordinates `p` is read as a `0/1` column, the
indicator of a relation on the labels of `a`, and the number of the labels of `b` over `(i, j)` is `κ` when `p` reads
`1` at `(i, j)` and `0` when it reads `0`. -/
theorem Coords.read_pairCount_classes {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : E.unit a ≫ φL = E.unit b) (hmL : E.mul a ≫ φL = (φL ⊗ₘ φL) ≫ E.mul b)
    (huR : E.unit a ≫ φR = E.unit b) (hmR : E.mul a ≫ φR = (φR ⊗ₘ φR) ≫ E.mul b) {κ : ℂ} (hκ : κ ≠ 0)
    (hp : (λ_ (𝟙_ E.Diag)).inv ≫ (countState φL φR κ ⊗ₘ countState φL φR κ) ≫ E.pairProduct a =
      countState φL φR κ) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∀ i j, (C.read [] [a, a] (countState φL φR κ) ((wordTwo C.X a a).symm (i, j)) () = 1 ∧
          ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = κ) ∨
        (C.read [] [a, a] (countState φL φR κ) ((wordTwo C.X a a).symm (i, j)) () = 0 ∧
          ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = 0) := by
  obtain ⟨πL, πR, hL, hR, hc⟩ := C.read_pairCount_state φL φR huL hmL huR hmR κ (countState φL φR κ)
    (count_eq_smul_countState φL φR hκ)
  refine ⟨πL, πR, hL, hR, fun i j => ?_⟩
  rcases C.read_idempotentState (countState φL φR κ) hp i j with h0 | h1
  · exact Or.inr ⟨h0, by rw [hc, h0, star_zero, mul_zero]⟩
  · exact Or.inl ⟨h1, by rw [hc, h1, star_one, mul_one]⟩

/-- **The count over the classes, from identities of matrices**: `φ η_a = η_b`, `φ m_a = m_b (φ ⊗ φ)` for `φ_L` and
`φ_R`; a state `p` of `a ⊗ a` with `η_b^* m_b (φ_L ⊗ φ_R) = κ p^*` (`κ ≠ 0`), idempotent under the product of the pair
(the products of `a` after the exchange of the middle letters). Then in coordinates the labels of `b` lie over the
pairs `(π_L x, π_R x)` of labels of `a`; there is a relation `R` on the labels of `a`, read from `p`, with `κ` labels
over each pair in `R` and none over a pair outside `R`. -/
theorem Coords.read_pairCount_classes_of_matrices {a b : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : φL.1 * F.unitGen a = F.unitGen b)
    (hmL : φL.1 * F.mulGen a = F.mulGen b * (id (wordKron φL.1 φL.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    (huR : φR.1 * F.unitGen a = F.unitGen b)
    (hmR : φR.1 * F.mulGen a = F.mulGen b * (id (wordKron φR.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    {κ : ℂ} (hκ : κ ≠ 0) (p : Matrix (F.word [a, a]) (F.word []) ℂ)
    (hD : (F.unitGen b)ᴴ * F.mulGen b * (id (wordKron φL.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ) =
      κ • pᴴ)
    (hp : (id (wordKron (F.mulGen a) (F.mulGen a)) : Matrix (F.word [a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (F.wordProj [a]) (wordKron (F.crossGen a a) (F.wordProj [a]))) :
          Matrix (F.word [a, a, a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron p p) : Matrix (F.word [a, a, a, a]) (F.word []) ℂ) = p) :
    ∃ πL πR : C.X b → C.X a, (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      ∃ R : C.X a → C.X a → Prop, ∀ i j,
        (R i j ∧ ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = κ) ∨
          (¬ R i j ∧ ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = 0) := by
  have hpv : (countState φL φR κ).1 = p := by
    rw [countState_val, hD, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, smul_smul,
      inv_mul_cancel₀ (star_ne_zero.mpr hκ), one_smul]
  have hp' : (λ_ (𝟙_ E.Diag)).inv ≫ (countState φL φR κ ⊗ₘ countState φL φR κ) ≫ E.pairProduct a =
      countState φL φR κ := by
    rw [leftUnitor_inv_unit, Category.id_comp]
    refine Diag.hom_ext ?_
    show (id (wordKron (F.mulGen a) (F.mulGen a)) : Matrix (F.word [a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (F.wordProj [a]) (wordKron (F.crossGen a a) (F.wordProj [a]))) :
          Matrix (F.word [a, a, a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (countState φL φR κ).1 (countState φL φR κ).1) :
          Matrix (F.word [a, a, a, a]) (F.word []) ℂ) = (countState φL φR κ).1
    rw [hpv]
    exact hp
  obtain ⟨πL, πR, hL, hR, hc⟩ := C.read_pairCount_classes φL φR (Diag.hom_ext huL) (Diag.hom_ext hmL)
    (Diag.hom_ext huR) (Diag.hom_ext hmR) hκ hp'
  refine ⟨πL, πR, hL, hR, fun i j => C.read [] [a, a] (countState φL φR κ) ((wordTwo C.X a a).symm (i, j)) () = 1,
    fun i j => ?_⟩
  rcases hc i j with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨fun h => zero_ne_one (h0.symm.trans h), h2⟩

end FrobCodeFamily.CentralMaps

end SymPlGH.Evaluation.Odd.Codes
