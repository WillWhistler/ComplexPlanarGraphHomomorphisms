module

public import SymPlGH.Paper.Section15StepsSingleLiftsStrings

/-!
# Section 15.11, Lemma 15.50 ((10f)): the lift of a single wire is dual to itself

For the lift `P` of a single wire `V = F_L` or `F_R` at a place, with the lifted cups `cup^♮ : 𝒩 → (V Vᵛ)^♮` and
`cup'^♮ : 𝒩 → (Vᵛ V)^♮` and the identifications of the lifts of the juxtapositions with the products of the lifts over
`𝒩`, the two snake equations hold: `(cup^{♮*} ⊗ 1)(1 ⊗ cup'^♮) = 1` and `(1 ⊗ cup'^{♮*})(cup^♮ ⊗ 1) = 1` on `P`.
They are the lifts of the two snake identities of `𝔉₁`.

* `snakeCupRight`, `snakeCapLeft`, `snakeCupLeft`, `snakeCapRight`: the maps of the two snake identities on the strings.
* `strCup_snake_left`, `strCup_snake_right`: the snake identities.
* `liftedCup_snake`: the lifted snake equations, for any lifts of the strings.
* `Corner.bothSides_stringLifts_dual`: **Lemma 15.50** in full, at the passages of Lemma 15.39.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

local notation "SW" => stringWire d

/-- The juxtaposition `∅ V → V`. -/
def snakeJuxtE (b : Bool) : Matrix (SW [] × SW [(b, false)]) (SW [(b, false)]) ℂ := stringJuxt d [] [(b, false)]

/-- The juxtaposition `V ∅ → V`. -/
def snakeJuxtE' (b : Bool) : Matrix (SW [(b, false)] × SW []) (SW [(b, false)]) ℂ := stringJuxt d [(b, false)] []

/-- The juxtaposition `(V Vᵛ) V → V Vᵛ V`. -/
def snakeJuxtL (b : Bool) :
    Matrix (SW [(b, false), (b, true)] × SW [(b, false)]) (SW [(b, false), (b, true), (b, false)]) ℂ :=
  stringJuxt d [(b, false), (b, true)] [(b, false)]

/-- The juxtaposition `V (Vᵛ V) → V Vᵛ V`. -/
def snakeJuxtR (b : Bool) :
    Matrix (SW [(b, false)] × SW [(b, true), (b, false)]) (SW [(b, false), (b, true), (b, false)]) ℂ :=
  stringJuxt d [(b, false)] [(b, true), (b, false)]

/-- The cup `∅ → V Vᵛ`. -/
def snakeCup (b : Bool) : Matrix (SW [(b, false), (b, true)]) (SW []) ℂ := strCup d b false

/-- The cup `∅ → Vᵛ V`. -/
def snakeCup' (b : Bool) : Matrix (SW [(b, true), (b, false)]) (SW []) ℂ := strCup d b true

/-- `1 ⊗ cup'`, on the strings, from `V` to `V Vᵛ V`. -/
def snakeCupRight (b : Bool) : Matrix (SW [(b, false), (b, true), (b, false)]) (SW [(b, false)]) ℂ :=
  (snakeJuxtR (d := d) b)ᴴ * ((1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) ⊗ₖ snakeCup' (d := d) b) *
    snakeJuxtE' (d := d) b

/-- `cup^* ⊗ 1`, on the strings, from `V Vᵛ V` to `V`. -/
def snakeCapLeft (b : Bool) : Matrix (SW [(b, false)]) (SW [(b, false), (b, true), (b, false)]) ℂ :=
  (snakeJuxtE (d := d) b)ᴴ * ((snakeCup (d := d) b)ᴴ ⊗ₖ (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ)) *
    snakeJuxtL (d := d) b

/-- `cup ⊗ 1`, on the strings, from `V` to `V Vᵛ V`. -/
def snakeCupLeft (b : Bool) : Matrix (SW [(b, false), (b, true), (b, false)]) (SW [(b, false)]) ℂ :=
  (snakeJuxtL (d := d) b)ᴴ * (snakeCup (d := d) b ⊗ₖ (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ)) *
    snakeJuxtE (d := d) b

/-- `1 ⊗ cup'^*`, on the strings, from `V Vᵛ V` to `V`. -/
def snakeCapRight (b : Bool) : Matrix (SW [(b, false)]) (SW [(b, false), (b, true), (b, false)]) ℂ :=
  (snakeJuxtE' (d := d) b)ᴴ * ((1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) ⊗ₖ (snakeCup' (d := d) b)ᴴ) *
    snakeJuxtR (d := d) b

/-- The entries of a map between juxtapositions, read through `stringJuxt`. -/
theorem stringJuxt_conj_apply {L₁ L₂ L₃ L₄ : List FineLetter} (A : Matrix (SW L₁ × SW L₂) (SW L₃ × SW L₄) ℂ)
    (z : SW (L₁ ++ L₂)) (w : SW (L₃ ++ L₄)) :
    ((stringJuxt d L₁ L₂)ᴴ * A * stringJuxt d L₃ L₄) z w =
      A (stringAppendEquiv d L₁ L₂ z) (stringAppendEquiv d L₃ L₄ w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (stringAppendEquiv d L₃ L₄ w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (stringAppendEquiv d L₁ L₂ z)]
    · simp [stringJuxt]
    · intro p _ hp
      simp only [stringJuxt, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [if_neg (fun e => hp e.symm), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    simp only [stringJuxt, Matrix.of_apply]
    rw [if_neg (fun e => hp e.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A point of `V Vᵛ V` with the same coordinate on the three letters. -/
def snakeDiag (b : Bool) (x : fineWire d b) : SW [(b, false), (b, true), (b, false)] := (x, x, x, PUnit.unit)

theorem stringWire_single_eq_iff (b : Bool) (i j : SW [(b, false)]) : i = j ↔ i.1 = j.1 := by
  obtain ⟨i1, ⟨⟩⟩ := i
  obtain ⟨j1, ⟨⟩⟩ := j
  exact ⟨fun h => congrArg Prod.fst h, fun h => by subst h; rfl⟩

theorem stringWire_single_one_apply (b : Bool) (x y : fineWire d b) :
    (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) (x, PUnit.unit) (y, PUnit.unit) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; rw [if_pos rfl]; exact Matrix.one_apply_eq _
  · rw [if_neg h]; exact Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))

theorem snakeCupRight_apply (b : Bool) (z : SW [(b, false), (b, true), (b, false)]) (w : SW [(b, false)]) :
    snakeCupRight (d := d) b z w = if z.1 = w.1 ∧ z.2.1 = z.2.2.1 then 1 else 0 := by
  obtain ⟨z1, z2, z3, ⟨⟩⟩ := z
  obtain ⟨w1, ⟨⟩⟩ := w
  refine (stringJuxt_conj_apply (d := d) (L₁ := [(b, false)]) (L₂ := [(b, true), (b, false)]) (L₃ := [(b, false)])
    (L₄ := []) ((1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) ⊗ₖ snakeCup' (d := d) b)
    (z1, z2, z3, PUnit.unit) (w1, PUnit.unit)).trans ?_
  change (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) (z1, PUnit.unit) (w1, PUnit.unit) *
      (if z2 = z3 then (1 : ℂ) else 0) = if z1 = w1 ∧ z2 = z3 then 1 else 0
  rw [stringWire_single_one_apply]
  by_cases h1 : z1 = w1 <;> by_cases h2 : z2 = z3 <;> simp [h1, h2]

theorem snakeCapLeft_apply (b : Bool) (w : SW [(b, false)]) (z : SW [(b, false), (b, true), (b, false)]) :
    snakeCapLeft (d := d) b w z = if z.1 = z.2.1 ∧ z.2.2.1 = w.1 then 1 else 0 := by
  obtain ⟨z1, z2, z3, ⟨⟩⟩ := z
  obtain ⟨w1, ⟨⟩⟩ := w
  refine (stringJuxt_conj_apply (d := d) (L₁ := []) (L₂ := [(b, false)]) (L₃ := [(b, false), (b, true)])
    (L₄ := [(b, false)]) ((snakeCup (d := d) b)ᴴ ⊗ₖ (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ))
    (w1, PUnit.unit) (z1, z2, z3, PUnit.unit)).trans ?_
  change star (if z1 = z2 then (1 : ℂ) else 0) *
      (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) (w1, PUnit.unit) (z3, PUnit.unit) =
    if z1 = z2 ∧ z3 = w1 then 1 else 0
  rw [stringWire_single_one_apply]
  by_cases h1 : z1 = z2 <;> by_cases h2 : z3 = w1 <;> simp [h1, h2, eq_comm]

theorem snakeCupLeft_apply (b : Bool) (z : SW [(b, false), (b, true), (b, false)]) (w : SW [(b, false)]) :
    snakeCupLeft (d := d) b z w = if z.1 = z.2.1 ∧ z.2.2.1 = w.1 then 1 else 0 := by
  obtain ⟨z1, z2, z3, ⟨⟩⟩ := z
  obtain ⟨w1, ⟨⟩⟩ := w
  refine (stringJuxt_conj_apply (d := d) (L₁ := [(b, false), (b, true)]) (L₂ := [(b, false)]) (L₃ := [])
    (L₄ := [(b, false)]) (snakeCup (d := d) b ⊗ₖ (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ))
    (z1, z2, z3, PUnit.unit) (w1, PUnit.unit)).trans ?_
  change (if z1 = z2 then (1 : ℂ) else 0) *
      (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) (z3, PUnit.unit) (w1, PUnit.unit) =
    if z1 = z2 ∧ z3 = w1 then 1 else 0
  rw [stringWire_single_one_apply]
  by_cases h1 : z1 = z2 <;> by_cases h2 : z3 = w1 <;> simp [h1, h2]

theorem snakeCapRight_apply (b : Bool) (w : SW [(b, false)]) (z : SW [(b, false), (b, true), (b, false)]) :
    snakeCapRight (d := d) b w z = if z.1 = w.1 ∧ z.2.1 = z.2.2.1 then 1 else 0 := by
  obtain ⟨z1, z2, z3, ⟨⟩⟩ := z
  obtain ⟨w1, ⟨⟩⟩ := w
  refine (stringJuxt_conj_apply (d := d) (L₁ := [(b, false)]) (L₂ := []) (L₃ := [(b, false)])
    (L₄ := [(b, true), (b, false)])
    ((1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) ⊗ₖ (snakeCup' (d := d) b)ᴴ)
    (w1, PUnit.unit) (z1, z2, z3, PUnit.unit)).trans ?_
  change (1 : Matrix (SW [(b, false)]) (SW [(b, false)]) ℂ) (w1, PUnit.unit) (z1, PUnit.unit) *
      star (if z2 = z3 then (1 : ℂ) else 0) = if z1 = w1 ∧ z2 = z3 then 1 else 0
  rw [stringWire_single_one_apply]
  by_cases h1 : z1 = w1 <;> by_cases h2 : z2 = z3 <;> simp [h1, h2, eq_comm]

theorem snakeDiag_eq (b : Bool) (z : SW [(b, false), (b, true), (b, false)]) (x : fineWire d b)
    (h1 : z.1 = x) (h2 : z.2.1 = x) (h3 : z.2.2.1 = x) : z = snakeDiag (d := d) b x := by
  obtain ⟨z1, z2, z3, ⟨⟩⟩ := z
  change z1 = x at h1
  change z2 = x at h2
  change z3 = x at h3
  subst h1; subst h2; subst h3; rfl

/-- **The first snake identity**: `(cup^* ⊗ 1)(1 ⊗ cup') = 1` on `V`. -/
theorem strCup_snake_left (b : Bool) : snakeCapLeft (d := d) b * snakeCupRight (d := d) b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (snakeDiag (d := d) b j.1)]
  · rw [snakeCapLeft_apply, snakeCupRight_apply]
    simp only [Matrix.one_apply, stringWire_single_eq_iff]
    change (if j.1 = j.1 ∧ j.1 = i.1 then (1 : ℂ) else 0) * (if j.1 = j.1 ∧ j.1 = j.1 then 1 else 0) = _
    by_cases h : i.1 = j.1
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z _ hz
    rw [snakeCapLeft_apply, snakeCupRight_apply]
    by_cases h1 : z.1 = z.2.1 ∧ z.2.2.1 = i.1
    · by_cases h2 : z.1 = j.1 ∧ z.2.1 = z.2.2.1
      · exact absurd (snakeDiag_eq b z j.1 h2.1 (h1.1.symm.trans h2.1) (h2.2.symm.trans (h1.1.symm.trans h2.1))) hz
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The second snake identity**: `(1 ⊗ cup'^*)(cup ⊗ 1) = 1` on `V`. -/
theorem strCup_snake_right (b : Bool) : snakeCapRight (d := d) b * snakeCupLeft (d := d) b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (snakeDiag (d := d) b i.1)]
  · rw [snakeCapRight_apply, snakeCupLeft_apply]
    simp only [Matrix.one_apply, stringWire_single_eq_iff]
    change (if i.1 = i.1 ∧ i.1 = i.1 then (1 : ℂ) else 0) * (if i.1 = i.1 ∧ i.1 = j.1 then 1 else 0) = _
    by_cases h : i.1 = j.1
    · simp [h]
    · simp [h]
  · intro z _ hz
    rw [snakeCapRight_apply, snakeCupLeft_apply]
    by_cases h1 : z.1 = i.1 ∧ z.2.1 = z.2.2.1
    · by_cases h2 : z.1 = z.2.1 ∧ z.2.2.1 = j.1
      · exact absurd (snakeDiag_eq b z i.1 h1.1 (h2.1.symm.trans h1.1) (h1.2.symm.trans (h2.1.symm.trans h1.1))) hz
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Strings

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **The lifted snake equations** (Lemma 15.50, "`P` is dual to itself"): at a place, for the passages of
Lemma 15.39 with the properties of Lemma 15.43 and any lifts `Ys L` of the strings, the lifts `cup^♮`, `cup'^♮` of the
two cups of a single wire `V` and the identifications `U` of the lifts of the juxtapositions `V ∅`, `V (Vᵛ V)`,
`(V Vᵛ) V`, `∅ V` with the products of the lifts satisfy `(cup^{♮*} ⊗ 1)(1 ⊗ cup'^♮) = 1` and
`(1 ⊗ cup'^{♮*})(cup^♮ ⊗ 1) = 1` on the lift `P` of `V`, read through these identifications. -/
theorem liftedCup_snake (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc)
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L) (b : Bool)
    (cl : Matrix (Ys [(b, false), (b, true)]).Λ.L (Ys []).Λ.L ℂ)
    (cl' : Matrix (Ys [(b, true), (b, false)]).Λ.L (Ys []).Λ.L ℂ)
    (U₁ : Matrix ((Ys [(b, false)]).Λ.L × (Ys []).Λ.L) (Ys [(b, false)]).Λ.L ℂ)
    (U₂ : Matrix ((Ys [(b, false)]).Λ.L × (Ys [(b, true), (b, false)]).Λ.L) (Ys [(b, false), (b, true), (b, false)]).Λ.L ℂ)
    (U₃ : Matrix ((Ys [(b, false), (b, true)]).Λ.L × (Ys [(b, false)]).Λ.L) (Ys [(b, false), (b, true), (b, false)]).Λ.L ℂ)
    (U₄ : Matrix ((Ys []).Λ.L × (Ys [(b, false)]).Λ.L) (Ys [(b, false)]).Λ.L ℂ)
    (hcl : IsLiftOf (Ys []) (Ys [(b, false), (b, true)]) (snakeCup (d := d) b) cl)
    (hcl' : IsLiftOf (Ys []) (Ys [(b, true), (b, false)]) (snakeCup' (d := d) b) cl')
    (hU₁ : IsProductLift (Ys [(b, false)]) (Ys []) (Ys [(b, false)]) (snakeJuxtE' (d := d) b) U₁)
    (hU₂ : IsProductLift (Ys [(b, false)]) (Ys [(b, true), (b, false)]) (Ys [(b, false), (b, true), (b, false)])
      (snakeJuxtR (d := d) b) U₂)
    (hU₃ : IsProductLift (Ys [(b, false), (b, true)]) (Ys [(b, false)]) (Ys [(b, false), (b, true), (b, false)])
      (snakeJuxtL (d := d) b) U₃)
    (hU₄ : IsProductLift (Ys []) (Ys [(b, false)]) (Ys [(b, false)]) (snakeJuxtE (d := d) b) U₄) :
    U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃ * U₂ᴴ *
        ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁ = 1 ∧
      U₁ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ * U₃ᴴ *
        (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄ = 1 := by
  obtain ⟨hunique, -, -⟩ := stringLift_maps hpc h39 Ys
  have hE := stringJuxt_unitary (d := d) [] [(b, false)]
  have hE' := stringJuxt_unitary (d := d) [(b, false)] []
  have hL := stringJuxt_unitary (d := d) [(b, false), (b, true)] [(b, false)]
  have hR := stringJuxt_unitary (d := d) [(b, false)] [(b, true), (b, false)]
  have h1 := isLiftOf_one_lift (Ys [(b, false)])
  -- the four maps of `𝔉₁` and their lifts
  have fCR : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false)] [(b, false), (b, true), (b, false)]
      (snakeCupRight (d := d) b) := by
    have e : snakeCupRight (d := d) b = ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        strCup d b true).submatrix (stringAppendEquiv d [(b, false)] [(b, true), (b, false)])
          (stringAppendEquiv d [(b, false)] []) := stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.id [(b, false)]) (FineMap.cup b true)
  have fCL : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false), (b, true), (b, false)] [(b, false)]
      (snakeCapLeft (d := d) b) := by
    have e : snakeCapLeft (d := d) b = ((strCup d b false)ᴴ ⊗ₖ
        (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
          (stringAppendEquiv d [] [(b, false)]) (stringAppendEquiv d [(b, false), (b, true)] [(b, false)]) :=
      stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.adjoint (FineMap.cup b false)) (FineMap.id _)
  have fUL : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false)] [(b, false), (b, true), (b, false)]
      (snakeCupLeft (d := d) b) := by
    have e : snakeCupLeft (d := d) b = (strCup d b false ⊗ₖ
        (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
          (stringAppendEquiv d [(b, false), (b, true)] [(b, false)]) (stringAppendEquiv d [] [(b, false)]) :=
      stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.cup b false) (FineMap.id _)
  have fUR : FineMap M d sort pc (fun T => FPc (padded T)) [(b, false), (b, true), (b, false)] [(b, false)]
      (snakeCapRight (d := d) b) := by
    have e : snakeCapRight (d := d) b = ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        (strCup d b true)ᴴ).submatrix (stringAppendEquiv d [(b, false)] [])
          (stringAppendEquiv d [(b, false)] [(b, true), (b, false)]) := stringJuxt_conj_kron _ _
    rw [e]
    exact FineMap.juxt (FineMap.id [(b, false)]) (FineMap.adjoint (FineMap.cup b true))
  obtain ⟨Fl, hFl, -⟩ := hunique _ _ _ fCR
  obtain ⟨Gl, hGl, -⟩ := hunique _ _ _ fCL
  obtain ⟨Fl₂, hFl₂, -⟩ := hunique _ _ _ fUL
  obtain ⟨Gl₂, hGl₂, -⟩ := hunique _ _ _ fUR
  -- each lifted juxtaposition is read through the identifications
  have kF : U₂ * Fl = ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁ :=
    prodLift_tensor hpc hE'.1 hR.2 hR.1 hU₁ hU₂ h1 hcl' hFl
  have kG : U₄ * Gl = (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃ :=
    prodLift_tensor hpc hL.1 hE.2 hE.1 hU₃ hU₄ (isLiftOf_adjoint hpc hcl) h1 hGl
  have kF₂ : U₃ * Fl₂ = (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄ :=
    prodLift_tensor hpc hE.1 hL.2 hL.1 hU₄ hU₃ hcl h1 hFl₂
  have kG₂ : U₁ * Gl₂ = ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ :=
    prodLift_tensor hpc hR.1 hE'.2 hE'.1 hU₂ hU₁ h1 (isLiftOf_adjoint hpc hcl') hGl₂
  have sF : U₂ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁ = Fl := by
    rw [Matrix.mul_assoc, ← kF, ← Matrix.mul_assoc, hU₂.1, Matrix.one_mul]
  have sG : U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃ = Gl := by
    rw [Matrix.mul_assoc, ← kG, ← Matrix.mul_assoc, hU₄.1, Matrix.one_mul]
  have sF₂ : U₃ᴴ * (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄ = Fl₂ := by
    rw [Matrix.mul_assoc, ← kF₂, ← Matrix.mul_assoc, hU₃.1, Matrix.one_mul]
  have sG₂ : U₁ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ = Gl₂ := by
    rw [Matrix.mul_assoc, ← kG₂, ← Matrix.mul_assoc, hU₁.1, Matrix.one_mul]
  -- the composites lift the snake identities, so they are the identity
  have c1 := isLiftOf_comp_lift hFl hGl
  rw [strCup_snake_left] at c1
  have c2 := isLiftOf_comp_lift hFl₂ hGl₂
  rw [strCup_snake_right] at c2
  refine ⟨?_, ?_⟩
  · calc U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃ * U₂ᴴ *
          ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁
        = (U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃) *
          (U₂ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁) := by
          simp only [Matrix.mul_assoc]
      _ = Gl * Fl := by rw [sG, sF]
      _ = 1 := isLiftOf_unique hpc c1 h1
  · calc U₁ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ * U₃ᴴ *
          (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄
        = (U₁ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂) *
          (U₃ᴴ * (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄) := by
          simp only [Matrix.mul_assoc]
      _ = Gl₂ * Fl₂ := by rw [sG₂, sF₂]
      _ = 1 := isLiftOf_unique hpc c2 h1

end Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **Lemma 15.50 ((10f) Strings of single wires and their maps), in full**, at the passages of Lemma 15.39: the
statement `stringLifts_statement` (lifts of the strings with (L1), (L2), (L3) for the maps of `𝔉₁`, the lifted product
with `μ^♮ (μ^♮)^* = 1`, the lifted unit), and the lift `P` of a single wire is dual to itself: for every choice of the
lifts of the strings, the lifted cups satisfy the two snake equations on `P`; and for the lift `X^♮` of every string
`X` (in particular `P` of a single wire `D`), `p_c X^♮ = p_c 𝒩 ⊗ X`: the two actions of `p_c` agree and an isometry `W`
carrying the left actions identifies `p_c X^♮` with `p_c 𝒩 ⊗ X`. -/
theorem bothSides_stringLifts_dual {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    stringLifts_statement (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
        (bothSidesFP M xfer roots conj keep positive d sort hpc) ∧
      (∀ (L : List FineLetter) (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L),
        Y.Λ.bim.l pc = Y.Λ.bim.r pc ∧
        ∃ W : Matrix Y.Λ.L ((shoreFamily M).Tup sort × stringWire d L) ℂ,
          Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ∧
          W * Wᴴ = Y.Λ.bim.l pc ∧
          ∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
            Y.Λ.bim.l η * W) ∧
      ∀ (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L) (b : Bool)
        (cl : Matrix (Ys [(b, false), (b, true)]).Λ.L (Ys []).Λ.L ℂ)
        (cl' : Matrix (Ys [(b, true), (b, false)]).Λ.L (Ys []).Λ.L ℂ)
        (U₁ : Matrix ((Ys [(b, false)]).Λ.L × (Ys []).Λ.L) (Ys [(b, false)]).Λ.L ℂ)
        (U₂ : Matrix ((Ys [(b, false)]).Λ.L × (Ys [(b, true), (b, false)]).Λ.L)
          (Ys [(b, false), (b, true), (b, false)]).Λ.L ℂ)
        (U₃ : Matrix ((Ys [(b, false), (b, true)]).Λ.L × (Ys [(b, false)]).Λ.L)
          (Ys [(b, false), (b, true), (b, false)]).Λ.L ℂ)
        (U₄ : Matrix ((Ys []).Λ.L × (Ys [(b, false)]).Λ.L) (Ys [(b, false)]).Λ.L ℂ),
        IsLiftOf (Ys []) (Ys [(b, false), (b, true)]) (snakeCup (d := d) b) cl →
        IsLiftOf (Ys []) (Ys [(b, true), (b, false)]) (snakeCup' (d := d) b) cl' →
        IsProductLift (Ys [(b, false)]) (Ys []) (Ys [(b, false)]) (snakeJuxtE' (d := d) b) U₁ →
        IsProductLift (Ys [(b, false)]) (Ys [(b, true), (b, false)]) (Ys [(b, false), (b, true), (b, false)])
          (snakeJuxtR (d := d) b) U₂ →
        IsProductLift (Ys [(b, false), (b, true)]) (Ys [(b, false)]) (Ys [(b, false), (b, true), (b, false)])
          (snakeJuxtL (d := d) b) U₃ →
        IsProductLift (Ys []) (Ys [(b, false)]) (Ys [(b, false)]) (snakeJuxtE (d := d) b) U₄ →
        U₄ᴴ * (clᴴ ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₃ * U₂ᴴ *
            ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl') * U₁ = 1 ∧
          U₁ᴴ * ((1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ) ⊗ₖ cl'ᴴ) * U₂ * U₃ᴴ *
            (cl ⊗ₖ (1 : Matrix (Ys [(b, false)]).Λ.L (Ys [(b, false)]).Λ.L ℂ)) * U₄ = 1 := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  refine ⟨bothSides_stringLifts M xfer roots conj keep positive d hpc, fun L Y => ?_,
    fun Ys b cl cl' U₁ U₂ U₃ U₄ hcl hcl' hU₁ hU₂ hU₃ hU₄ =>
      liftedCup_snake hpc h39 Ys b cl cl' U₁ U₂ U₃ U₄ hcl hcl' hU₁ hU₂ hU₃ hU₄⟩
  obtain ⟨-, -, h3, W, w1, w2, w3, -⟩ := bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hpc Y
  exact ⟨h3, W, w1, w2, w3⟩

end Corner

end SymPlGH.Paper.Section15Steps
