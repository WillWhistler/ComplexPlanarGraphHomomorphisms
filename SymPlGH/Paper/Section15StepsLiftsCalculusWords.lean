module

public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagCat

@[expose] public section

/-!
# Section 15.11, Lemma 15.49: the strings of lifts and their products over the list algebra

The calculus of Lemma 15.49 has as its wires the strings of lifts. Here the lifts are any family of bimodule wires
`L a` over the list algebra `𝒩` (`LiftAlphabet`), with hermitian products over `𝒩` of any two of them. A string
`U = a₁ ⋯ a_k` has the coordinates `wordOf L U`; its left action is that of its first letter and its right action that
of its last (`lwLeft`, `lwRight`). The product over `𝒩` of two strings is their concatenation cut by the product
over `𝒩` at the junction (`lwJunc`), and the identity of a string is the product of the projections at all its
junctions (`lwId`), the projection onto `L a₁ ⊗_𝒩 ⋯ ⊗_𝒩 L a_k`. The product over `𝒩` of two maps is their Kronecker
product cut at the junction (`lwJTens`).

* `lwJunc_herm`, `lwJunc_idem`: the projection at the junction.
* `lwJunc_cons_cons`, `lwJunc_single_cons`: the projection at a junction, letter by letter.
* `LwBimod`: a map that commutes, with its adjoint, with the two actions; `lwJunc_intertwine`: the projection at the
  junction commutes with the Kronecker product of two such maps.
* `lwJTens_mul`, `lwJTens_adj`, `lwTens_assoc`, `lwTens_nil_left`, `lwTens_nil_right`: the product over `𝒩` of maps is
  multiplicative, compatible with adjoints, associative and unital.
* `lwId_append`: the identity of a concatenation is the product of the identities.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps.LiftCalculus

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

/-! ### Products over the list algebra beside a third wire -/

section Balance

variable {X X₂ Y Y₂ P : Type} [Fintype X] [DecidableEq X] [Fintype X₂] [DecidableEq X₂] [Fintype Y] [DecidableEq Y]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype P] [DecidableEq P]

/-- **The product over `𝒩` carries the Kronecker product of a map of right modules and a map of left modules.** -/
theorem lwBal_intertwine {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {rX₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ}
    {lY : (F.Tup sort → ℂ) → Matrix Y Y ℂ} {lY₂ : (F.Tup sort → ℂ) → Matrix Y₂ Y₂ ℂ} {A' : Matrix X₂ X ℂ}
    {B' : Matrix Y₂ Y ℂ} (hA : ∀ η, A' * rX η = rX₂ η * A') (hB : ∀ η, B' * lY η = lY₂ η * B') :
    (A' ⊗ₖ B') * balanceWith sort rX lY = balanceWith sort rX₂ lY₂ * (A' ⊗ₖ B') := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, hB]

/-- The product over `𝒩` of a right module beside a wire `P` on its left. -/
theorem lwBal_one_left (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ) :
    balanceWith sort (fun η => (1 : Matrix P P ℂ) ⊗ₖ r η) l =
      ((1 : Matrix P P ℂ) ⊗ₖ balanceWith sort r l).submatrix (Equiv.prodAssoc P X Y) (Equiv.prodAssoc P X Y) := by
  ext ⟨⟨p, x⟩, y⟩ ⟨⟨p', x'⟩, y'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodAssoc_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The product over `𝒩` of a left module beside a wire `P` on its right. -/
theorem lwBal_one_right (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ) :
    balanceWith sort r (fun η => l η ⊗ₖ (1 : Matrix P P ℂ)) =
      (balanceWith sort r l ⊗ₖ (1 : Matrix P P ℂ)).submatrix (Equiv.prodAssoc X Y P).symm
        (Equiv.prodAssoc X Y P).symm := by
  ext ⟨x, y, p⟩ ⟨x', y', p'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodAssoc_symm_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Balance

/-! ### The alphabet of lifts -/

/-- **An alphabet of lifts**: bimodule wires `L a` over the list algebra `𝒩`, indexed by a type, whose products over
`𝒩` are hermitian. -/
structure LiftAlphabet (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) where
  ι : Type
  L : ι → Type
  [fin : ∀ a, Fintype (L a)]
  [dec : ∀ a, DecidableEq (L a)]
  bim : ∀ a, BimoduleWire (F.frameMul sort) (F.frameUnit sort) (L a)
  bal_herm : ∀ a b, (balanceWith sort (bim a).r (bim b).l)ᴴ = balanceWith sort (bim a).r (bim b).l

attribute [instance] LiftAlphabet.fin LiftAlphabet.dec

variable (A : LiftAlphabet F sort)

/-- **The coordinates of a string of lifts.** -/
abbrev LW (U : List A.ι) : Type := wordOf A.L U

/-- **The left action on a string**: that of its first letter (on the empty string, the identity). -/
def lwLeft : (U : List A.ι) → (F.Tup sort → ℂ) → Matrix (LW A U) (LW A U) ℂ
  | [], _ => 1
  | a :: _, η => (A.bim a).l η ⊗ₖ (1 : Matrix _ _ ℂ)

/-- **The right action on a string**: that of its last letter (on the empty string, the identity). -/
def lwRight : (U : List A.ι) → (F.Tup sort → ℂ) → Matrix (LW A U) (LW A U) ℂ
  | [], _ => 1
  | [a], η => (A.bim a).r η ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ)
  | _ :: b :: U, η => (1 : Matrix _ _ ℂ) ⊗ₖ lwRight (b :: U) η

theorem isLeftActionOf_lwLeft (a : A.ι) (U : List A.ι) : IsLeftActionOf sort (lwLeft A (a :: U)) := by
  have h := (A.bim a).isLeftActionOf
  refine ⟨fun η => ?_, fun η η' => ?_, ?_⟩
  · simp only [lwLeft]
    rw [h.expand η, sum_smul_kronecker_left]
  · simp only [lwLeft]
    rw [h.mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · simp only [lwLeft]
    rw [h.unit, Matrix.one_kronecker_one]

theorem isRightActionOf_lwRight : ∀ (a : A.ι) (U : List A.ι), IsRightActionOf sort (lwRight A (a :: U))
  | a, [] => by
    have h := (A.bim a).isRightActionOf
    refine ⟨fun η => ?_, fun η η' => ?_, ?_⟩
    · simp only [lwRight]
      rw [h.expand η, sum_smul_kronecker_left]
    · simp only [lwRight]
      rw [h.mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    · simp only [lwRight]
      rw [h.unit, Matrix.one_kronecker_one]
  | a, b :: U => by
    have h := isRightActionOf_lwRight b U
    refine ⟨fun η => ?_, fun η η' => ?_, ?_⟩
    · simp only [lwRight]
      rw [h.expand η, sum_smul_kronecker_right]
    · simp only [lwRight]
      rw [h.mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    · simp only [lwRight]
      rw [h.unit, Matrix.one_kronecker_one]

/-! ### The projection at a junction -/

/-- **The projection at the junction of two strings**: the product over `𝒩` of the right action of the first and the
left action of the second, on the concatenation (the identity when one of them is empty). -/
def lwJunc : (U V : List A.ι) → Matrix (LW A (U ++ V)) (LW A (U ++ V)) ℂ
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: U, b :: V => (balanceWith sort (lwRight A (a :: U)) (lwLeft A (b :: V))).submatrix
      (wordAppend A.L (a :: U) (b :: V)) (wordAppend A.L (a :: U) (b :: V))

theorem lwJunc_nil_left (V : List A.ι) : lwJunc A [] V = 1 := rfl

theorem lwJunc_nil_right : ∀ U : List A.ι, lwJunc A U [] = 1
  | [] => rfl
  | _ :: _ => rfl

theorem lwJunc_idem : ∀ U V : List A.ι, lwJunc A U V * lwJunc A U V = lwJunc A U V
  | [], _ => Matrix.one_mul 1
  | _ :: _, [] => Matrix.one_mul 1
  | a :: U, b :: V => by
    simp only [lwJunc]
    rw [Matrix.submatrix_mul_equiv, balanceWith_idem (isRightActionOf_lwRight A a U) (isLeftActionOf_lwLeft A b V)]

theorem lwBal_kron_ones {X Y P Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype P]
    [DecidableEq P] [Fintype Q] [DecidableEq Q] (r : (F.Tup sort → ℂ) → Matrix X X ℂ)
    (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ) :
    balanceWith sort (fun η => r η ⊗ₖ (1 : Matrix P P ℂ)) (fun η => l η ⊗ₖ (1 : Matrix Q Q ℂ)) =
      (balanceWith sort r l ⊗ₖ (1 : Matrix (P × Q) (P × Q) ℂ)).submatrix (Equiv.prodProdProdComm X P Y Q)
        (Equiv.prodProdProdComm X P Y Q) := by
  ext ⟨⟨x, p⟩, ⟨y, q⟩⟩ ⟨⟨x', p'⟩, ⟨y', q'⟩⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodProdProdComm_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq]

theorem lwKron_one_one {U V : List A.ι} :
    wordKron (1 : Matrix (LW A U) (LW A U) ℂ) (1 : Matrix (LW A V) (LW A V) ℂ) = 1 := by
  simp only [wordKron, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The Kronecker product with the identity of a one-letter string. -/
theorem lwKron_one_single (a : A.ι) {W W' : List A.ι} (M : Matrix (LW A W') (LW A W) ℂ) :
    wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) M =
      ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ M : Matrix (A.L a × LW A W') (A.L a × LW A W) ℂ) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  show (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (x1, ()) (y1, ()) * M x2 y2 =
    (1 : Matrix (A.L a) (A.L a) ℂ) x1 y1 * M x2 y2
  by_cases h : x1 = y1 <;> simp [Matrix.one_apply, h]

/-- The projection at a junction inside a string of at least two letters is that of the tail. -/
theorem lwJunc_cons_cons (a c : A.ι) (U V : List A.ι) :
    lwJunc A (a :: c :: U) V =
      wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (lwJunc A (c :: U) V) := by
  rw [lwKron_one_single]
  cases V with
  | nil => rw [lwJunc_nil_right, lwJunc_nil_right]; exact Matrix.one_kronecker_one.symm
  | cons b V =>
    simp only [lwJunc]
    rw [show lwRight A (a :: c :: U) = fun η => (1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ lwRight A (c :: U) η from rfl,
      lwBal_one_left]
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rfl

/-- The projection at the junction after a single letter. -/
theorem lwJunc_single_cons (a b : A.ι) (V : List A.ι) :
    lwJunc A [a] (b :: V) =
      (balanceWith sort (fun η => (A.bim a).r η ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ))
        (fun η => (A.bim b).l η ⊗ₖ (1 : Matrix (LW A V) (LW A V) ℂ))).submatrix
          (wordAppend A.L [a] (b :: V)) (wordAppend A.L [a] (b :: V)) := rfl

/-- **The projection at a junction is hermitian.** -/
theorem lwJunc_herm : ∀ U V : List A.ι, (lwJunc A U V)ᴴ = lwJunc A U V
  | [], _ => Matrix.conjTranspose_one
  | _ :: _, [] => Matrix.conjTranspose_one
  | [a], b :: V => by
    rw [lwJunc_single_cons, Matrix.conjTranspose_submatrix, lwBal_kron_ones, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, A.bal_herm, Matrix.conjTranspose_one]
  | a :: c :: U, V => by
    rw [lwJunc_cons_cons, wordKron_conjTranspose, Matrix.conjTranspose_one, lwJunc_herm (c :: U) V]

/-! ### Maps of bimodules between strings -/

/-- **A map of bimodules between strings**: it commutes, and so does its adjoint, with the left and the right actions. -/
def LwBimod {U V : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ) : Prop :=
  ∀ η, (f * lwLeft A U η = lwLeft A V η * f ∧ f * lwRight A U η = lwRight A V η * f) ∧
    (fᴴ * lwLeft A V η = lwLeft A U η * fᴴ ∧ fᴴ * lwRight A V η = lwRight A U η * fᴴ)

theorem lwLeft_zero (a : A.ι) (U : List A.ι) : lwLeft A (a :: U) 0 = 0 := by
  have h := (A.bim a).l_smul 0 0
  rw [zero_smul, zero_smul] at h
  simp only [lwLeft, h, Matrix.zero_kronecker]

/-- A map of bimodules from the empty string to a nonempty one is zero. -/
theorem LwBimod.eq_zero_of_nil_cons {b : A.ι} {V : List A.ι} {f : Matrix (LW A (b :: V)) (LW A []) ℂ}
    (hf : LwBimod A f) : f = 0 := by
  have h := ((hf 0).1).1
  rw [lwLeft_zero] at h
  simpa [lwLeft] using h

/-- A map of bimodules from a nonempty string to the empty one is zero. -/
theorem LwBimod.eq_zero_of_cons_nil {a : A.ι} {U : List A.ι} {f : Matrix (LW A []) (LW A (a :: U)) ℂ}
    (hf : LwBimod A f) : f = 0 := by
  have h := ((hf 0).1).1
  rw [lwLeft_zero] at h
  simpa [lwLeft] using h.symm

/-- **The projection at the junction commutes with the Kronecker product of two maps of bimodules.** -/
theorem lwJunc_intertwine {V V₂ W W₂ : List A.ι} {f : Matrix (LW A V₂) (LW A V) ℂ}
    {g : Matrix (LW A W₂) (LW A W) ℂ} (hf : LwBimod A f) (hg : LwBimod A g) :
    lwJunc A V₂ W₂ * wordKron f g = wordKron f g * lwJunc A V W := by
  rcases V with _ | ⟨a, V⟩ <;> rcases V₂ with _ | ⟨a₂, V₂⟩
  · rcases W with _ | ⟨b, W⟩ <;> simp [lwJunc]
  · rw [hf.eq_zero_of_nil_cons, wordKron_zero_left, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hf.eq_zero_of_cons_nil, wordKron_zero_left, Matrix.mul_zero, Matrix.zero_mul]
  · rcases W with _ | ⟨b, W⟩ <;> rcases W₂ with _ | ⟨b₂, W₂⟩
    · simp [lwJunc]
    · rw [hg.eq_zero_of_nil_cons, wordKron_zero_right, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hg.eq_zero_of_cons_nil, wordKron_zero_right, Matrix.mul_zero, Matrix.zero_mul]
    · simp only [lwJunc, wordKron]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        lwBal_intertwine (fun η => (hf η).1.2) (fun η => (hg η).1.1)]

/-! ### The actions on a concatenation -/

/-- The Kronecker product of a map of strings beginning with a letter, letter first. -/
theorem lwKron_cons {a a' : A.ι} {v w v' w' : List A.ι} (A' : Matrix (A.L a) (A.L a') ℂ)
    (f : Matrix (LW A v) (LW A w) ℂ) (g : Matrix (LW A v') (LW A w') ℂ) :
    wordKron (v := a :: v) (w := a' :: w) (A' ⊗ₖ f) g = (A' ⊗ₖ wordKron f g : Matrix (A.L a × LW A (v ++ v'))
      (A.L a' × LW A (w ++ w')) ℂ) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact mul_assoc _ _ _

theorem lwLeft_append_cons (a : A.ι) (U V : List A.ι) (η : F.Tup sort → ℂ) :
    lwLeft A (a :: U ++ V) η = wordKron (lwLeft A (a :: U) η) (1 : Matrix (LW A V) (LW A V) ℂ) := by
  rw [show lwLeft A (a :: U) η = (A.bim a).l η ⊗ₖ (1 : Matrix (LW A U) (LW A U) ℂ) from rfl, lwKron_cons,
    lwKron_one_one]
  rfl

theorem lwRight_append_cons : ∀ (U : List A.ι) (b : A.ι) (V : List A.ι) (η : F.Tup sort → ℂ),
    lwRight A (U ++ b :: V) η = wordKron (1 : Matrix (LW A U) (LW A U) ℂ) (lwRight A (b :: V) η)
  | [], b, V, η => (wordKron_one_left _).symm
  | a :: U, b, V, η => by
    rw [show (1 : Matrix (LW A (a :: U)) (LW A (a :: U)) ℂ) =
        (1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ (1 : Matrix (LW A U) (LW A U) ℂ) from
          Matrix.one_kronecker_one.symm, lwKron_cons, ← lwRight_append_cons U b V η]
    cases U with
    | nil => rfl
    | cons c U => rfl

theorem lwRight_append_nil : ∀ (U : List A.ι) (η : F.Tup sort → ℂ),
    lwRight A (U ++ []) η = (lwRight A U η).submatrix (wordNil A.L U) (wordNil A.L U)
  | [], η => rfl
  | [a], η => rfl
  | a :: c :: U, η => by
    rw [show lwRight A (a :: c :: U ++ []) η = (1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ lwRight A (c :: U ++ []) η from rfl,
      lwRight_append_nil (c :: U) η]
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rfl

/-- The left and the right action on a string commute. -/
theorem lwLeft_comm_lwRight : ∀ (U : List A.ι) (η η' : F.Tup sort → ℂ),
    lwLeft A U η * lwRight A U η' = lwRight A U η' * lwLeft A U η
  | [], _, _ => by simp [lwLeft, lwRight]
  | [a], η, η' => by
    show ((A.bim a).l η ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ)) * ((A.bim a).r η' ⊗ₖ (1 : Matrix (LW A []) _ ℂ)) =
      ((A.bim a).r η' ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ)) * ((A.bim a).l η ⊗ₖ (1 : Matrix (LW A []) _ ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (A.bim a).comm]
  | a :: b :: U, η, η' => by
    show ((A.bim a).l η ⊗ₖ (1 : Matrix (LW A (b :: U)) (LW A (b :: U)) ℂ)) *
        ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ lwRight A (b :: U) η') =
      ((1 : Matrix (A.L a) (A.L a) ℂ) ⊗ₖ lwRight A (b :: U) η') *
        ((A.bim a).l η ⊗ₖ (1 : Matrix (LW A (b :: U)) (LW A (b :: U)) ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]

/-! ### Maps of bimodules -/

variable {A}

theorem LwBimod.comp {U V W : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A W) (LW A V) ℂ}
    (hf : LwBimod A f) (hg : LwBimod A g) : LwBimod A (g * f) := by
  intro η
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hf η
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg η
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mul_assoc, f1, ← Matrix.mul_assoc, g1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, g3, ← Matrix.mul_assoc, f3, Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, g4, ← Matrix.mul_assoc, f4, Matrix.mul_assoc]

theorem LwBimod.adj {U V : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwBimod A f) : LwBimod A fᴴ := by
  intro η
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hf η
  exact ⟨⟨f3, f4⟩, by rw [Matrix.conjTranspose_conjTranspose]; exact f1,
    by rw [Matrix.conjTranspose_conjTranspose]; exact f2⟩

theorem LwBimod.add {U V : List A.ι} {f g : Matrix (LW A V) (LW A U) ℂ} (hf : LwBimod A f) (hg : LwBimod A g) :
    LwBimod A (f + g) := by
  intro η
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hf η
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg η
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add, f1, f2, f3, f4, g1, g2, g3, g4]

theorem LwBimod.smul {U V : List A.ι} (c : ℂ) {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwBimod A f) :
    LwBimod A (c • f) := by
  intro η
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hf η
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, f1, f2, f3, f4]

theorem LwBimod.zero {U V : List A.ι} : LwBimod A (0 : Matrix (LW A V) (LW A U) ℂ) := by
  intro η
  simp

theorem LwBimod.one (U : List A.ι) : LwBimod A (1 : Matrix (LW A U) (LW A U) ℂ) := by
  intro η
  simp

/-- A map from the empty string to itself is a multiple of the identity. -/
theorem lw_nil_eq_smul (f : Matrix (LW A []) (LW A []) ℂ) : f = f () () • (1 : Matrix (LW A []) (LW A []) ℂ) := by
  ext x y
  cases x; cases y
  simp

/-- **The Kronecker product of two maps of bimodules is one.** -/
theorem LwBimod.kron {U U₂ V V₂ : List A.ι} {f : Matrix (LW A U₂) (LW A U) ℂ} {g : Matrix (LW A V₂) (LW A V) ℂ}
    (hf : LwBimod A f) (hg : LwBimod A g) : LwBimod A (wordKron f g) := by
  -- the left action
  have hL : ∀ {U U₂ V V₂ : List A.ι} {f : Matrix (LW A U₂) (LW A U) ℂ} {g : Matrix (LW A V₂) (LW A V) ℂ},
      LwBimod A f → LwBimod A g → ∀ η, wordKron f g * lwLeft A (U ++ V) η = lwLeft A (U₂ ++ V₂) η * wordKron f g := by
    intro U U₂ V V₂ f g hf hg η
    rcases U with _ | ⟨a, U⟩ <;> rcases U₂ with _ | ⟨a₂, U₂⟩
    · rw [lw_nil_eq_smul f, wordKron_smul_left, wordKron_one_left, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ (hg η).1.1
    · rw [hf.eq_zero_of_nil_cons, wordKron_zero_left, Matrix.zero_mul, Matrix.mul_zero]
    · rw [hf.eq_zero_of_cons_nil, wordKron_zero_left, Matrix.zero_mul, Matrix.mul_zero]
    · rw [lwLeft_append_cons, lwLeft_append_cons, wordKron_mul, wordKron_mul, (hf η).1.1, Matrix.mul_one,
        Matrix.one_mul]
  -- the right action
  have hR : ∀ {U U₂ V V₂ : List A.ι} {f : Matrix (LW A U₂) (LW A U) ℂ} {g : Matrix (LW A V₂) (LW A V) ℂ},
      LwBimod A f → LwBimod A g → ∀ η, wordKron f g * lwRight A (U ++ V) η = lwRight A (U₂ ++ V₂) η * wordKron f g := by
    intro U U₂ V V₂ f g hf hg η
    rcases V with _ | ⟨b, V⟩ <;> rcases V₂ with _ | ⟨b₂, V₂⟩
    · rw [lw_nil_eq_smul g, wordKron_smul_right, wordKron_one_right, lwRight_append_nil, lwRight_append_nil,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, (hf η).1.2]
    · rw [hg.eq_zero_of_nil_cons, wordKron_zero_right, Matrix.zero_mul, Matrix.mul_zero]
    · rw [hg.eq_zero_of_cons_nil, wordKron_zero_right, Matrix.zero_mul, Matrix.mul_zero]
    · rw [lwRight_append_cons, lwRight_append_cons, wordKron_mul, wordKron_mul, (hg η).1.2, Matrix.mul_one,
        Matrix.one_mul]
  intro η
  refine ⟨⟨hL hf hg η, hR hf hg η⟩, ?_, ?_⟩
  · rw [wordKron_conjTranspose]; exact hL hf.adj hg.adj η
  · rw [wordKron_conjTranspose]; exact hR hf.adj hg.adj η

variable (A)

/-- **The projection at a junction is a map of bimodules.** -/
theorem lwBimod_junc : ∀ U V : List A.ι, LwBimod A (lwJunc A U V)
  | [], _ => LwBimod.one _
  | _ :: _, [] => LwBimod.one _
  | a :: U, b :: V => by
    have hL : ∀ η, lwJunc A (a :: U) (b :: V) * lwLeft A (a :: U ++ b :: V) η =
        lwLeft A (a :: U ++ b :: V) η * lwJunc A (a :: U) (b :: V) := by
      intro η
      rw [lwLeft_append_cons]
      simp only [lwJunc, wordKron]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        balanceWith_commute_left fun η' => lwLeft_comm_lwRight A (a :: U) η η']
    have hR : ∀ η, lwJunc A (a :: U) (b :: V) * lwRight A (a :: U ++ b :: V) η =
        lwRight A (a :: U ++ b :: V) η * lwJunc A (a :: U) (b :: V) := by
      intro η
      rw [lwRight_append_cons]
      simp only [lwJunc, wordKron]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        balanceWith_commute_right fun η' => (lwLeft_comm_lwRight A (b :: V) η' η).symm]
    intro η
    rw [lwJunc_herm]
    exact ⟨⟨(hL η), (hR η)⟩, (hL η), (hR η)⟩

/-! ### The identity of a string and the product over `𝒩` of maps -/

/-- **The identity of a string**: the product of the projections at all its junctions, the projection onto
`L a₁ ⊗_𝒩 ⋯ ⊗_𝒩 L a_k`. -/
def lwId : (U : List A.ι) → Matrix (LW A U) (LW A U) ℂ
  | [] => 1
  | a :: U => lwJunc A [a] U * wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (lwId U)

theorem lwId_props : ∀ U : List A.ι,
    LwBimod A (lwId A U) ∧ (lwId A U)ᴴ = lwId A U ∧ lwId A U * lwId A U = lwId A U
  | [] => ⟨LwBimod.one _, Matrix.conjTranspose_one, Matrix.mul_one _⟩
  | a :: U => by
    obtain ⟨h1, h2, h3⟩ := lwId_props U
    have hK : LwBimod A (wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (lwId A U)) :=
      (LwBimod.one [a]).kron h1
    have hc := lwJunc_intertwine A (LwBimod.one [a]) h1
    refine ⟨hK.comp (lwBimod_junc A [a] U), ?_, ?_⟩
    · show (lwJunc A [a] U * wordKron (v := [a]) (w := [a]) 1 (lwId A U))ᴴ = _
      rw [Matrix.conjTranspose_mul, wordKron_conjTranspose, Matrix.conjTranspose_one, h2, lwJunc_herm]
      exact hc.symm
    · show lwJunc A [a] U * wordKron (v := [a]) (w := [a]) 1 (lwId A U) *
          (lwJunc A [a] U * wordKron (v := [a]) (w := [a]) 1 (lwId A U)) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordKron _ _), ← hc, Matrix.mul_assoc, ← Matrix.mul_assoc,
        lwJunc_idem, wordKron_mul, Matrix.mul_one, h3]
      rfl

theorem lwBimod_id (U : List A.ι) : LwBimod A (lwId A U) := (lwId_props A U).1

theorem lwId_herm (U : List A.ι) : (lwId A U)ᴴ = lwId A U := (lwId_props A U).2.1

theorem lwId_idem (U : List A.ι) : lwId A U * lwId A U = lwId A U := (lwId_props A U).2.2

/-- **The product over `𝒩` of two maps of strings**: their Kronecker product, cut at the junction. -/
def lwJTens {U U' V V' : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ) (g : Matrix (LW A V') (LW A U') ℂ) :
    Matrix (LW A (V ++ V')) (LW A (U ++ U')) ℂ :=
  lwJunc A V V' * wordKron f g

variable {A}

/-- **The product over `𝒩` of maps is multiplicative** on maps of bimodules. -/
theorem lwJTens_mul {U U' V V' W W' : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ) (g : Matrix (LW A V') (LW A U') ℂ)
    {f' : Matrix (LW A W) (LW A V) ℂ} {g' : Matrix (LW A W') (LW A V') ℂ} (hf' : LwBimod A f')
    (hg' : LwBimod A g') : lwJTens A f' g' * lwJTens A f g = lwJTens A (f' * f) (g' * g) := by
  simp only [lwJTens]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordKron f' g'), ← lwJunc_intertwine A hf' hg', Matrix.mul_assoc,
    ← Matrix.mul_assoc (lwJunc A W W'), lwJunc_idem, wordKron_mul]

/-- **The product over `𝒩` of maps is compatible with adjoints** on maps of bimodules. -/
theorem lwJTens_adj {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwBimod A f) (hg : LwBimod A g) : (lwJTens A f g)ᴴ = lwJTens A fᴴ gᴴ := by
  simp only [lwJTens]
  rw [Matrix.conjTranspose_mul, lwJunc_herm, wordKron_conjTranspose, lwJunc_intertwine A hf.adj hg.adj]

theorem LwBimod.jtens {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwBimod A f) (hg : LwBimod A g) : LwBimod A (lwJTens A f g) :=
  (hf.kron hg).comp (lwBimod_junc A V V')

variable (A)

/-- The projection at the junction after a single letter, as the product over `𝒩` of the first two letters beside the
rest. -/
theorem lwJunc_single_cons' (a b : A.ι) (V : List A.ι) :
    lwJunc A [a] (b :: V) = wordKron (v := [a, b]) (w := [a, b])
      ((balanceWith sort (A.bim a).r (A.bim b).l).submatrix (wordTwo A.L a b) (wordTwo A.L a b))
      (1 : Matrix (LW A V) (LW A V) ℂ) := by
  ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
  show balanceWith sort (fun η => (A.bim a).r η ⊗ₖ (1 : Matrix (LW A []) (LW A []) ℂ))
      (fun η => (A.bim b).l η ⊗ₖ (1 : Matrix (LW A V) (LW A V) ℂ)) ((x1, ()), (x2, x3)) ((y1, ()), (y2, y3)) =
    balanceWith sort (A.bim a).r (A.bim b).l (x1, x2) (y1, y2) * (1 : Matrix (LW A V) (LW A V) ℂ) x3 y3
  simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.one_apply_eq]
  ring

theorem lwJunc_single_append (a c : A.ι) (U V : List A.ι) :
    wordKron (lwJunc A [a] (c :: U)) (1 : Matrix (LW A V) (LW A V) ℂ) = lwJunc A [a] (c :: (U ++ V)) := by
  rw [lwJunc_single_cons', lwJunc_single_cons', wordKron_assoc, lwKron_one_one]
  rfl

theorem lwId_single (a : A.ι) : lwId A [a] = 1 := by
  show lwJunc A [a] [] * wordKron (v := [a]) (w := [a]) 1 (1 : Matrix (LW A []) (LW A []) ℂ) = 1
  rw [lwJunc_nil_right, lwKron_one_one, Matrix.one_mul]

theorem lwKron_mul_left {U U' U'' V V' : List A.ι} (f : Matrix (LW A U') (LW A U) ℂ)
    (f' : Matrix (LW A U'') (LW A U') ℂ) (g : Matrix (LW A V') (LW A V) ℂ) :
    wordKron (f' * f) g = wordKron f' (1 : Matrix (LW A V') (LW A V') ℂ) * wordKron f g := by
  rw [wordKron_mul, Matrix.one_mul]

theorem lwKron_mul_right {U U' V V' V'' : List A.ι} (f : Matrix (LW A U') (LW A U) ℂ)
    (g : Matrix (LW A V') (LW A V) ℂ) (g' : Matrix (LW A V'') (LW A V') ℂ) :
    wordKron f (g' * g) = wordKron (1 : Matrix (LW A U') (LW A U') ℂ) g' * wordKron f g := by
  rw [wordKron_mul, Matrix.one_mul]

/-- **The identity of a concatenation is the product over `𝒩` of the identities.** -/
theorem lwId_append : ∀ U V : List A.ι, lwId A (U ++ V) = lwJTens A (lwId A U) (lwId A V)
  | [], V => by
    show lwId A V = 1 * wordKron (1 : Matrix (LW A []) (LW A []) ℂ) (lwId A V)
    rw [wordKron_one_left, Matrix.one_mul]
  | [a], V => by
    show lwJunc A [a] V * wordKron (v := [a]) (w := [a]) 1 (lwId A V) =
      lwJunc A [a] V * wordKron (lwId A [a]) (lwId A V)
    rw [lwId_single]
  | a :: c :: U, V => by
    have ih := lwId_append (c :: U) V
    have hc : lwJunc A [a] (c :: (U ++ V)) *
          (wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (lwJunc A (c :: U) V) :
            Matrix (LW A (a :: c :: (U ++ V))) (LW A (a :: c :: (U ++ V))) ℂ) =
        (wordKron (v := [a]) (w := [a]) (1 : Matrix (LW A [a]) (LW A [a]) ℂ) (lwJunc A (c :: U) V) :
            Matrix (LW A (a :: c :: (U ++ V))) (LW A (a :: c :: (U ++ V))) ℂ) *
          lwJunc A [a] (c :: (U ++ V)) :=
      lwJunc_intertwine A (LwBimod.one [a]) (lwBimod_junc A (c :: U) V)
    show lwJunc A [a] (c :: (U ++ V)) * (wordKron (v := [a]) (w := [a]) 1 (lwId A (c :: U ++ V)) :
        Matrix (LW A (a :: c :: (U ++ V))) (LW A (a :: c :: (U ++ V))) ℂ) =
      lwJunc A (a :: c :: U) V * (wordKron (lwJunc A [a] (c :: U) *
        wordKron (v := [a]) (w := [a]) 1 (lwId A (c :: U))) (lwId A V) :
          Matrix (LW A (a :: c :: U ++ V)) (LW A (a :: c :: U ++ V)) ℂ)
    rw [ih, lwJTens, lwKron_mul_right, ← Matrix.mul_assoc, hc, lwJunc_cons_cons, lwKron_mul_left,
      lwJunc_single_append, wordKron_assoc, wordAssoc_single, Matrix.mul_assoc]
    rfl

/-! ### Maps of the calculus and their product over `𝒩` -/

/-- **A map between strings of lifts**: a map of bimodules absorbing the identities of the two strings. -/
def LwMap {U V : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ) : Prop :=
  LwBimod A f ∧ lwId A V * f = f ∧ f * lwId A U = f

theorem lwId_cast {U U' : List A.ι} (h : U = U') :
    lwId A U = (lwId A U').submatrix (Equiv.cast (congrArg (LW A) h)) (Equiv.cast (congrArg (LW A) h)) := by
  subst h
  rfl

variable {A}

theorem LwMap.id (U : List A.ι) : LwMap A (lwId A U) := ⟨lwBimod_id A U, lwId_idem A U, lwId_idem A U⟩

/-- **The identity of a concatenation commutes with the Kronecker product of two maps.** -/
theorem lwId_intertwine {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwMap A f) (hg : LwMap A g) : wordKron f g * lwId A (U ++ U') = lwId A (V ++ V') * wordKron f g := by
  rw [lwId_append, lwId_append, lwJTens, lwJTens, ← Matrix.mul_assoc, ← lwJunc_intertwine A hf.1 hg.1,
    Matrix.mul_assoc, Matrix.mul_assoc, wordKron_mul, wordKron_mul, hf.2.2, hg.2.2, hf.2.1, hg.2.1]

/-- **The product over `𝒩` of two maps**: their Kronecker product cut by the identity of the concatenation. -/
def lwTens {U U' V V' : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ) (g : Matrix (LW A V') (LW A U') ℂ) :
    Matrix (LW A (V ++ V')) (LW A (U ++ U')) ℂ :=
  lwId A (V ++ V') * wordKron f g

theorem lwTens_eq_junc {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwMap A f) (hg : LwMap A g) : lwTens f g = lwJTens A f g := by
  rw [lwTens, lwJTens, lwId_append, lwJTens, Matrix.mul_assoc, wordKron_mul, hf.2.1, hg.2.1]

theorem LwMap.tens {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwMap A f) (hg : LwMap A g) : LwMap A (lwTens f g) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lwTens_eq_junc hf hg]; exact hf.1.jtens hg.1
  · rw [lwTens, ← Matrix.mul_assoc, lwId_idem]
  · rw [lwTens, Matrix.mul_assoc, lwId_intertwine hf hg, ← Matrix.mul_assoc, lwId_idem]

/-- **The product over `𝒩` of maps is multiplicative.** -/
theorem lwTens_mul {U U' V V' W W' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    {f' : Matrix (LW A W) (LW A V) ℂ} {g' : Matrix (LW A W') (LW A V') ℂ} (hf : LwMap A f) (hg : LwMap A g)
    (hf' : LwMap A f') (hg' : LwMap A g') : lwTens f' g' * lwTens f g = lwTens (f' * f) (g' * g) := by
  rw [lwTens, lwTens, lwTens, Matrix.mul_assoc, ← Matrix.mul_assoc (wordKron f' g'), lwId_intertwine hf' hg',
    Matrix.mul_assoc, ← Matrix.mul_assoc (lwId A (W ++ W')), lwId_idem, wordKron_mul]

/-- **The product over `𝒩` of maps is compatible with adjoints.** -/
theorem lwTens_adj {U U' V V' : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A V') (LW A U') ℂ}
    (hf : LwMap A f) (hg : LwMap A g) : (lwTens f g)ᴴ = lwTens fᴴ gᴴ := by
  have hfa : LwMap A fᴴ := ⟨hf.1.adj, by rw [← lwId_herm A U, ← Matrix.conjTranspose_mul, hf.2.2],
    by rw [← lwId_herm A V, ← Matrix.conjTranspose_mul, hf.2.1]⟩
  have hga : LwMap A gᴴ := ⟨hg.1.adj, by rw [← lwId_herm A U', ← Matrix.conjTranspose_mul, hg.2.2],
    by rw [← lwId_herm A V', ← Matrix.conjTranspose_mul, hg.2.1]⟩
  rw [lwTens, lwTens, Matrix.conjTranspose_mul, lwId_herm, wordKron_conjTranspose, lwId_intertwine hfa hga]

theorem LwMap.adj {U V : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwMap A f) : LwMap A fᴴ :=
  ⟨hf.1.adj, by rw [← lwId_herm A U, ← Matrix.conjTranspose_mul, hf.2.2],
    by rw [← lwId_herm A V, ← Matrix.conjTranspose_mul, hf.2.1]⟩

theorem LwMap.comp {U V W : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} {g : Matrix (LW A W) (LW A V) ℂ}
    (hf : LwMap A f) (hg : LwMap A g) : LwMap A (g * f) :=
  ⟨hf.1.comp hg.1, by rw [← Matrix.mul_assoc, hg.2.1], by rw [Matrix.mul_assoc, hf.2.2]⟩

theorem LwMap.add {U V : List A.ι} {f g : Matrix (LW A V) (LW A U) ℂ} (hf : LwMap A f) (hg : LwMap A g) :
    LwMap A (f + g) :=
  ⟨hf.1.add hg.1, by rw [Matrix.mul_add, hf.2.1, hg.2.1], by rw [Matrix.add_mul, hf.2.2, hg.2.2]⟩

theorem LwMap.smul {U V : List A.ι} (c : ℂ) {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwMap A f) : LwMap A (c • f) :=
  ⟨hf.1.smul c, by rw [Matrix.mul_smul, hf.2.1], by rw [Matrix.smul_mul, hf.2.2]⟩

theorem LwMap.zero {U V : List A.ι} : LwMap A (0 : Matrix (LW A V) (LW A U) ℂ) :=
  ⟨LwBimod.zero, Matrix.mul_zero _, Matrix.zero_mul _⟩

/-- **The product over `𝒩` of the identities is the identity.** -/
theorem lwTens_id (U V : List A.ι) : lwTens (lwId A U) (lwId A V) = lwId A (U ++ V) := by
  rw [lwTens, lwId_append, lwJTens, Matrix.mul_assoc, wordKron_mul, lwId_idem, lwId_idem]

theorem lwId_append_kron_left (U V : List A.ι) :
    lwId A (U ++ V) * wordKron (lwId A U) (1 : Matrix (LW A V) (LW A V) ℂ) = lwId A (U ++ V) := by
  rw [lwId_append, lwJTens, Matrix.mul_assoc, wordKron_mul, lwId_idem, Matrix.mul_one]

theorem lwId_append_kron_right (U V : List A.ι) :
    lwId A (U ++ V) * wordKron (1 : Matrix (LW A U) (LW A U) ℂ) (lwId A V) = lwId A (U ++ V) := by
  rw [lwId_append, lwJTens, Matrix.mul_assoc, wordKron_mul, lwId_idem, Matrix.mul_one]

/-- **The product over `𝒩` of maps is associative**, up to the reassociation of the coordinates. -/
theorem lwTens_assoc {U U' U'' V V' V'' : List A.ι} (f : Matrix (LW A V) (LW A U) ℂ)
    (g : Matrix (LW A V') (LW A U') ℂ) (h : Matrix (LW A V'') (LW A U'') ℂ) :
    lwTens (lwTens f g) h =
      (lwTens f (lwTens g h)).submatrix (wordAssoc A.L V V' V'') (wordAssoc A.L U U' U'') := by
  have eL : lwTens (lwTens f g) h = lwId A (V ++ V' ++ V'') * wordKron (wordKron f g) h := by
    rw [lwTens, lwTens, lwKron_mul_left, ← Matrix.mul_assoc, lwId_append_kron_left]
  have eR : lwTens f (lwTens g h) = lwId A (V ++ (V' ++ V'')) * wordKron f (wordKron g h) := by
    rw [lwTens, lwTens, lwKron_mul_right, ← Matrix.mul_assoc, lwId_append_kron_right]
  rw [eL, eR, wordKron_assoc, lwId_cast A (List.append_assoc V V' V''), equivCast_assoc,
    Matrix.submatrix_mul_equiv]

/-- **The empty string is a left unit** for the product over `𝒩` of maps absorbing the identities. -/
theorem lwTens_nil_left {U V : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwMap A f) :
    lwTens (lwId A []) f = f := by
  show lwId A V * (id (wordKron (1 : Matrix (LW A []) (LW A []) ℂ) f) : Matrix (LW A V) (LW A U) ℂ) = f
  rw [wordKron_one_left]
  exact hf.2.1

/-- **The empty string is a right unit** for the product over `𝒩` of maps absorbing the identities. -/
theorem lwTens_nil_right {U V : List A.ι} {f : Matrix (LW A V) (LW A U) ℂ} (hf : LwMap A f) :
    lwTens f (lwId A []) = f.submatrix (wordNil A.L V) (wordNil A.L U) := by
  rw [lwTens, show lwId A [] = 1 from rfl, wordKron_one_right, lwId_cast A (List.append_nil V), equivCast_nil,
    Matrix.submatrix_mul_equiv, hf.2.1]

end SymPlGH.Paper.Section15Steps.LiftCalculus
