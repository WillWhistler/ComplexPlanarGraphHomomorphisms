module

public import SymPlGH.Paper.QuadraticPhaseTypeSymmetric

@[expose] public section

noncomputable section

/-!
# Lemma 11.3(ii): quadratic type, closed or not

A weighted Hadamard matrix of period `ℓ` is a Hadamard matrix whose entries are
`ℓ`th roots of unity, with finite sets of weights on the rows and on the columns at
each degree `r` modulo `ℓ`, subject only to the condition on conjugates: the
conjugate of a weight at `r` is a weight at `-r`. It need not be closed: the sets
need not contain `1` or be closed under products. A gadget with sides carries, at
each inner vertex, a finite list of weights of its side, and the vertex contributes
the product of the list; the gadgets here are all multigraphs with sides, plane or
not, with any lists of weights. Finite type is that the values at every boundary,
with repeated terminals, lie on finitely many lines.

For a weighted Hadamard matrix of quadratic type on a finite abelian group `Ξ` of
any order, of exponent `k`, the value of every gadget is of the form (Q) (a
quadratic mark), any two of its nonzero entries differ by a root of unity of order
dividing `2k`, and the matrix has finite type. The first and the third assertion
hold for every matrix on `Ξ × Ξ'` that has absolute value one and is a character in
each variable.
-/

namespace SymPlGH.Paper.QuadraticPhase

open ComplexConjugate SymPlGH.Core
open scoped Classical

section Defs

variable (R C : Type*) [Fintype R] [Fintype C] [DecidableEq R]

/-- A **weighted Hadamard matrix**, closed or not: a complex Hadamard matrix with
entries `ℓ`th roots of unity and, for each degree `r` modulo `ℓ`, finite sets of
weights on the rows and on the columns that satisfy the condition on conjugates. -/
structure OpenWeightedHadamard where
  matrix : Matrix R C ℂ
  period : ℕ
  period_pos : 0 < period
  entry_pow : ∀ r c, matrix r c ^ period = 1
  hadamard : matrix * matrix.conjTranspose = (Fintype.card C : ℂ) • (1 : Matrix R R ℂ)
  left : ZMod period → Set (R → ℂ)
  right : ZMod period → Set (C → ℂ)
  left_finite : ∀ r, (left r).Finite
  right_finite : ∀ r, (right r).Finite
  conj_left : ∀ r f, f ∈ left r → (fun x => conj (f x)) ∈ left (-r)
  conj_right : ∀ r f, f ∈ right r → (fun x => conj (f x)) ∈ right (-r)

variable {R C}

/-- The product of a list of weights. -/
def listWeight {X : Type*} (ws : List (X → ℂ)) : X → ℂ := fun x => (ws.map (· x)).prod

/-- The values of the gadgets with sides of a weighted Hadamard matrix with `p` left
and `q` right terminals, every inner vertex carrying a finite list of weights of its
side, plane or not. -/
def openGadgetValues (W : OpenWeightedHadamard R C) (p q : ℕ) :
    Set ((Fin p → R) × (Fin q → C) → ℂ) :=
  {T | ∃ (VL VR E : Type) (_ : Fintype VL) (_ : Fintype VR) (_ : Fintype E)
    (lend : E → Fin p ⊕ VL) (rend : E → Fin q ⊕ VR) (wl : VL → List (R → ℂ))
    (wr : VR → List (C → ℂ)),
    (∀ v, ∀ f ∈ wl v, ∃ r, f ∈ W.left r) ∧ (∀ v, ∀ f ∈ wr v, ∃ r, f ∈ W.right r) ∧
      T = gadgetValue W.matrix lend rend (fun v => listWeight (wl v)) (fun v => listWeight (wr v))}

/-- **Finite type**: at every boundary, with repeated terminals, the gadget values lie
on finitely many lines. -/
def OpenWeightedHadamard.FiniteType [DecidableEq C] (W : OpenWeightedHadamard R C) : Prop :=
  ∀ (p q p' q' : ℕ) (occL : Fin p' → Fin p) (occR : Fin q' → Fin q),
    Function.Surjective occL → Function.Surjective occR →
      ((fun T => Submodule.span ℂ {T}) '' (identifySlots occL occR '' openGadgetValues W p q)).Finite

end Defs

section Gadgets

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
theorem isQuadraticMark_listWeight (ws : List (A → ℂ)) (h : ∀ f ∈ ws, IsQuadraticMark f) :
    IsQuadraticMark (listWeight ws) := by
  induction ws with
  | nil => exact isQuadraticMark_const 1
  | cons f ws ih =>
      have e : listWeight (f :: ws) = fun x => f x * listWeight ws x := rfl
      rw [e]
      exact (h f (List.mem_cons_self ..)).mul (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- **Gadget values are of the form (Q)**, for a matrix that is a unit bicharacter and
weights of the form (Q), with any lists of weights and any repetition of terminals. -/
theorem isQuadraticMark_openGadgetValue (W : OpenWeightedHadamard A B) {e : A → B → ℂ}
    (he : IsUnitBichar e) (hM : W.matrix = Matrix.of e)
    (hl : ∀ r f, f ∈ W.left r → IsQuadraticMark f) (hr : ∀ r f, f ∈ W.right r → IsQuadraticMark f)
    {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
    {T : (Fin p → A) × (Fin q → B) → ℂ} (hT : T ∈ openGadgetValues W p q) :
    IsQuadraticMark (identifySlots occL occR T) := by
  obtain ⟨VL, VR, E, _, _, _, lend, rend, wl, wr, hwl, hwr, rfl⟩ := hT
  rw [hM]
  refine (isQuadraticMark_gadgetValue he lend rend _ _ (fun v => ?_) (fun v => ?_)).identifySlots
    occL occR
  · exact isQuadraticMark_listWeight _ fun f hf => (hwl v f hf).elim fun r h => hl r f h
  · exact isQuadraticMark_listWeight _ fun f hf => (hwr v f hf).elim fun r h => hr r f h

/-- Weighted Hadamard matrices, closed or not, whose matrix is a unit bicharacter and
whose weights are of the form (Q) have finite type. -/
theorem openFiniteType_of_unitBichar (W : OpenWeightedHadamard A B) {e : A → B → ℂ}
    (he : IsUnitBichar e) (hM : W.matrix = Matrix.of e)
    (hl : ∀ r f, f ∈ W.left r → IsQuadraticMark f)
    (hr : ∀ r f, f ∈ W.right r → IsQuadraticMark f) : W.FiniteType := by
  intro p q p' q' occL occR _ _
  refine finite_lines_of_marks _ ?_ (Fintype.card A * Fintype.card B)
    (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (kill_terminals kill_card_A kill_card_B p' q')
  rintro _ ⟨T, hT, rfl⟩
  exact isQuadraticMark_openGadgetValue W he hM hl hr occL occR hT

end Gadgets

section CharacterTable

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A weighted Hadamard matrix, closed or not, on the character table of `A` is **of
quadratic type** when its matrix is the character table and every weight is of the
form (Q). -/
structure IsQuadraticTypeOpen (W : OpenWeightedHadamard A (AddChar A ℂ)) : Prop where
  matrix_eq : ∀ a χ, W.matrix a χ = χ a
  left_mark : ∀ r f, f ∈ W.left r → IsQuadraticMark f
  right_mark : ∀ r f, f ∈ W.right r → IsQuadraticMark f

/-- **Lemma 11.3(ii) (quadratic type gives torsion).** Let `W` be a weighted Hadamard
matrix of quadratic type on a finite abelian group `A` of any order, closed or not,
and let `k` be the exponent of `A`. Then the value of every gadget of `W` (with sides,
plane or not, with any repetition of terminals) is of the form (Q); any two of its
nonzero entries differ by a root of unity of order dividing `2k`; and `W` has finite
type. More generally, for a matrix on `A × B` that has absolute value one and is a
character in each variable, with weights of the form (Q), the value of every gadget is
of the form (Q) and the matrix has finite type. -/
theorem quadraticType_open :
    (∀ (W : OpenWeightedHadamard A (AddChar A ℂ)), IsQuadraticTypeOpen W →
      (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
        {T : (Fin p → A) × (Fin q → AddChar A ℂ) → ℂ}, T ∈ openGadgetValues W p q →
          IsQuadraticMark (identifySlots occL occR T) ∧
          ∀ xy xy', identifySlots occL occR T xy ≠ 0 → identifySlots occL occR T xy' ≠ 0 →
            (identifySlots occL occR T xy / identifySlots occL occR T xy') ^
              (2 * AddMonoid.exponent A) = 1) ∧ W.FiniteType) ∧
    ∀ {B : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B] (W : OpenWeightedHadamard A B)
      (e : A → B → ℂ), IsUnitBichar e → W.matrix = Matrix.of e →
      (∀ r f, f ∈ W.left r → IsQuadraticMark f) → (∀ r f, f ∈ W.right r → IsQuadraticMark f) →
      (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
        {T : (Fin p → A) × (Fin q → B) → ℂ}, T ∈ openGadgetValues W p q →
          IsQuadraticMark (identifySlots occL occR T)) ∧ W.FiniteType := by
  refine ⟨fun W hW => ?_, fun W e he hM hl hr =>
    ⟨fun occL occR _ hT => isQuadraticMark_openGadgetValue W he hM hl hr occL occR hT,
      openFiniteType_of_unitBichar W he hM hl hr⟩⟩
  have hM : W.matrix = Matrix.of fun (a : A) (χ : AddChar A ℂ) => χ a := by
    ext a χ; exact hW.matrix_eq a χ
  refine ⟨fun occL occR T hT => ?_, openFiniteType_of_unitBichar W isUnitBichar_characterTable hM
    hW.left_mark hW.right_mark⟩
  have hmark := isQuadraticMark_openGadgetValue W isUnitBichar_characterTable hM hW.left_mark
    hW.right_mark occL occR hT
  refine ⟨hmark, fun xy xy' h1 h2 => ?_⟩
  obtain ⟨s, hs, hval⟩ := hmark.exists_scale _
    (kill_terminals AddMonoid.exponent_nsmul_eq_zero exponent_nsmul_addChar _ _)
  have r1 := (hval xy).resolve_left (div_ne_zero h1 hs)
  have r2 := (hval xy').resolve_left (div_ne_zero h2 hs)
  have : identifySlots occL occR T xy / identifySlots occL occR T xy' =
      (identifySlots occL occR T xy / s) / (identifySlots occL occR T xy' / s) := by
    field_simp
  rw [this, div_pow, r1, r2, div_one]

end CharacterTable

end SymPlGH.Paper.QuadraticPhase
