module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEffTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLocalPhase

/-!
# The effective attachments of the phase tables

See Lemma 17.27.

When the odd linear coefficients of a local table sit only at positions where the list `χ` is one, its effective
attachment term is its attachment term plus the mixed term of the odd coefficients at `χ` (`listDot_attEff`). For the
local table of a phase bit part (`phaseLocal`) and the list of a position indicator `χf` (`phaseChi`), this holds when
every position with an odd coefficient is marked (`hEff_phaseLocal`); the list has the length of the port bits of an
occurrence (`length_phaseChi`, `length_portLocs`). These are `hEff` and `hlen` of `QXPathData` for the phase tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-! ## Lists -/

/-- **The odd coefficients are marked**: equal lengths, and an odd coefficient only where `χ` is one. -/
def OddMarked (att : List Bool) (lin : List (Fin 4)) (χ : List (ZMod 2)) : Prop :=
  att.length = lin.length ∧ χ.length = lin.length ∧ ∀ i, (lin.getD i 0).val % 2 = 1 → χ.getD i 0 = 1

/-- The effective attachment of one bit. -/
theorem attEff_elem (b : Bool) (l : Fin 4) (c a : ZMod 2) (h : l.val % 2 = 1 → c = 1) :
    boolToF2 (xor b (decide (l.val % 2 = 1))) * a = boolToF2 b * a + ((l.val : ℕ) : ZMod 2) * c * a := by
  revert h
  revert b l c a
  decide

/-- **The effective attachment term with marked odd coefficients.** -/
theorem listDot_attEff : ∀ (att : List Bool) (lin : List (Fin 4)) (χ y : List (ZMod 2)), OddMarked att lin χ →
    listDot (List.zipWith (fun b (l : Fin 4) => xor b (decide (l.val % 2 = 1))) att lin) y =
      listDot att y + oddDot lin χ y
  | [], [], [], y, _ => by cases y <;> simp [listDot, oddDot]
  | b :: att, l :: lin, c :: χ, [], _ => by simp [listDot, oddDot]
  | b :: att, l :: lin, c :: χ, a :: y, ⟨h1, h2, h3⟩ => by
    have ih := listDot_attEff att lin χ y ⟨by simpa using h1, by simpa using h2, fun i hi => h3 (i + 1) (by simpa
      using hi)⟩
    simp only [List.zipWith_cons_cons, listDot, oddDot, ih]
    rw [attEff_elem b l c a (fun h => by simpa using h3 0 (by simpa using h))]
    ring
  | [], _ :: _, _, _, ⟨h1, _, _⟩ => by simp at h1
  | _ :: _, [], _, _, ⟨h1, _, _⟩ => by simp at h1
  | _, [], _ :: _, _, ⟨_, h2, _⟩ => by simp at h2
  | _, _ :: _, [], _, ⟨_, h2, _⟩ => by simp at h2

/-- Odd-marked attachments are closed under concatenation. -/
theorem OddMarked.append {att₁ att₂ : List Bool} {lin₁ lin₂ : List (Fin 4)} {χ₁ χ₂ : List (ZMod 2)}
    (h₁ : OddMarked att₁ lin₁ χ₁) (h₂ : OddMarked att₂ lin₂ χ₂) :
    OddMarked (att₁ ++ att₂) (lin₁ ++ lin₂) (χ₁ ++ χ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], fun i hi => ?_⟩
  rcases lt_or_ge i lin₁.length with hl | hl
  · rw [List.getD_append _ _ _ _ hl] at hi
    rw [List.getD_append _ _ _ _ (by rw [h₁.2.1]; exact hl)]
    exact h₁.2.2 i hi
  · rw [List.getD_append_right _ _ _ _ hl] at hi
    rw [List.getD_append_right _ _ _ _ (by rw [h₁.2.1]; exact hl), h₁.2.1]
    exact h₂.2.2 _ hi

/-! ## The phase tables -/

variable {n : ℕ} (nb : Fin n → ℕ)

/-- The list of a coefficient indicator of the positions of a word, over the bits there. -/
def coefZ (f : ℕ → Fin 2) (w : List (Fin n)) (k : ℕ) : List (ZMod 2) := (coefW nb f w k).map boolToF2

/-- The coefficient list of a word has one entry per bit of the word. -/
theorem length_coefW_sum (f : ℕ → Fin 2) : ∀ (w : List (Fin n)) (k : ℕ), (coefW nb f w k).length = wordBits nb w
  | [], _ => rfl
  | x :: w, k => by simp [coefW, length_coefW_sum f w (k + 1), wordBits]

/-- Coefficient lists whose odd linear parts are marked are odd-marked. -/
theorem oddMarked_coef (fa fc : ℕ → Fin 2) (fl : ℕ → Fin 4) (h : ∀ k, (fl k).val % 2 = 1 → fc k = 1) :
    ∀ (w : List (Fin n)) (k : ℕ), OddMarked (coefW nb fa w k) (coefW4 nb fl w k) (coefZ nb fc w k)
  | [], _ => ⟨rfl, rfl, fun i _ => by simp [coefW4] at *⟩
  | x :: w, k => by
    have hx : OddMarked (List.replicate (nb x) (decide (fa k = 1))) (List.replicate (nb x) (fl k))
        ((List.replicate (nb x) (decide (fc k = 1))).map boolToF2) := by
      refine ⟨by simp, by simp, fun i hi => ?_⟩
      rcases lt_or_ge i (nb x) with hl | hl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hl, ↓reduceIte, Option.getD_some,
          List.getElem?_map, Option.map_some] at hi ⊢
        rw [h k hi]
        rfl
      · simp [List.getD_eq_getElem?_getD, Nat.not_lt.2 hl] at hi
    have := hx.append (oddMarked_coef fa fc fl h w (k + 1))
    simpa [coefW, coefW4, coefZ] using this

variable {A : Type} {inp out : A → List (Fin n)}

/-- **The port bits of an occurrence** are the bits of the output and the input word of its atom. -/
theorem length_portLocs : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e),
    (portLocs nb e k).length = wordBits nb (out (PExpr.atomOf e k)) + wordBits nb (inp (PExpr.atomOf e k))
  | _, _, .atom a, _ => by simp [portLocs, PExpr.atomOf, length_wordBitList]
  | _, _, .id _, k => (k : Empty).elim
  | _, _, .comp f g, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact (List.length_map _).trans (length_portLocs f k)
    · exact (List.length_map _).trans (length_portLocs g k)
  | _, _, .tensor f g, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact (List.length_map _).trans (length_portLocs f k)
    · exact (List.length_map _).trans (length_portLocs g k)

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
