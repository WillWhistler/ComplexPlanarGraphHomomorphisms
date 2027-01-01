module

public import SymPlGH.Structure.Edge
public import SymPlGH.Structure.Sheet.Labels

/-!
# The zero sheet of a presentation is a periodic lift

Corollary 4.6 and Theorem 25.5: putting both words to zero in a
presentation of a lifted edge leaves the sheet
`D₀(x, y) = λ θ_x θ'_y H(a, b)` of Section 2. Its core
classes are the proportional classes of the lifted edge on word zero, so they
have one size on each shore; the gauges and core entries are roots of unity
and the core is Hadamard. In ordinary mode the sheet is ordinary.

`EdgeProblem.zeroSheet S G` is the restriction of the edge `S` to the rows
and columns of word zero of the presentation `G`, over the field of `S`.
`EdgeProblem.zeroSheet_isSheet` proves `IsSheet` for it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

namespace GridPresentation

variable (G : GridPresentation A)

/-- The rows of a class on word zero, counted through an enumeration of
the rows of word zero. -/
private theorem card_zero_fibre {l0 : ℕ} (e : Fin l0 → Fin l) (inj : Function.Injective e)
    (word : ∀ i, G.leftWord (e i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, e i = x) (c : G.Core) :
    Fintype.card {i : Fin l0 // G.leftCore (e i) = c} =
      (Finset.univ.filter
        (fun x => G.leftCore x = c ∧ G.leftWord x = fun _ => false)).card := by
  classical
  rw [Fintype.card_subtype, ← Finset.card_image_of_injective _ inj]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, word i⟩
  · rintro ⟨hc, hw⟩
    obtain ⟨i, rfl⟩ := onto x hw
    exact ⟨i, hc, rfl⟩

/-- The common class size on the rows, read on word zero. -/
theorem card_zero_fibre_eq (uniform : ∀ x x', rowClassSize A x = rowClassSize A x')
    {l0 : ℕ} (e : Fin l0 → Fin l) (inj : Function.Injective e)
    (word : ∀ i, G.leftWord (e i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, e i = x) (c : G.Core) (x0 : Fin l) :
    Fintype.card {i : Fin l0 // G.leftCore (e i) = c} = rowClassSize A x0 := by
  obtain ⟨x, hc, hw⟩ := G.left_onto c (fun _ => false)
  rw [G.card_zero_fibre e inj word onto c, uniform x0 x, G.rowClassSize_eq x, hc, hw]

/-- Corollary 4.6: the restriction of a presentation to word zero on both
shores is a periodic lift, given uniform class sizes. -/
def zeroLift (rowUniform : ∀ x x', rowClassSize A x = rowClassSize A x')
    (colUniform : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (x0 : Fin l) (y0 : Fin r) {l0 r0 : ℕ}
    (e : Fin l0 → Fin l) (inj : Function.Injective e)
    (word : ∀ i, G.leftWord (e i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, e i = x)
    (e' : Fin r0 → Fin r) (inj' : Function.Injective e')
    (word' : ∀ j, G.rightWord (e' j) = fun _ => false)
    (onto' : ∀ y, G.rightWord y = (fun _ => false) → ∃ j, e' j = y) :
    SymPlGH.Assembly.PeriodicLift (fun i j => A (e i) (e' j)) where
  order := Fintype.card G.Core
  order_pos := Fintype.card_pos_iff.mpr ⟨G.leftCore x0⟩
  rowClass i := Fintype.equivFin G.Core (G.leftCore (e i))
  colClass j := Fintype.equivFin G.Core (G.rightCore (e' j))
  rowSize := rowClassSize A x0
  colSize := rowClassSize (transposeTable A) y0
  rowSize_pos := by
    classical
    unfold rowClassSize
    exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl A x0⟩⟩
  colSize_pos := by
    classical
    unfold rowClassSize
    exact Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl _ y0⟩⟩
  row_card := by
    intro a
    have same : Fintype.card {i : Fin l0 // Fintype.equivFin G.Core (G.leftCore (e i)) = a} =
        Fintype.card {i : Fin l0 // G.leftCore (e i) = (Fintype.equivFin G.Core).symm a} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
        rw [Equiv.eq_symm_apply])
    rw [same, G.card_zero_fibre_eq rowUniform e inj word onto _ x0]
  col_card := by
    intro b
    have same : Fintype.card {j : Fin r0 // Fintype.equivFin G.Core (G.rightCore (e' j)) = b} =
        Fintype.card {j : Fin r0 // G.rightCore (e' j) = (Fintype.equivFin G.Core).symm b} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
        rw [Equiv.eq_symm_apply])
    rw [same]
    exact G.transpose.card_zero_fibre_eq colUniform e' inj' word' onto' _ y0
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  rowPhase i := G.leftPhase (e i)
  colPhase j := G.rightPhase (e' j)
  core := Matrix.of fun a b =>
    G.core ((Fintype.equivFin G.Core).symm a) ((Fintype.equivFin G.Core).symm b)
  rowPhase_torsion i := isOfFinOrder_iff_pow_eq_one.mp (G.leftPhase_torsion (e i))
  colPhase_torsion j := isOfFinOrder_iff_pow_eq_one.mp (G.rightPhase_torsion (e' j))
  core_torsion a b := isOfFinOrder_iff_pow_eq_one.mp (G.core_torsion _ _)
  hadamard := by
    ext a b
    have h := congrFun (congrFun G.hadamard ((Fintype.equivFin G.Core).symm a))
      ((Fintype.equivFin G.Core).symm b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at h ⊢
    rw [(Fintype.equivFin G.Core).symm.sum_comp
      (fun j => G.core ((Fintype.equivFin G.Core).symm a) j *
        star (G.core ((Fintype.equivFin G.Core).symm b) j)), h]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  entry := by
    intro i j
    rw [G.entry, word i, word' j, wordFactor_self]
    simp [Matrix.of_apply]

end GridPresentation

end SymPlGH.Structure

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

namespace EdgeProblem

variable {S : EdgeProblem}

/-- The number of rows of word zero. -/
def zeroRowCount (G : GridPresentation S.entry) : ℕ :=
  Fintype.card {x : Fin S.rows // G.leftWord x = fun _ => false}

/-- The number of columns of word zero. -/
def zeroColCount (G : GridPresentation S.entry) : ℕ :=
  Fintype.card {y : Fin S.cols // G.rightWord y = fun _ => false}

/-- The rows of word zero, enumerated. -/
def zeroRow (G : GridPresentation S.entry) (i : Fin (zeroRowCount G)) : Fin S.rows :=
  ((Fintype.equivFin _).symm i).1

/-- The columns of word zero, enumerated. -/
def zeroCol (G : GridPresentation S.entry) (j : Fin (zeroColCount G)) : Fin S.cols :=
  ((Fintype.equivFin _).symm j).1

/-- The enumeration of the zero-word rows is injective. -/
theorem zeroRow_injective (G : GridPresentation S.entry) : Function.Injective (zeroRow G) :=
  fun _ _ h => (Fintype.equivFin _).symm.injective (Subtype.ext h)

/-- The zero column map is injective. -/
theorem zeroCol_injective (G : GridPresentation S.entry) : Function.Injective (zeroCol G) :=
  fun _ _ h => (Fintype.equivFin _).symm.injective (Subtype.ext h)

/-- Every enumerated zero row has the all-false left word. -/
theorem zeroRow_word (G : GridPresentation S.entry) (i : Fin (zeroRowCount G)) :
    G.leftWord (zeroRow G i) = fun _ => false :=
  ((Fintype.equivFin _).symm i).2

/-- Every zero column has the zero word. -/
theorem zeroCol_word (G : GridPresentation S.entry) (j : Fin (zeroColCount G)) :
    G.rightWord (zeroCol G j) = fun _ => false :=
  ((Fintype.equivFin _).symm j).2

/-- Every row with the all-false left word is enumerated. -/
theorem zeroRow_onto (G : GridPresentation S.entry) (x : Fin S.rows)
    (hx : G.leftWord x = fun _ => false) : ∃ i, zeroRow G i = x :=
  ⟨Fintype.equivFin _ ⟨x, hx⟩, by simp [zeroRow]⟩

/-- Every column with the zero word is a zero column. -/
theorem zeroCol_onto (G : GridPresentation S.entry) (y : Fin S.cols)
    (hy : G.rightWord y = fun _ => false) : ∃ j, zeroCol G j = y :=
  ⟨Fintype.equivFin _ ⟨y, hy⟩, by simp [zeroCol]⟩

/-- Corollary 4.6 and Theorem 25.5: the zero sheet of a presentation, over the field of the
edge. In ordinary mode the rows of word zero index both ends of the edge. -/
def zeroSheet : (S : EdgeProblem) → GridPresentation S.entry → EdgeProblem
  | .ordinary P, G => .ordinary (q := zeroRowCount (S := .ordinary P) G)
      ⟨P.field, ⟨fun i j => P.interaction.table (zeroRow (S := .ordinary P) G i)
          (zeroRow (S := .ordinary P) G j),
        fun _ _ => P.interaction.symmetric _ _⟩⟩
  | .sorted F B, G => .sorted F fun i j => B (zeroRow (S := .sorted F B) G i)
      (zeroCol (S := .sorted F B) G j)

/-- Corollary 4.6: at a lifted edge the zero sheet of a presentation in the
mode of the edge is a periodic lift in that mode. -/
theorem zeroSheet_isSheet : ∀ (S : EdgeProblem) (G : GridPresentation S.entry),
    S.Lifted → S.InMode G → (S.zeroSheet G).IsSheet
  | .ordinary P, G, lifted, mode => by
      obtain ⟨hl, hr, _, rowUniform, colUniform, _⟩ := lifted
      obtain ⟨hc, hw, hp, hs⟩ := mode
      let S : EdgeProblem := .ordinary P
      have word' : ∀ i, G.rightWord (zeroRow (S := S) G i) = fun _ => false := fun i => by
        rw [hw]
        exact zeroRow_word (S := S) G i
      have onto' : ∀ y, G.rightWord y = (fun _ => false) → ∃ i, zeroRow (S := S) G i = y :=
        fun y hy => zeroRow_onto (S := S) G y (hw ▸ hy)
      let L := G.zeroLift rowUniform colUniform ⟨0, hl⟩ ⟨0, hr⟩
        (zeroRow (S := S) G) (zeroRow_injective (S := S) G) (zeroRow_word (S := S) G)
        (zeroRow_onto (S := S) G)
        (zeroRow (S := S) G) (zeroRow_injective (S := S) G) word' onto'
      refine ⟨{ L with class_eq := ?_, phase_eq := ?_, core_symmetric := ?_ }⟩
      · funext i
        change Fintype.equivFin G.Core (G.leftCore _) = Fintype.equivFin G.Core (G.rightCore _)
        rw [hc]
      · funext i
        change G.leftPhase _ = G.rightPhase _
        rw [hp]
      · ext a b
        change G.core _ _ = G.core _ _
        have h := congrFun (congrFun hs ((Fintype.equivFin G.Core).symm a))
          ((Fintype.equivFin G.Core).symm b)
        simpa only [Matrix.transpose_apply] using h
  | .sorted F B, G, lifted, _ => by
      obtain ⟨hl, hr, _, rowUniform, colUniform, _⟩ := lifted
      let S : EdgeProblem := .sorted F B
      exact ⟨G.zeroLift rowUniform colUniform ⟨0, hl⟩ ⟨0, hr⟩
        (zeroRow (S := S) G) (zeroRow_injective (S := S) G) (zeroRow_word (S := S) G)
        (zeroRow_onto (S := S) G)
        (zeroCol (S := S) G) (zeroCol_injective (S := S) G) (zeroCol_word (S := S) G)
        (zeroCol_onto (S := S) G)⟩

end EdgeProblem

end SymPlGH.Assembly

end
