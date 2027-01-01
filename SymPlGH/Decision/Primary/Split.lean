module

public import SymPlGH.Decision.Primary.OddFactor
public import SymPlGH.Decision.Primary.Datum
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# The open factorization of a normalized gadget

Lemma 11.2: at the split `K = χ ⊗ C` (Theorem 9.2) with the moments separated as in
Theorem 11.1, the tensor of every gadget of the normalized palette is the product of an odd tensor
and the tensor of the same graph in the induced two-power palette of the lift.

* `weightedBaseValue_prod`: a weighted graph sum over a product colour set whose kernel and local
  weights factor is the product of the two weighted sums.
* `pinIndicator_prod`: a colour pin on a product splits into the two coordinate pins.
* `TwoPrimaryMarkLift.inducedGadget`: the same graph and ports, every mark read as its projected
  generator; it is a gadget of the induced grading.
* `oddValue`: the odd tensor, the weighted sum of the odd block with the odd factors of the marks.
* `tensor_eq_oddValue_mul`: the normalized tensor at a colouring is the odd tensor at its odd labels
  times the induced tensor at its two-power labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical BigOperators

section Product

variable {K L R L₁ L₂ R₁ R₂ : Type*} [CommSemiring K] [Fintype L] [Fintype R]
  [Fintype L₁] [Fintype L₂] [Fintype R₁] [Fintype R₂]

/-- A weighted graph sum with factored kernel and weights is the product of the two sums. -/
theorem weightedBaseValue_prod (g : SymPlGH.TwoSorted.GraphCode) (valid : g.Valid) (eL : L ≃ L₁ × L₂)
    (eR : R ≃ R₁ × R₂) (k₁ : L₁ → R₁ → K) (k₂ : L₂ → R₂ → K)
    (l₁ : Fin g.leftVertices → L₁ → K) (l₂ : Fin g.leftVertices → L₂ → K)
    (r₁ : Fin g.rightVertices → R₁ → K) (r₂ : Fin g.rightVertices → R₂ → K) :
    g.weightedBaseValue valid (fun i j => k₁ (eL i).1 (eR j).1 * k₂ (eL i).2 (eR j).2)
        (fun v i => l₁ v (eL i).1 * l₂ v (eL i).2) (fun w j => r₁ w (eR j).1 * r₂ w (eR j).2) =
      g.weightedBaseValue valid k₁ l₁ r₁ * g.weightedBaseValue valid k₂ l₂ r₂ := by
  let EL : (Fin g.leftVertices → L₁) × (Fin g.leftVertices → L₂) ≃ (Fin g.leftVertices → L) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl _) eL.symm)
  let ER : (Fin g.rightVertices → R₁) × (Fin g.rightVertices → R₂) ≃ (Fin g.rightVertices → R) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl _) eR.symm)
  have readL (p : (Fin g.leftVertices → L₁) × (Fin g.leftVertices → L₂)) (v : Fin g.leftVertices) :
      eL (EL p v) = (p.1 v, p.2 v) := by
    simp [EL, Equiv.arrowCongr, Equiv.arrowProdEquivProdArrow]
  have readR (p : (Fin g.rightVertices → R₁) × (Fin g.rightVertices → R₂)) (v : Fin g.rightVertices) :
      eR (ER p v) = (p.1 v, p.2 v) := by
    simp [ER, Equiv.arrowCongr, Equiv.arrowProdEquivProdArrow]
  unfold GraphCode.weightedBaseValue
  rw [← EL.sum_comp]
  simp_rw [← ER.sum_comp]
  simp only [readL, readR, Finset.prod_mul_distrib, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a₁ _
  apply Finset.sum_congr rfl
  intro a₂ _
  apply Finset.sum_congr rfl
  intro b₁ _
  apply Finset.sum_congr rfl
  intro b₂ _
  ring

end Product

/-- The pin indicator on a product splits into the product of the pin indicators of the components. -/
theorem pinIndicator_prod {F X X₁ X₂ : Type*} [CommSemiring F] [DecidableEq X] [DecidableEq X₁]
    [DecidableEq X₂] (e : X ≃ X₁ × X₂) (pin : Option X) (x : X) :
    (pinIndicator pin x : F) = pinIndicator (pin.map fun c => (e c).1) (e x).1 *
      pinIndicator (pin.map fun c => (e c).2) (e x).2 := by
  cases pin with
  | none => simp [pinIndicator]
  | some c =>
    simp only [pinIndicator, Option.map_some]
    by_cases h : x = c
    · subst h
      simp
    · have : ¬ ((e x).1 = (e c).1 ∧ (e x).2 = (e c).2) := by
        intro ⟨h1, h2⟩
        exact h (e.injective (Prod.ext h1 h2))
      by_cases h1 : (e x).1 = (e c).1
      · have h2 : (e x).2 ≠ (e c).2 := fun h2 => this ⟨h1, h2⟩
        simp [h, h1, h2]
      · simp [h, h1]

section Split

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (L : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
    D.normalizedCompletedPalette)

variable {n' : ℕ} {word : Fin n' → Bool}

/-- Reading every mark as its projected generator keeps the residue law off the boundary. -/
theorem inducedGadget_legal (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    L.inducedGrading.LawOffBoundary
      ⟨G.input.graph, fun v => (G.input.leftMarks v).map (L.sourceLabel false).symm,
        fun v => (G.input.rightMarks v).map (L.sourceLabel true).symm⟩ (Set.range G.ports) := by
  have reduce (side : Bool) (marks : List (ShoreMark D.normalizedCompletedPresentation side)) :
      EffectiveProduct.markGrade L.inducedGrading side (marks.map (L.sourceLabel side).symm) ≡
        EffectiveProduct.markGrade D.normalizedCompletedPalette side marks
          [MOD L.projectedOrder side] := by
    have h := L.sourceWord_grade side (marks.map (L.sourceLabel side).symm)
    rw [List.map_map, show ⇑(L.sourceLabel side) ∘ ⇑(L.sourceLabel side).symm = id from
      funext (L.sourceLabel side).apply_symm_apply, List.map_id] at h
    exact h.symm
  have divides (side : Bool) : L.projectedOrder side ∣
      D.normalizedCompletedPalette.shoreOrder side :=
    Nat.gcd_dvd_left _ _
  constructor
  · intro v away
    have legal : EffectiveProduct.markGrade D.normalizedCompletedPalette false (G.input.leftMarks v) ≡
        G.input.graph.val.leftDegree v [MOD D.normalizedCompletedPalette.shoreOrder false] :=
      G.legal.1 v away
    exact (reduce false (G.input.leftMarks v)).trans (legal.of_dvd (divides false))
  · intro v away
    have legal : EffectiveProduct.markGrade D.normalizedCompletedPalette true (G.input.rightMarks v) ≡
        G.input.graph.val.rightDegree v [MOD D.normalizedCompletedPalette.shoreOrder true] :=
      G.legal.2 v away
    exact (reduce true (G.input.rightMarks v)).trans (legal.of_dvd (divides true))

/-- The same graph and ports with every mark read as its projected generator. -/
def inducedGadget (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) :
    ResidueBoundaryGadget L.inducedGrading word :=
  ⟨⟨G.input.graph, fun v => (G.input.leftMarks v).map (L.sourceLabel false).symm,
    fun v => (G.input.rightMarks v).map (L.sourceLabel true).symm⟩,
    G.ports, G.typed, G.ordered, inducedGadget_legal D L G⟩

variable (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) (oddPeriod t : ℕ)

/-- The odd factor of one mark of the normalized palette. -/
def markOddFactor (side : Bool) (mark : ShoreMark D.normalizedCompletedPresentation side) :
    Fin m → F.K :=
  oddFactor (fun a x => numberedMarkTable D.normalizedCompletedPresentation side mark
    ((if side then column else row).symm (a, x))) (oddExponent oddPeriod t L.period.power)

/-- The odd weight of a word: the product of the odd factors of its marks. -/
def oddWeight (side : Bool) (marks : List (ShoreMark D.normalizedCompletedPresentation side))
    (a : Fin m) : F.K :=
  (marks.map fun mark => markOddFactor D L row column oddPeriod t side mark a).prod

/-- **The odd tensor** of a gadget of the normalized palette (Lemma 11.2, the factor
`Z_odd`): the same graph with the odd block `A` and the odd weights of the marks, read at
odd labels of the ports. -/
def oddValue (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
    (o : Fin n' → Fin m ⊕ Fin m) : F.K :=
  if ∀ i, shoreSide (o i) = word i then
    G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) A
      (fun v a => oddWeight D L row column oddPeriod t false (G.input.leftMarks v) a *
        pinIndicator (boundaryLeftPin G.ports o v) a)
      (fun w b => oddWeight D L row column oddPeriod t true (G.input.rightMarks w) b *
        pinIndicator (boundaryRightPin G.ports o w) b)
  else 0

/-- The odd labels of a colouring. -/
def oddColour (c : Fin n' → Fin q ⊕ Fin q) : Fin n' → Fin m ⊕ Fin m :=
  Sum.map (fun i => (row i).1) (fun j => (column j).1) ∘ c

/-- The two-power labels of a colouring. -/
def twoColour (c : Fin n' → Fin q ⊕ Fin q) : Fin n' → Fin n ⊕ Fin n :=
  Sum.map (fun i => (row i).2) (fun j => (column j).2) ∘ c

/-- Mapping both summands keeps the shore side. -/
theorem shoreSide_map {α β γ δ : Type*} (f : α → γ) (g : β → δ) (x : α ⊕ β) :
    shoreSide (Sum.map f g x) = shoreSide x := by
  cases x <;> rfl

variable {D L A C row column oddPeriod t}
variable {G₀ : Type} [CommGroup G₀] {oddRows : Fin m ≃ G₀} {oddColumns : Fin m ≃ (G₀ →* ℂˣ)}

/-- Each mark splits into its odd factor and its projected field. -/
theorem markTable_split
    (number : ∀ side, (L.powered.onShore side).rowNumber = if side then column else row)
    (gauge : ∀ side i, L.gauge side i = 1)
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (side : Bool) (mark : ShoreMark D.normalizedCompletedPresentation side) (a : Fin m) (x : Fin n) :
    numberedMarkTable D.normalizedCompletedPresentation side mark
        ((if side then column else row).symm (a, x)) =
      Mul.mul (α := F.K) (markOddFactor D L row column oddPeriod t side mark a)
        (L.projectedField side mark x) := by
  have read (i : Fin q) := numberedMarkTable_eq_momentAt D side mark i
  exact markTable_eq_oddFactor_mul L side mark _ (number side) (gauge side) two oddEq
    (fun a x => by rw [read]; exact roots side _ _)
    (fun a x => by simp only [read]; exact laws.rectangle side _ a x)
    (fun a y y' hy hy' => by simp only [read] at hy hy' ⊢; exact laws.oddPart side _ a y y' hy hy') a x

section Words

variable
    (number : ∀ side, (L.powered.onShore side).rowNumber = if side then column else row)
    (gauge : ∀ side i, L.gauge side i = 1)
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
include number gauge two oddEq roots laws

set_option backward.isDefEq.respectTransparency false in
/-- A left word splits into its odd weight and its induced word. -/
theorem leftWord_split (marks : List (ShoreMark D.normalizedCompletedPresentation false)) (i : Fin q) :
    gradedProductTable D.normalizedCompletedPresentation.leftFields marks i =
      Mul.mul (α := F.K) (oddWeight D L row column oddPeriod t false marks (row i).1)
        (gradedProductTable L.inducedPalette.leftFields
          (marks.map (L.sourceLabel false).symm) (row i).2) := by
  have each (mark : ShoreMark D.normalizedCompletedPresentation false) :
      D.normalizedCompletedPresentation.leftFields.get mark i =
        Mul.mul (α := F.K) (markOddFactor D L row column oddPeriod t false mark (row i).1)
          (L.inducedPalette.leftFields.get ((L.sourceLabel false).symm mark) (row i).2) := by
    have h := markTable_split number gauge two oddEq roots laws false mark (row i).1 (row i).2
    have back : row.symm ((row i).1, (row i).2) = i := row.symm_apply_apply i
    have ind := L.inducedMark_read false ((L.sourceLabel false).symm mark) (row i).2
    rw [Equiv.apply_symm_apply] at ind
    simp only [Bool.false_eq_true, ↓reduceIte, back] at h
    exact h.trans (congrArg _ ind.symm)
  induction marks with
  | nil =>
    change (1 : F.K) = 1 * 1
    rw [one_mul]
  | cons mark tail ih =>
    change Mul.mul (α := F.K) (D.normalizedCompletedPresentation.leftFields.get mark _)
        (gradedProductTable D.normalizedCompletedPresentation.leftFields tail _) =
      Mul.mul (α := F.K) (Mul.mul (α := F.K)
          (markOddFactor D L row column oddPeriod t false mark (row i).1)
          (oddWeight D L row column oddPeriod t false tail (row i).1))
        (Mul.mul (α := F.K) (L.inducedPalette.leftFields.get ((L.sourceLabel false).symm mark) (row i).2)
          (gradedProductTable L.inducedPalette.leftFields (tail.map (L.sourceLabel false).symm) (row i).2))
    rw [each mark, ih]
    change (_ * _) * (_ * _) = (_ * _) * (_ * _ : F.K)
    ring

set_option backward.isDefEq.respectTransparency false in
/-- A right word splits into its odd weight and its induced word. -/
theorem rightWord_split (marks : List (ShoreMark D.normalizedCompletedPresentation true)) (j : Fin q) :
    gradedProductTable D.normalizedCompletedPresentation.rightFields marks j =
      Mul.mul (α := F.K) (oddWeight D L row column oddPeriod t true marks (column j).1)
        (gradedProductTable L.inducedPalette.rightFields
          (marks.map (L.sourceLabel true).symm) (column j).2) := by
  have each (mark : ShoreMark D.normalizedCompletedPresentation true) :
      D.normalizedCompletedPresentation.rightFields.get mark j =
        Mul.mul (α := F.K) (markOddFactor D L row column oddPeriod t true mark (column j).1)
          (L.inducedPalette.rightFields.get ((L.sourceLabel true).symm mark) (column j).2) := by
    have h := markTable_split number gauge two oddEq roots laws true mark (column j).1 (column j).2
    have back : column.symm ((column j).1, (column j).2) = j := column.symm_apply_apply j
    have ind := L.inducedMark_read true ((L.sourceLabel true).symm mark) (column j).2
    rw [Equiv.apply_symm_apply] at ind
    simp only [↓reduceIte, back] at h
    exact h.trans (congrArg _ ind.symm)
  induction marks with
  | nil =>
    change (1 : F.K) = 1 * 1
    rw [one_mul]
  | cons mark tail ih =>
    change Mul.mul (α := F.K) (D.normalizedCompletedPresentation.rightFields.get mark _)
        (gradedProductTable D.normalizedCompletedPresentation.rightFields tail _) =
      Mul.mul (α := F.K) (Mul.mul (α := F.K)
          (markOddFactor D L row column oddPeriod t true mark (column j).1)
          (oddWeight D L row column oddPeriod t true tail (column j).1))
        (Mul.mul (α := F.K) (L.inducedPalette.rightFields.get ((L.sourceLabel true).symm mark) (column j).2)
          (gradedProductTable L.inducedPalette.rightFields (tail.map (L.sourceLabel true).symm) (column j).2))
    rw [each mark, ih]
    change (_ * _) * (_ * _) = (_ * _) * (_ * _ : F.K)
    ring

set_option backward.isDefEq.respectTransparency false in
/-- **The open factorization** (Lemma 11.2): the tensor of a gadget of
the normalized palette is the odd tensor at the odd labels times the tensor of the same graph in
the induced palette at the two-power labels. -/
theorem tensor_eq_oddValue_mul_core
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (projected : L.projectedBlock = C)
    (G : ResidueBoundaryGadget D.normalizedCompletedPalette word) (c : Fin n' → Fin q ⊕ Fin q) :
    G.tensor c =
      Mul.mul (α := F.K) (oddValue D L A row column oddPeriod t G (oddColour row column c))
        ((inducedGadget D L G).tensor (twoColour row column c)) := by
  rw [G.tensor_eq_weightedRead, (inducedGadget D L G).tensor_eq_weightedRead]
  unfold ResidueBoundaryGadget.weightedRead oddValue
  by_cases typed : ∀ i, shoreSide (c i) = word i
  · have typedO : ∀ i, shoreSide (oddColour row column c i) = word i := fun i => by
      simp only [oddColour, Function.comp_apply, shoreSide_map, typed]
    have typedT : ∀ i, shoreSide (twoColour row column c i) = word i := fun i => by
      simp only [twoColour, Function.comp_apply, shoreSide_map, typed]
    rw [ite_eq_left typed, ite_eq_left typedO, ite_eq_left typedT]
    have key := weightedBaseValue_prod (K := F.K) G.input.graph.val
      (Classical.choose G.input.graph.property) row column A
      (fun a b => L.inducedPalette.block a b)
      (fun v a => oddWeight D L row column oddPeriod t false (G.input.leftMarks v) a *
        pinIndicator (boundaryLeftPin G.ports (oddColour row column c) v) a)
      (fun v x => Mul.mul (α := F.K) (gradedProductTable L.inducedPalette.leftFields
          ((inducedGadget D L G).input.leftMarks v) x)
        (pinIndicator (boundaryLeftPin G.ports (twoColour row column c) v) x))
      (fun w b => oddWeight D L row column oddPeriod t true (G.input.rightMarks w) b *
        pinIndicator (boundaryRightPin G.ports (oddColour row column c) w) b)
      (fun w y => Mul.mul (α := F.K) (gradedProductTable L.inducedPalette.rightFields
          ((inducedGadget D L G).input.rightMarks w) y)
        (pinIndicator (boundaryRightPin G.ports (twoColour row column c) w) y))
    refine Eq.trans ?_ key
    congr 1
    · funext i j
      show D.core i j = Mul.mul (α := F.K) (A (row i).1 (column j).1)
        (L.projectedBlock (row i).2 (column j).2)
      first | rw [tensor, projected] | (rw [tensor]; dsimp only; rw [projected])
      rfl
    · funext v x
      refine (congrArg₂ (fun a b => Mul.mul (α := F.K) a b)
        (leftWord_split number gauge two oddEq roots laws (G.input.leftMarks v) x)
        (pinIndicator_prod row (boundaryLeftPin G.ports c v) x)).trans ?_
      simp only [oddColour, twoColour, boundaryLeftPin_mapClass]
      exact mul_mul_mul_comm (G := F.K) _ _ _ _
    · funext w y
      refine (congrArg₂ (fun a b => Mul.mul (α := F.K) a b)
        (rightWord_split number gauge two oddEq roots laws (G.input.rightMarks w) y)
        (pinIndicator_prod column (boundaryRightPin G.ports c w) y)).trans ?_
      simp only [oddColour, twoColour, boundaryRightPin_mapClass]
      exact mul_mul_mul_comm (G := F.K) _ _ _ _
  · have typedO : ¬ ∀ i, shoreSide (oddColour row column c i) = word i := fun h => typed fun i => by
      have := h i
      simpa only [oddColour, Function.comp_apply, shoreSide_map] using this
    simp only [typed, typedO, ↓reduceIte]
    exact (zero_mul (M₀ := F.K) _).symm

end Words

end Split

end SymPlGH.Decision.Primary
