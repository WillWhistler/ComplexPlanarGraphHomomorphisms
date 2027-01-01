module

public import SymPlGH.Problem.Ordered.OrderedPathFiniteQuery
public import SymPlGH.Problem.UnitNormalizedOriginalGram
public import SymPlGH.Problem.TypedSourceMark

/-!
# Paying for the normalized Hermitian row Gram

A placed inverse norm multiplies the ordered row end of each of
the original and conjugate labels. Transposing the latter gives
a planar two-edge path through the column domain. The two marks
are at the exposed roots and the sum is over the unmarked middle
vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {C K : Type} [Fintype C] [Field K]
variable {b u dt dimension : ℕ}

/-- The field table of the normalized Gram, with the real inverse
norm stored as a separate unary. -/
def normalizedHermitianRowGramK
    (A V : Matrix C C K) (inverseNorm : C → K) (columns : Set C) : Matrix C C K :=
  restrictedOrderedPath (SymPlGH.TypedSourceMark.sourcePower A inverseNorm 1)
    (SymPlGH.TypedSourceMark.sourcePower V inverseNorm 1)ᵀ columns

/-- If `V` embeds to the conjugate of `A` on the columns and the inverse norms embed to the inverse
    row norms, the embedded normalized Hermitian row Gram matrix is the unit normalized row Gram
    matrix of the embedded rows. -/
theorem embed_normalizedHermitianRowGram_eq
    {X : Type} (A V : Matrix C C K) (inverseNorm : C → K)
    (columns : Set C) [DecidablePred (· ∈ columns)]
    (embed : K →+* ℂ) (row : X → C)
    (conjugate : ∀ (i : X) (a : columns), embed (V (row i) a.val) = star (embed (A (row i) a.val)))
    (normalizes : ∀ i : X, embed (inverseNorm (row i)) =
      (inverseRowNorm (fun x (a : columns) => embed (A (row x) a.val)) i : ℂ))
    (i j : X) :
    embed (normalizedHermitianRowGramK A V inverseNorm columns (row i) (row j)) =
      unitNormalizedRowGram (fun x (a : columns) => embed (A (row x) a.val)) i j := by
  unfold normalizedHermitianRowGramK
  rw [restrictedOrderedPath_eq_subtypeSum, map_sum]
  let W : Matrix X columns ℂ := fun x a => embed (A (row x) a.val)
  let E := unitNormalizedRows W
  change (∑ a : columns, embed ((A (row i) a.val * inverseNorm (row i) ^ 1) *
    (V (row j) a.val * inverseNorm (row j) ^ 1))) = ∑ a : columns, E i a * star (E j a)
  apply Finset.sum_congr rfl
  intro a _
  simp only [pow_one, map_mul, normalizes, conjugate, E, unitNormalizedRows, W, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ac_rfl

/-- On the row domain the original label, its conjugate and the
inverse-norm unary jointly realize the normalized Hermitian Gram. -/
def normalizedHermitianGramAppendStructuredFiniteQuery
    [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (first other : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (firstPlaced : B first rowTag colTag) (otherPlaced : B other rowTag colTag)
    (markPlaced : T mark rowTag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T g} =>
        totalEvaluation
          (appendOne M (normalizedHermitianRowGramK (M first) (M other) (U mark) (D colTag)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let cross : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = colTag
  let back : Fin dt → Fin dt → Prop := fun x y => cross y x
  let same : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let A := SymPlGH.TypedSourceMark.sourcePower (M first) (U mark) 1
  let V := SymPlGH.TypedSourceMark.sourcePower (M other) (U mark) 1
  let H := normalizedHermitianRowGramK (M first) (M other) (U mark) (D colTag)
  let M₁ := appendOne M A
  let B₁ := appendOne B cross
  let M₂ := appendOne M₁ V
  let B₂ := appendOne B₁ cross
  let M₃ := appendOne M₂ Vᵀ
  let B₃ := appendOne B₂ back
  let first₁ := Fin.last b
  let other₀ := Fin.castAdd 1 other
  let other₂ := Fin.last (b + 1)
  let first₃ := Fin.castAdd 1 (Fin.castAdd 1 first₁)
  let back₃ := Fin.last (b + 2)
  have payFirst := SymPlGH.TypedSourceMark.appendStructuredFiniteQuery
    basis M U D (fun _ => 1) B T cross first mark 1
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact ⟨firstPlaced, markPlaced⟩)
  have payOther := SymPlGH.TypedSourceMark.appendStructuredFiniteQuery
    basis M₁ U D (fun _ => 1) B₁ T cross other₀ mark 1
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact ⟨by simpa only [B₁, other₀, appendOne_old] using otherPlaced, markPlaced⟩)
  have old_read : M₁ other₀ = M other := appendOne_old _ _ _
  rw [old_read] at payOther
  have payBack := SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    basis M₂ U D B₂ T other₂ colTag
  have otherRead : M₂ other₂ = V := appendOne_aux _ _
  have otherPolicy : B₂ other₂ = cross := appendOne_aux _ _
  rw [otherRead, otherPolicy] at payBack
  have payPath := orderedPathAppendStructuredFiniteQuery
    basis M₃ U D B₃ T first₃ back₃ rowTag colTag rowTag
    (by simp only [B₃, first₃, B₂, B₁, appendOne_old, first₁, appendOne_aux, cross, and_self])
    (by simp only [B₃, back₃, appendOne_aux, back, cross, and_self])
  have firstRead : M₃ first₃ = A := by
    simp only [M₃, first₃, M₂, M₁, appendOne_old, first₁, appendOne_aux]
  have backRead : M₃ back₃ = Vᵀ := appendOne_aux _ _
  rw [firstRead, backRead] at payPath
  let M₄ := appendOne M₃ H
  let B₄ := appendOne B₃ same
  let into : Fin (b + 1) → Fin (b + 3 + 1) :=
    appendOne (fun i : Fin b => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))))
      (Fin.last (b + 3))
  have keep (i : Fin (b + 1)) (x y : Fin dt) : appendOne B same i x y → B₄ (into i) x y := by
    refine Fin.lastCases ?_ ?_ i
    · simp only [B₄, into, appendOne_aux]
      exact id
    · intro j
      rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
      simp only [B₄, B₃, B₂, B₁, into, appendOne_old]
      exact id
  have tables : M₄ ∘ into = appendOne M H := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Function.comp_apply, M₄, into, appendOne_aux]
    · intro j
      rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
      simp only [Function.comp_apply, M₄, M₃, M₂, M₁, into, appendOne_old]
  have relabel := domainBinaryRelabelStructuredFiniteQuery basis into M₄ U
    (fun _ => 1) D (appendOne B same) B₄ T keep
  rw [tables] at relabel
  exact payFirst.comp (payOther.comp (payBack.comp (payPath.comp relabel)))

end SymPlGH.TwoSorted
