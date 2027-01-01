module

public import SymPlGH.Problem.ConnectedColumnSectorQuery
public import SymPlGH.Problem.Paid.PaidBinarySupport

/-!
# Restrict a public block by an available component relation

Extract the support of the placed column table. A face-corner
writer and rooted probes then select a single support class.
The connected public reduction handles both input orientations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TwoSorted.ColumnCorners
open SymPlGH.Reduction.Exact
open scoped Classical

variable {l r t b : ℕ} {W : Type} [Fintype W]

set_option backward.isDefEq.respectTransparency false in
/-- A positioned column table with the exact class-equality support
pays the symmetric block on any selected column class. -/
def publicColumnRestrictionFiniteQuery
    (P : Presentation l r)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (forward returnLabel : Fin b)
    (cross : B forward 0 1) (sameSide : B returnLabel 1 1)
    (entries : ∀ x y, M forward (Fin.castAdd r x) (Fin.natAdd l y) = P.block x y)
    (classOf : Fin r → W) (sector : W) (cols : Fin t ≃ {i : Fin r // classOf i = sector})
    (support : ∀ x y : Fin r, M returnLabel (Fin.natAdd l x) (Fin.natAdd l y) ≠ 0 ↔ classOf x = classOf y) :
    let F := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B emptyPolicies)) F F
      (SymPlGH.GHStatement.value (restrictPhysicalColumn P classOf sector cols).symmetricBlockPresentation)
      (fun g : {g : MixedCode // EncodedGraph B emptyPolicies g} =>
        totalEvaluation M (extendedUnaries (fun i : Fin 0 => i.elim0) (crossDomains l r))
          (fun _ => 1) g.val) := by
  dsimp only
  let allow (x y : Fin 2) := x = 1 ∧ y = 1
  let U : Fin 0 → Fin (l+r) → P.field.K := Fin.elim0
  let S := Matrix.of fun x y => binarySupportIndicator (M returnLabel x y)
  let M₁ := appendOne M S
  let B₁ := appendOne B allow
  let original := forward.castAdd 1
  let projector := Fin.last b
  let cls := ambientColumnClass (l := l) classOf
  have old : M₁ original = M forward := appendOne_old _ _ _
  have cross₁ : B₁ original 0 1 := by
    rw [show B₁ original = B forward from appendOne_old _ _ _]
    exact cross
  have same₁ : B₁ projector 1 1 := by
    rw [show B₁ projector = allow from appendOne_aux _ _]
    exact ⟨rfl,rfl⟩
  have classify (x : Fin (l+r)) (isColumn : colourSide (leftColours := l) x = true) :
      ∃ j : Fin r, x = Fin.natAdd l j := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective x
    rcases i with i | i
    · change colourSide (Fin.castAdd r i) = true at isColumn
      rw [colourSide_left] at isColumn
      exact Bool.noConfusion isColumn
    · exact ⟨i,rfl⟩
  have read (x y : Fin (l+r)) (xRight : colourSide (leftColours := l) x = true)
      (yRight : colourSide (leftColours := l) y = true) :
      M₁ projector x y = cornerProjector cls 1 x y := by
    obtain ⟨i,rfl⟩ := classify x xRight
    obtain ⟨j,rfl⟩ := classify y yRight
    rw [show M₁ projector = S from appendOne_aux _ _]
    simp only [S,Matrix.of_apply,binarySupportIndicator,cornerProjector,cls,ambientColumnClass,
      Fin.addCases_right,Function.comp_apply,Option.some.injEq]
    rw [← support i j]
    by_cases zero : M returnLabel (Fin.natAdd l i) (Fin.natAdd l j) = 0 <;> simp [zero]
  let paySupport := binarySupportAppendStructuredFiniteQuery P.field.planarHomBasis M U
    (crossDomains l r) B emptyPolicies returnLabel 1 1 sameSide
  let sectorQuery := paidColumnSectorFiniteQuery P.field.planarHomBasis M₁ colourSide B₁ original
    projector cross₁ same₁ cls (some sector) 1 one_ne_zero read BareDegreeGuard
  rw [old] at sectorQuery
  let decode := connectedColumnSectorFiniteQuery P (M forward) entries classOf sector cols
  let publicInput := publicBlockToConnectedBareFieldFiniteQuery (restrictPhysicalColumn P classOf sector cols)
  exact paySupport.comp (sectorQuery.comp (decode.comp publicInput))

end SymPlGH.TwoSorted.NativeColumnCoupon
