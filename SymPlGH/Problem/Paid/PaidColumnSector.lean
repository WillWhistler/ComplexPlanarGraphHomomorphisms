module

public import SymPlGH.Problem.Native.NativeColumnDomainValue
public import PlanarHom.TypedSourceSideCoordinates

/-!
# A chosen corner sector with a paid equality table

The corner and probe writer returns graphs in the two-label
column language. Insert their intrinsic domain records and
read the labels from the supplied exact oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open SymPlGH.TwoSorted.ColumnCorners
open SymPlGH.Reduction.Exact
open scoped Classical

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K]
variable {dimension b : ℕ}

/-- Extend the forward block by zero outside its row and column shores. -/
def forwardBlockMask (side : C → Bool) (A : Matrix C C K) : Matrix C C K :=
  fun x y => if side x = false ∧ side y = true then A x y else 0

set_option backward.isDefEq.respectTransparency false in
/-- Extract one column component from a placed cross table and a
paid scaled equality on the opposite shore. The complete paid
alphabet remains available. -/
def paidColumnSectorFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (side : C → Bool)
    (B : Fin b → Fin 2 → Fin 2 → Prop)
    (forward projector : Fin b) (forwardPlace : B forward 0 1)
    (projectorPlace : B projector 1 1)
    (classOf : C → I) (sector : I) (scale : K) (scaleLive : scale ≠ 0)
    (read : ∀ x y, side x = true → side y = true →
      M projector x y = cornerProjector classOf scale x y)
    (permitted : Bool → ℕ → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeSectorValid permitted))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B emptyPolicies))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // NativeSectorValid permitted g} =>
        columnSectorValue classOf sector (forwardBlockMask side (M forward)) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B emptyPolicies g} =>
        totalEvaluation M (extendedUnaries (fun i : Fin 0 => i.elim0) (domains side)) (fun _ => 1) g.val) := by
  let ρ : Fin 2 → Fin b := ![forward,projector]
  let A := forwardBlockMask side (M forward)
  let Q : Matrix C C K := fun x y =>
    if side x = true ∧ side y = true then M projector x y else 0
  have tables : maskedColumnTables (M ∘ ρ) (domains side) = cornerTables A Q := by
    funext i x y
    fin_cases i
    · change (if x ∈ domains side (if (0 : Fin 2) = 0 then 0 else 1) ∧ y ∈ domains side 1
        then M forward x y else 0) = cornerTables A Q 0 x y
      simp [cornerTables, A, forwardBlockMask, domains]
    · change (if x ∈ domains side (if (1 : Fin 2) = 0 then 0 else 1) ∧ y ∈ domains side 1
        then M projector x y else 0) = cornerTables A Q 1 x y
      simp [cornerTables, Q, domains]
  have forwardSupport (x y : C) (h : A x y ≠ 0) :
      side x = false ∧ side y = true := by
    by_contra rejected
    exact h (ite_eq_right rejected)
  have couponRead (x y : C) (hx : side x = true) (hy : side y = true) :
      cornerProjector classOf scale x y = Q x y :=
    (read x y hx hy).symm.trans (ite_eq_left (⟨hx,hy⟩ : side x = true ∧ side y = true)).symm
  have hρ (i x y : Fin 2) (ok : ColumnPolicies i x y) : B (ρ i) x y := by
    obtain ⟨rfl,rfl⟩ := ok
    fin_cases i
    · exact forwardPlace
    · exact projectorPlace
  let selected := domainBinaryRelabelStructuredFiniteQuery basis ρ M (fun i : Fin 0 => i.elim0)
    (fun _ => 1) (domains side) ColumnPolicies B emptyPolicies hρ
  let emit := typedColumnDomainFiniteQuery basis (M ∘ ρ) (domains side) permitted
  rw [tables] at emit
  exact selected.comp (emit.comp (nativeColumnSectorLiteralCouponFiniteQuery basis classOf sector
    A Q scale scaleLive permitted side forwardSupport couponRead))

end SymPlGH.TwoSorted.NativeColumnCoupon
