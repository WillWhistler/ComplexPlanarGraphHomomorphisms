module

public import SymPlGH.Problem.SheetSelectorPayment
public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.SupportBlockFieldReduction
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch

/-!
# Public sheet restrictions from a paid power probe

The sheet equality sits in parallel with each original edge. The
masked symmetric matrix separates the sheets into support
components, to which the costed component reduction applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.RootedRestriction (colorSupport)
open scoped Classical

variable {q b u : ℕ} {S : Type} (P : Presentation q) (sheet : Fin q → S)

/-- The interaction masked to one sheet: entries between colours of different sheets are set to
    zero. -/
def maskedInteraction : SymmetricInteraction P.field.K q where
  table i j := if sheet i = sheet j then P.interaction.table i j else 0
  symmetric i j := by
    by_cases h : sheet i = sheet j
    · simp only [h, P.interaction.symmetric, ite_true]
    · simp [h, Ne.symm h]

/-- The presentation with the masked interaction. -/
def maskedPresentation : Presentation q := ⟨P.field, maskedInteraction P sheet⟩

/-- Pay the public masked interaction by appending the selector and
expanding each edge into the original edge and the selector in parallel. -/
def maskedToOriginalFiniteQuery
    (M : Fin b → Matrix (Fin q) (Fin q) P.field.K) (U : Fin u → Fin q → P.field.K)
    (B : Fin b → Fin 1 → Fin 1 → Prop) (T : Fin u → Fin 1 → Prop)
    (original probe : Fin b) (originalPlaced : B original 0 0) (probePlaced : B probe 0 0)
    (originalRead : M original = P.interaction.table)
    (distance : Fin q → Fin q → ℕ) (zero : ∀ i j, distance i j = 0 ↔ sheet i = sheet j)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1)
    (probeRead : ∀ i j, M probe i j = ((base ^ distance i j : ℚ) : P.field.K))
    (paid : DomainProductQuery P.field.planarHomBasis M U (fun _ => 1) (symmetricFullDomain q)
      B T publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) :
    PublicFiniteQuery (maskedPresentation P sheet) P := by
  let : CharZero P.field.K := P.field.charZero
  let D := symmetricFullDomain q
  let E : Matrix (Fin q) (Fin q) P.field.K := fun i j => if sheet i = sheet j then 1 else 0
  let A : Fin (b + 1) → Matrix (Fin q) (Fin q) P.field.K := appendOne M E
  let B' := appendOne B (B probe)
  let word (_ : Fin 1) := [Fin.castAdd 1 original, Fin.last b]
  let Q := maskedPresentation P sheet
  let addSelector := appendStructuredFiniteQuery P.field.planarHomBasis M U B T probe sheet distance
    zero base positive active probeRead
  have place (_ : Fin 1) (x y : Fin 1) (_ : SymmetricPlacement 0 x y) (j : Fin (b + 1))
      (inside : j ∈ word 0) : B' j x y := by
    have x0 : x = 0 := Subsingleton.elim _ _
    have y0 : y = 0 := Subsingleton.elim _ _
    subst x y
    simp only [word, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with h | h
    · subst j
      simpa only [B', appendOne_old] using originalPlaced
    · subst j
      simpa only [B', appendOne_aux] using probePlaced
  let expand := domainBinaryWordExpansionStructuredFiniteQuery P.field.planarHomBasis word A U
    (fun _ => 1) D SymmetricPlacement B' T (fun l => place l)
  have read (l : Fin 1) (i j : D 0) :
      wordMatrices word A l i.val j.val = Q.interaction.table i.val j.val := by
    have orig : A (Fin.castAdd 1 original) = P.interaction.table :=
      (appendOne_old _ _ _).trans originalRead
    have mask : A (Fin.last b) = E := appendOne_aux _ _
    simp only [wordMatrices, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      orig, mask, mul_one]
    by_cases hs : sheet i.val = sheet j.val <;> simp [Q, maskedPresentation, maskedInteraction, E, hs]
  have fibres (x : Fin q) : Nat.card {i : D 0 // i.val = x} = 1 := by
    let : Nonempty {i : D 0 // i.val = x} := ⟨⟨⟨x, Set.mem_univ _⟩, rfl⟩⟩
    let : Subsingleton {i : D 0 // i.val = x} :=
      ⟨fun i j => Subtype.ext (Subtype.ext (i.property.trans j.property.symm))⟩
    exact Nat.card_unique
  let placePublic := constantDomainClassPaletteStructuredFiniteQuery P.field.planarHomBasis
    (wordMatrices word A) U D SymmetricPlacement T (fun _ : Fin 1 => 0) 0 (fun _ => trivial)
      Subtype.val 1 zero_lt_one fibres (fun _ => Q.interaction.table) (fun _ => read 0)
  exact ((paid.comp addSelector).comp expand).comp
    (placePublic.comp (publicToOneLabelMixedFiniteQuery Q))

/-- The colour support graph of the masked interaction. -/
def maskSupport :=
  colorSupport (maskedInteraction P sheet).table (maskedInteraction P sheet).symmetric

private theorem supportEdge_sheet {i j : Fin q} (h : (maskSupport P sheet).Adj i j) : sheet i = sheet j := by
  by_contra different
  exact h.2 (by simp [maskedInteraction, different])

/-- In a zero-free original interaction, every selected nonempty
sheet is exactly one numerical support component of the mask. -/
theorem maskedComponent_eq_sheet (live : ∀ i j, P.interaction.table i j ≠ 0) (root i : Fin q) :
    i ∈ ((maskSupport P sheet).connectedComponentMk root).supp ↔ sheet i = sheet root := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons edge tail ih => exact (supportEdge_sheet P sheet edge).trans ih
  · intro hs
    by_cases eq : i = root
    · subst i
      exact SimpleGraph.Reachable.refl _
    · have edge : (maskSupport P sheet).Adj i root := ⟨eq, by
        simpa only [maskedInteraction, ite_eq_left hs] using live i root⟩
      exact edge.reachable

/-- The selected component can be queried at the original source
once the simultaneous sheet mask has been paid. -/
def maskedSheetToOriginalFiniteQuery
    (mask : PublicFiniteQuery (maskedPresentation P sheet) P)
    (root : Fin q) :
    let Q := maskedPresentation P sheet
    let c := (maskSupport P sheet).connectedComponentMk root
    PublicFiniteQuery (Q.restrictToFinset (supportBlockFinset Q c)) P :=
  mask.comp (supportBlockAllFieldFiniteQuery (maskedPresentation P sheet)
    ((maskSupport P sheet).connectedComponentMk root))

end SymPlGH.SheetSelector
