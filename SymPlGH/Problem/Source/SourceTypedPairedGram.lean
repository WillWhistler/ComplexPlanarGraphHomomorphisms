module

public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Core.Finite.FiniteProductInverseCompatibility
public import PlanarHom.TypedMixedPhysicalAvailabilityGram
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Paired Gram from two typed planar paths

Both paths have a private vertex in the specified column domain.
The two binary labels are read in the same orientation on each
path, with opposite assignments to the two root endpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteContext
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K]
variable {dimension b u dt : ℕ}

private theorem reverseWhere_planarEdgeGadget
    {I E : Type} {G : TwoTerminal I E} (planar : TwoTerminal.PlanarEdgeGadget G)
    (flip : E → Bool) : TwoTerminal.PlanarEdgeGadget (G.reverseWhere flip) := by
  obtain ⟨drawing, outer⟩ := planar
  refine ⟨drawing.reverseWhere flip, ?_⟩
  have samePoints : (drawing.reverseWhere flip).point = drawing.point := rfl
  have sameRanges (e : E) :
      Set.range ((drawing.reverseWhere flip).curve e) = Set.range (drawing.curve e) := by
    unfold MultiGraph.PlaneDrawing.reverseWhere
    cases h : flip e
    · simp only [h]
      rfl
    · simp only [h]
      change Set.range (fun t => drawing.curve e (unitInterval.symm t)) =
        Set.range (drawing.curve e)
      exact unitInterval.symm_bijective.surjective.range_comp (drawing.curve e)
  have sameSupport : (drawing.reverseWhere flip).support = drawing.support := by
    simp only [MultiGraph.PlaneDrawing.support, samePoints, sameRanges]
  simpa only [MultiGraph.PlaneDrawing.OuterCofacial, samePoints, sameSupport] using outer

def inwardGramPath : TwoTerminal (Fin 1) (Fin 2) :=
  crossGramPath.reverseWhere (fun e => finTwoEquiv e)

private theorem inwardGramPath_planar : TwoTerminal.PlanarEdgeGadget inwardGramPath :=
  reverseWhere_planarEdgeGadget crossGramPath_planar finTwoEquiv

abbrev pairedEdgeIndex : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

def pairedGramPaths : TwoTerminal (Fin 2) (Fin 4) :=
  (inwardGramPath.parallel inwardGramPath).reindexInternal finSumFinEquiv pairedEdgeIndex

theorem pairedGramPaths_planar : TwoTerminal.PlanarEdgeGadget pairedGramPaths :=
  TwoTerminal.reindexInternal_planar _ _ _ (inwardGramPath_planar.parallel inwardGramPath_planar)

private theorem pairedGramPaths_ends (e : Fin 4) :
    pairedGramPaths.src e = .inl (![false, true, false, true] e) ∧
      pairedGramPaths.dst e = .inr (![0, 0, 1, 1] e) := by
  fin_cases e <;> exact ⟨rfl, rfl⟩

/-- The paired path table on the ambient colour set. Both sums
contract over the selected private domain. -/
def restrictedPairedRowGram
    (A V : Matrix C C K) (columns : Set C) : Matrix C C K :=
  fun i j =>
    (∑ c, indicator columns c * (A i c * V j c)) *
      (∑ c, indicator columns c * (A j c * V i c))

theorem pairedGramPaths_value
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (original other : Fin b) (colTag : Fin dt) (i j : C) :
    coloredDomainInteraction pairedGramPaths ![original, other, other, original]
        (fun _ : Fin 2 => colTag) M D i j =
      restrictedPairedRowGram (M original) (M other) (D colTag) i j := by
  let first (c : C) := indicator (D colTag) c * (M original i c * M other j c)
  let second (c : C) := indicator (D colTag) c * (M original j c * M other i c)
  unfold coloredDomainInteraction restrictedPairedRowGram
  calc
    _ = ∑ cs : C × C, first cs.1 * second cs.2 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv C)
      intro η
      simp only [Fin.prod_univ_two, Fin.prod_univ_four,
        (pairedGramPaths_ends (0 : Fin 4)).1, (pairedGramPaths_ends (0 : Fin 4)).2,
        (pairedGramPaths_ends (1 : Fin 4)).1, (pairedGramPaths_ends (1 : Fin 4)).2,
        (pairedGramPaths_ends (2 : Fin 4)).1, (pairedGramPaths_ends (2 : Fin 4)).2,
        (pairedGramPaths_ends (3 : Fin 4)).1, (pairedGramPaths_ends (3 : Fin 4)).2]
      change (indicator (D colTag) (η 0) * indicator (D colTag) (η 1)) *
        (M original i (η 0) * M other j (η 0) *
          M other i (η 1) * M original j (η 1)) =
        first (η 0) * second (η 1)
      unfold first second
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum, first, second]

/-- The two-path gadget appends a same-tag binary through a single
planar query, retaining all already present labels. -/
def pairedRowGramAppendStructuredFiniteQuery [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original other : Fin b) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (otherPlaced : B other rowTag colTag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T g} =>
        totalEvaluation
          (appendOne M (restrictedPairedRowGram (M original) (M other) (D colTag)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    pairedGramPaths ![original, other, other, original]
      (fun _ => colTag) pairedGramPaths_planar M U D B T
      (fun x y => x = rowTag ∧ y = rowTag) rowTag ?_
      (restrictedPairedRowGram (M original) (M other) (D colTag)) ?_
  · intro x y h e
    obtain ⟨rfl, rfl⟩ := h
    fin_cases e
    · exact placed
    · exact otherPlaced
    · exact otherPlaced
    · exact placed
  · intro x y _ i _ j _
    exact pairedGramPaths_value M D original other colTag i j

/-- The second path uses the scaled pointwise inverse of the first
label. This is the normalized conjugate on a unit-modulus block. -/
def scaledEntryInverse (A : Matrix C C K) (scale : K) : Matrix C C K :=
  fun i j => scale * (A i j)⁻¹

theorem scaled_inverse_hasProductMaps {I : Type}
    (A : I → K) (scale : K) :
    HasProductMaps A (fun i => scale * (A i)⁻¹) := by
  apply hasProductMaps_of_compatible
  intro xs ys length hx hy equal
  have inverse := SymPlGH.inverse_product_compatible A xs ys length hx hy equal
  have product (zs : List I) :
      (zs.map (fun i => scale * (A i)⁻¹)).prod =
        scale ^ zs.length * (zs.map (fun i => (A i)⁻¹)).prod := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
      ac_rfl
  rw [product xs, product ys, length, inverse]

/-- The paired table can be appended directly to the paid language.
The internal inverse label is placed on the original row-column pair. -/
def pairedScaledInverseGramStructuredFiniteQuery
    {q : ℕ} [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    (scale : K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T g} =>
        totalEvaluation
          (appendOne M (restrictedPairedRowGram (M original)
            (scaledEntryInverse (M original) scale) (D colTag)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let inverse := scaledEntryInverse (M original) scale
  let gram := restrictedPairedRowGram (M original) inverse (D colTag)
  let inversePolicy := fun x y : Fin dt => x = rowTag ∧ y = colTag
  let gramPolicy := fun x y : Fin dt => x = rowTag ∧ y = rowTag
  let M₁ := appendOne M inverse
  let B₁ := appendOne B inversePolicy
  let M₂ := appendOne M₁ gram
  let B₂ := appendOne B₁ gramPolicy
  let payInverse := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T inversePolicy inverse original
    (fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact placed)
    (fun i j h => by simp [inverse, scaledEntryInverse, h])
    (scaled_inverse_hasProductMaps (fun p : Fin q × Fin q => M original p.1 p.2) scale)
  have payGram := pairedRowGramAppendStructuredFiniteQuery basis M₁ U D B₁ T
    (Fin.castAdd 1 original) (Fin.last b) rowTag colTag
    (by simpa only [B₁, appendOne_old] using placed)
    (by simp [B₁, inversePolicy, appendOne_aux])
  have compute :
      restrictedPairedRowGram (M₁ (Fin.castAdd 1 original)) (M₁ (Fin.last b)) (D colTag) =
        gram := by
    simp only [M₁, appendOne_old, appendOne_aux, gram]
  rw [compute] at payGram
  let insert : Fin (b + 1) → Fin (b + 1 + 1) :=
    appendOne (fun i : Fin b => Fin.castAdd 1 (Fin.castAdd 1 i)) (Fin.last (b + 1))
  have policy (l : Fin (b + 1)) (x y : Fin dt) :
      appendOne B gramPolicy l x y → B₂ (insert l) x y := by
    refine Fin.lastCases ?_ ?_ l
    · simp only [insert, B₂, appendOne_aux]
      exact id
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      simp only [insert, B₂, B₁, appendOne_old]
      exact id
  have tables : M₂ ∘ insert = appendOne M gram := by
    funext l
    refine Fin.lastCases ?_ ?_ l
    · simp only [Function.comp_apply, insert, M₂, appendOne_aux]
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      simp only [Function.comp_apply, insert, M₂, M₁, appendOne_old]
  have aliases := domainBinaryRelabelStructuredFiniteQuery basis insert M₂ U
    (fun _ => 1) D (appendOne B gramPolicy) B₂ T policy
  rw [tables] at aliases
  exact payInverse.comp (payGram.comp aliases)

end SymPlGH.TwoSorted
