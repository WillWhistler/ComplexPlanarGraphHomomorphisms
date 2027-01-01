module

public import SymPlGH.Problem.Public.PublicColumnRestriction
public import SymPlGH.Problem.CrossGeneratorTranspose
public import SymPlGH.Problem.Source.SourceDomainReindexBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.MixedColorEquivalence

@[expose] public section

attribute [local simp] Function.swap

/-!
# Restriction to a row component

Exchange the roles of the two shores in the column compiler.
Rename the reserved tags back before the oracle call, with the
same graph, edge directions and field encoding.
-/

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open SymPlGH.Reduction.Exact
open scoped Classical

variable {l r t b : ℕ} {W : Type} [Fintype W]

def exchangeTag (s : Fin 2) : Fin 2 :=
  if s = 0 then 1 else 0

theorem exchangeColour_left (i : Fin r) :
    transposeBlockColours l r (Fin.castAdd l i) = Fin.natAdd l i := by
  change transposeBlockColours l r (finSumFinEquiv (.inl i)) = _
  simp [transposeBlockColours]

theorem exchangeColour_right (i : Fin l) :
    transposeBlockColours l r (Fin.natAdd r i) = Fin.castAdd r i := by
  change transposeBlockColours l r (finSumFinEquiv (.inr i)) = _
  simp [transposeBlockColours]

theorem exchange_colourDomain (tag : Fin 2) (x : Fin (r+l)) :
    transposeBlockColours l r x ∈ crossDomains l r (exchangeTag tag) ↔ x ∈ crossDomains r l tag := by
  have split := (finSumFinEquiv : Fin r ⊕ Fin l ≃ Fin (r+l)).surjective x
  obtain ⟨x,rfl⟩ := split
  rcases x with x | x
  · change transposeBlockColours l r (Fin.castAdd l x) ∈ _ ↔ Fin.castAdd l x ∈ _
    rw [exchangeColour_left]
    fin_cases tag <;> simp [domains, exchangeTag, colourSide_left, colourSide_right]
  · change transposeBlockColours l r (Fin.natAdd r x) ∈ _ ↔ Fin.natAdd r x ∈ _
    rw [exchangeColour_right]
    fin_cases tag <;> simp [domains, exchangeTag, colourSide_left, colourSide_right]

set_option backward.isDefEq.respectTransparency false in
/-- The public restriction to rows is paid using the placed transpose
and a return table whose support reads the row partition. -/
def publicRowRestrictionFiniteQuery
    (P : Presentation l r)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) P.field.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (reverse returnLabel : Fin b)
    (cross : B reverse 1 0) (sameSide : B returnLabel 0 0)
    (entries : ∀ x y, M reverse (Fin.natAdd l y) (Fin.castAdd r x) = P.block x y)
    (classOf : Fin l → W) (sector : W) (rows : Fin t ≃ {i : Fin l // classOf i = sector})
    (support : ∀ x y : Fin l, M returnLabel (Fin.castAdd r x) (Fin.castAdd r y) ≠ 0 ↔ classOf x = classOf y) :
    let F := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B emptyPolicies)) F F
      (SymPlGH.GHStatement.value (restrictPhysicalColumn P.transpose classOf sector rows).transpose.symmetricBlockPresentation)
      (fun g : {g : MixedCode // EncodedGraph B emptyPolicies g} =>
        totalEvaluation M (extendedUnaries (fun i : Fin 0 => i.elim0) (crossDomains l r)) (fun _ => 1) g.val) := by
  dsimp only
  let E : Fin (r+l) ≃ Fin (l+r) := transposeBlockColours l r
  let M' (i : Fin b) (x y : Fin (r+l)) := M i (E x) (E y)
  let B' (i : Fin b) (s t : Fin 2) := B i (exchangeTag s) (exchangeTag t)
  let U : Fin 0 → Fin (l+r) → P.field.K := Fin.elim0
  have cross' : B' reverse 0 1 := cross
  have same' : B' returnLabel 1 1 := sameSide
  have entries' (x : Fin r) (y : Fin l) :
      M' reverse (Fin.castAdd l x) (Fin.natAdd r y) = P.transpose.block x y := by
    change M reverse (transposeBlockColours l r (Fin.castAdd l x)) (transposeBlockColours l r (Fin.natAdd r y)) = P.block y x
    rw [exchangeColour_left, exchangeColour_right]
    exact entries y x
  have support' (x y : Fin l) :
      M' returnLabel (Fin.natAdd r x) (Fin.natAdd r y) ≠ 0 ↔ classOf x = classOf y := by
    change M returnLabel (transposeBlockColours l r (Fin.natAdd r x)) (transposeBlockColours l r (Fin.natAdd r y)) ≠ 0 ↔ _
    rw [exchangeColour_right, exchangeColour_right]
    exact support x y
  have unaries :
      extendedUnaries (fun i : Fin 0 => i.elim0) (crossDomains r l) =
        fun i x => extendedUnaries U ((crossDomains l r) ∘ exchangeTag) i (E x) := by
    funext i x
    refine Fin.addCases (fun u => u.elim0) (fun side => ?_) i
    simp only [extendedUnaries, Fin.addCases_right, Function.comp_apply, E, indicator]
    rw [exchange_colourDomain]
  let sectorQuery := publicColumnRestrictionFiniteQuery P.transpose M' B' reverse returnLabel
    cross' same' entries' classOf sector rows support'
  have align : (fun g : {g : MixedCode // EncodedGraph B' emptyPolicies g} =>
      totalEvaluation M' (extendedUnaries (fun i : Fin 0 => i.elim0) (crossDomains r l))
        (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B' emptyPolicies g} =>
        totalEvaluation M (extendedUnaries U ((crossDomains l r) ∘ exchangeTag)) (fun _ => 1) g.val) := by
    funext g
    let valid := (g.property.planarValid B' emptyPolicies).1
    rw [unaries, totalEvaluation_valid _ _ _ _ valid, totalEvaluation_valid _ _ _ _ valid]
    exact evaluate_color_equiv E g.val valid M
      (extendedUnaries U ((crossDomains l r) ∘ exchangeTag)) (fun _ => 1)
  let rename := domainReindexStructuredFiniteQuery P.field.planarHomBasis exchangeTag M U (fun _ => 1)
    (crossDomains l r) B' B emptyPolicies emptyPolicies (fun _ _ _ h => h) (fun i => i.elim0)
  exact rename.comp (sectorQuery.changeSemantics
    (value_symmetricBlock_transpose (restrictPhysicalColumn P.transpose classOf sector rows)).symm align)

end SymPlGH.TwoSorted.NativeColumnCoupon
