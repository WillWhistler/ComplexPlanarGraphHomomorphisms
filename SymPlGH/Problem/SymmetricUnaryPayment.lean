module

public import SymPlGH.Problem.SymmetricToSortedDouble
public import SymPlGH.Problem.TwoSorted.TwoSortedCrossDomainQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientRank
public import SymPlGH.Problem.Twin.TwinExpansion
public import SymPlGH.Problem.Source.SourceMixedPublicFiniteQuery
public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary
public import SymPlGH.Problem.NeutralUnaryTorsionRatio

/-!
# Paid unary ratios on a symmetric source

A full-domain record contributes one on every colour. Removing those
records gives a costed query to the public symmetric matrix. Rooted
plane gadgets can be appended as actual unary fields in this language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} (P : Presentation q)

/-- The single domain of a symmetric source: all colours. -/
abbrev symmetricFullDomain (q : ℕ) : Fin 1 → Set (Fin q) := fun _ => Set.univ
/-- The binary placement of a symmetric source, allowing everything. -/
abbrev SymmetricPlacement : Fin 1 → Fin 1 → Fin 1 → Prop := fun _ _ _ => True
/-- The empty unary placement. -/
abbrev NoUnaryPlacement : Fin 0 → Fin 1 → Prop := Fin.elim0
abbrev symmetricTypedInput := {g : MixedCode // EncodedGraph SymmetricPlacement NoUnaryPlacement g}
abbrev mixedInput := {g : MixedCode // g.PlanarValid 1 0}
abbrev symmetricTypedBits := (MixedCode.encoding.restrict
  (EncodedGraph SymmetricPlacement NoUnaryPlacement)).toFinEncoding
abbrev mixedBits := (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)).toFinEncoding

def eraseSymmetricDomains (input : symmetricTypedInput) : mixedInput :=
  ⟨eraseDomains input.val,⟨eraseDomains_valid _ input.property.planarValid.1,
    by simpa only [eraseDomains_underlying] using input.property.planarValid.2⟩⟩

def eraseSymmetricDomainsProgram : Program symmetricTypedInput mixedInput
    symmetricTypedBits mixedBits := by
  have h : FP (MixedCode.encoding.restrict (EncodedGraph SymmetricPlacement NoUnaryPlacement))
      MixedCode.encoding (fun input : symmetricTypedInput => eraseDomains input.val) :=
    FP.transportInput Subtype.val (by intro _;rfl) fp_eraseDomains
  have typed : FP (MixedCode.encoding.restrict (EncodedGraph SymmetricPlacement NoUnaryPlacement))
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)) eraseSymmetricDomains :=
    h.transportOutput (by intro _;rfl)
  exact typed.toLocalProgram mixedBits (by intro _;rfl)

private theorem fullDomainTag_one (tag : Fin (0+1)) (x : Fin q) :
    extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K) (symmetricFullDomain q) tag x = 1 := by
  have atZero : tag = Fin.natAdd 0 (0 : Fin 1) := by
    apply Fin.ext
    have := tag.isLt
    omega
  rw [atZero]
  exact extendedUnaries_full _ _ _ rfl x

set_option backward.isDefEq.respectTransparency false in
theorem eraseSymmetricDomains_value (input : symmetricTypedInput) :
    totalEvaluation (fun _ : Fin 1 => P.interaction.table) (Fin.elim0 : Fin 0 → Fin q → P.field.K)
      (fun _ => 1) (eraseSymmetricDomains input).val =
    totalEvaluation (fun _ : Fin 1 => P.interaction.table)
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K) (symmetricFullDomain q))
      (fun _ => 1) input.val := by
  rw [totalEvaluation_valid _ _ _ _ (eraseSymmetricDomains input).property.1,
    totalEvaluation_valid _ _ _ _ input.property.planarValid.1]
  unfold MixedCode.evaluate
  apply Finset.sum_congr rfl
  intro assignment _
  have unit (m : ℕ × ℕ) : unaryValue input.val.vertices 1
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K) (symmetricFullDomain q)) assignment m = 1 := by
    simp only [unaryValue, fullDomainTag_one P, dite_eq_ite, ite_self]
  have unitProd : ((input.val.unaries).map (unaryValue input.val.vertices 1
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K) (symmetricFullDomain q)) assignment)).prod = 1 := by
    rw [funext unit]
    simp
  simp [eraseSymmetricDomains,eraseDomains,unitProd]

/-- Erasing the full-colour tags leaves the same plane multigraph
and gives one exact public query. -/
def symmetricDomainProductQuery :
    DomainProductQuery P.field.planarHomBasis (fun _ : Fin 1 => P.interaction.table)
      (Fin.elim0 : Fin 0 → Fin q → P.field.K) (fun _ => 1) (symmetricFullDomain q)
      SymmetricPlacement NoUnaryPlacement publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P) := by
  let paid := (oneLabelMixedToPublicFiniteQuery P).precomposeInput eraseSymmetricDomainsProgram
  have read := funext (eraseSymmetricDomains_value P)
  change StructuredFiniteQuery _ _ _ _
    (fun input : symmetricTypedInput => totalEvaluation (fun _ : Fin 1 => P.interaction.table)
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K) (symmetricFullDomain q))
      (fun _ => 1) input.val) (value P)
  rw [← read]
  exact paid

/-- The exact exposed unary of a fixed rooted plane gadget
over the original interaction. -/
def rootedSymmetricUnary {v e : ℕ} (G : MultiGraph (Unit ⊕ Fin v) (Fin e)) : Fin q → P.field.K :=
  SymPlGH.TwoSorted.rootedDomainUnary G (fun _ => 0) (fun _ => 0)
    (fun _ : Fin 1 => P.interaction.table) (symmetricFullDomain q)

end SymPlGH.GHStatement
