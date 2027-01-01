module

public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceActualTwinBatch

/-!
# Public queries for a paid same-shore table

Tagging every vertex by the selected domain and assigning the chosen
label to each ordered edge compiles the whole public graph. The
transport includes loops, parallel edges, and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {n q b u dt hostSize : ℕ}
variable (F : ExactFieldPresentation) (D : Fin dt → Set (Fin q))
variable (tag : Fin dt) (colours : Fin n ≃ D tag)

/-- The exact public matrix obtained by numbering one paid domain. -/
def sameShorePublicPresentation (A : Matrix (Fin q) (Fin q) F.K)
    (symmetric : ∀ i j : D tag, A i.val j.val = A j.val i.val) : Presentation n where
  field := F
  interaction := ⟨fun i j => A (colours i).val (colours j).val,
    fun i j => symmetric (colours i) (colours j)⟩

/-- A placed paid same-shore label pays the induced symmetric public
GH problem with the same exact coefficient presentation. -/
def sameShorePublicFiniteQuery (host : Presentation hostSize)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (selected : Fin b) (placed : B selected tag tag)
    (symmetric : ∀ i j : D tag, M selected i.val j.val = M selected j.val i.val)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding (value host)) :
    PublicFiniteQuery (sameShorePublicPresentation F D tag colours (M selected) symmetric) host := by
  classical
  let R := sameShorePublicPresentation F D tag colours (M selected) symmetric
  let domain := constantDomainStructuredFiniteQuery F.planarHomBasis M U D B T
    (fun _ : Fin 1 => selected) tag (fun _ => placed)
  let rename := PlanarHom.ActualTwins.reindexStructuredFiniteQuery F.planarHomBasis
    (fun i j : D tag => M selected i.val j.val) (fun _ => 1) colours
  exact available.comp (domain.comp (rename.comp (publicToOneLabelMixedFiniteQuery R)))

end SymPlGH.GHStatement
