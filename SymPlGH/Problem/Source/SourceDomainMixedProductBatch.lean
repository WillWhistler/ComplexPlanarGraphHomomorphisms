module

public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch

/-!
# Costed finite families of prescribed-domain product specializations

Each appended unary or binary label is interpolated using its own
source label and zero support. Composing the batches gives one exact
finite query from the language containing all the appended labels.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.ProductCompatibility
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {Q W K : Type} [Field K] [Algebra ℚ K]
variable {q dimension bt ut domainTypes : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- A fixed-field oracle query out of a typed mixed language with
prescribed colour domains and label-placement policies. -/
abbrev DomainProductQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (w : Fin q → K) (D : Fin domainTypes → Set (Fin q))
    (B : Fin bt → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin ut → Fin domainTypes → Prop)
    (qbits : SymPlGH.BitEncoding Q) (wbits : SymPlGH.BitEncoding W) (oracle : Q → W) :=
  StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
    qbits (numberFieldEncoding basis).toFinEncoding wbits
    (fun g : {g : MixedCode // EncodedGraph B T g} =>
      totalEvaluation M (extendedUnaries U D) w g.val) oracle

/-- Appending any fixed family of product-compatible binary labels
preserves a costed reduction for the whole original language. -/
def domainBinaryFiniteProductStructuredFiniteQuery {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (w : Fin q → K) (D : Fin domainTypes → Set (Fin q))
    (B : Fin bt → Fin domainTypes → Fin domainTypes → Prop)
    (T : Fin ut → Fin domainTypes → Prop)
    (N : Fin a → Matrix (Fin q) (Fin q) K)
    (NB : Fin a → Fin domainTypes → Fin domainTypes → Prop)
    (old : Fin a → Fin bt)
    (hpolicy : ∀ l x y, NB l x y → B (old l) x y)
    (hzero : ∀ l i j, M (old l) i j = 0 → N l i j = 0)
    (hproducts : ∀ l, HasProductMaps
      (fun p : Fin q × Fin q => M (old l) p.1 p.2) (fun p => N l p.1 p.2))
    (available : DomainProductQuery basis M U w D B T qbits wbits oracle) :
    DomainProductQuery basis (appendFamily M N) U w D
      (appendFamily B NB) T qbits wbits oracle := by
  induction a with
  | zero => simpa only [appendFamily_zero] using available
  | succ a ih =>
    let prev := ih (fun i => N i.castSucc) (fun i => NB i.castSucc) (fun i => old i.castSucc)
      (fun i => hpolicy i.castSucc) (fun i => hzero i.castSucc) (fun i => hproducts i.castSucc)
    let add := domainBinaryAppendProductStructuredFiniteQuery
      basis (appendFamily M (fun i : Fin a => N i.castSucc)) U w D
      (appendFamily B (fun i : Fin a => NB i.castSucc)) T
      (NB (Fin.last a)) (N (Fin.last a)) (Fin.castAdd a (old (Fin.last a)))
      (by simpa only [appendFamily_old] using hpolicy (Fin.last a))
      (by simpa only [appendFamily_old] using hzero (Fin.last a))
      (by simpa only [appendFamily_old] using hproducts (Fin.last a))
    have extendedQuery :
        DomainProductQuery basis
          (appendOne (appendFamily M (fun i : Fin a => N i.castSucc)) (N (Fin.last a)))
          U w D (appendOne (appendFamily B (fun i : Fin a => NB i.castSucc)) (NB (Fin.last a)))
          T qbits wbits oracle := StructuredFiniteQuery.comp prev add
    simpa only [← appendFamily_succ] using extendedQuery

end PlanarHom.Complexity.MixedCode
