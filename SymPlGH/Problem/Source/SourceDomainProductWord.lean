module

public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch

/-!
# Appending a product of separately specialized labels

Each specialized factor has its own parallel interpolation at
the common permitted placement. A fixed parallel word then
compiles the product label while retaining every original label.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {Q W K : Type} [Field K] [Algebra ℚ K]
variable {q dim b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- Pay the product of a fixed family of appended binary factors.
All factors use the same allowed placements. -/
def domainAppendSpecializedProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dim) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (w : Fin q → K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (N : Fin a → Matrix (Fin q) (Fin q) K) (old : Fin a → Fin b)
    (allowed : Fin dt → Fin dt → Prop)
    (places : ∀ i x y, allowed x y → B (old i) x y)
    (zero : ∀ i x y, M (old i) x y = 0 → N i x y = 0)
    (products : ∀ i, HasProductMaps (fun p : Fin q × Fin q => M (old i) p.1 p.2)
      (fun p => N i p.1 p.2))
    (access : DomainProductQuery basis M U w D B T qbits wbits oracle) :
    DomainProductQuery basis (appendOne M (fun x y => ∏ i, N i x y)) U w D
      (appendOne B allowed) T qbits wbits oracle := by
  let N' := appendFamily M N
  let B' := appendFamily B (fun (_ : Fin a) => allowed)
  let pay := domainBinaryFiniteProductStructuredFiniteQuery basis M U w D B T
    N (fun _ => allowed) old places zero products access
  let word : Fin (b+1) → List (Fin (b+a)) :=
    appendOne (fun i => [i.castAdd a]) (List.ofFn (fun i : Fin a => i.natAdd b))
  have typed (i : Fin (b+1)) (s t : Fin dt) (legal : appendOne B allowed i s t) :
      ∀ j ∈ word i, B' j s t := by
    revert legal
    refine Fin.lastCases ?_ ?_ i
    · intro legal j membership
      have hst : allowed s t := by simpa only [appendOne_aux] using legal
      simp only [word, appendOne_aux, List.mem_ofFn] at membership
      obtain ⟨l, rfl⟩ := membership
      simpa only [B', appendFamily_new] using hst
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      intro legal j membership
      simp only [word, appendOne_old, List.mem_singleton] at membership
      simpa only [B', membership, appendFamily_old, appendOne_old] using legal
  have evaluated :
      wordMatrices word N' = appendOne M (fun x y => ∏ i, N i x y) := by
    funext i x y
    let table : Matrix (Fin q) (Fin q) K := fun x y => ∏ i, N i x y
    change wordMatrices word N' i x y = appendOne M table i x y
    refine Fin.lastCases ?_ ?_ i
    · rw [appendOne_aux]
      simp only [word, appendOne_aux, wordMatrices, List.map_ofFn, List.prod_ofFn,
        Function.comp_apply, N', appendFamily_new, table]
    · intro j
      rw [show j.castSucc = j.castAdd 1 from Fin.ext rfl, appendOne_old]
      simp only [word, wordMatrices, appendOne_old, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, N', appendFamily_old, mul_one]
  have expanded := domainBinaryWordExpansionStructuredFiniteQuery
    basis word N' U w D (appendOne B allowed) B' T typed
  rw [evaluated] at expanded
  exact pay.comp expanded

end PlanarHom.Complexity.MixedCode
