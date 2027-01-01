module

public import SymPlGH.Paper.Section14RecordDetachedTables
public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# Lemma 14.22 on records, in the form of the step of the run

The test computed by the tables (`DetachedTables.tableTest`) decides, for every closed tree of a record of the side
`s` (well formed, of the listed readouts of the side, with distinct legs), whether its value vanishes, and otherwise
returns a displacement wire `N` such that the fixed scalar of `N` times the map `φ_ψ` of the kit on `N` applied to
the base vector of `N` has the value of the tree (`detached_step`). The kit is any record kit whose alphabet has the
dimensions of the kit at the matrix of the datum, whose maps of the detached trees are `detachedMapR` (the box seen from the face), and whose
constant at the index `c N` is the scalar `detachedScale N`.

Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Decision.Even.Open
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- **Lemma 14.22 on records**, the two clauses of the step: the test of the tables returns `none` exactly when the
value of the closed tree vanishes at every valid index list of its legs, and when it returns a wire `N`, the scalar
`K.const (c N)` times `φ_ψ` on `N` applied to the base vector of `N` has the value of the tree there, read at the
reversed index list. -/
theorem detached_step_core (W : RouteWireSystem X) (K : RecordKit) (letters : List ℕ) (c : ℕ → ℕ)
    (hdim : K.A.dim = (kit (routeBlocks X)).dim) (hdet : ∀ t ws N, K.detached t ws N = detachedMapR X t ws N)
    (hc : ∀ N, K.const (c N) = detachedScale X N)
    (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming)
    (hl : (t.toCTree ws nm).leaves = []) (hw : (t.toCTree ws nm).WF ((kit (routeBlocks X)).strand s) letters)
    (hd : (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s)) (hn : (t.toCTree ws nm).legs.Nodup) :
    (DetachedTables.tableTest W (s, t, ws) = none ↔ ∀ ℓ : ℕ → ℕ,
        Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks X)).strand s))
          ((t.toCTree ws nm).legs.map ℓ) →
        closedTreeValue (kit (routeBlocks X)) s ws nm t ℓ = 0) ∧
      ∀ N, DetachedTables.tableTest W (s, t, ws) = some N → ∀ ℓ : ℕ → ℕ,
        Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks X)).strand s))
          ((t.toCTree ws nm).legs.map ℓ) →
        K.const (c N) * (NVal.comp K.A.dim (detachedBase X N) (K.detached t ws N)).f
          (((t.toCTree ws nm).legs).map ℓ).reverse [] = closedTreeValue (kit (routeBlocks X)) s ws nm t ℓ := by
  obtain ⟨-, -, good, -⟩ := detached_setup s t ws nm letters hw hd hl
  rw [DetachedTables.tableTest_eq W s t ws good]
  refine ⟨detachedTest_eq_none s t ws nm letters hw hd hl hn, fun N hN ℓ vℓ => ?_⟩
  rw [hc, hdim, hdet]
  exact detachedMapR_value s t ws nm letters hw hd hl hN ℓ vℓ

/-- **Lemma 14.22 on records** (`DetachedSpec`) at the kit of the matrix of the datum, with the test computed by the
tables, the base vectors `detachedBase`, and any record kit whose alphabet has the dimensions of the kit, whose maps of
the detached trees are `detachedMapR` and whose constant at `scale N` is `detachedScale N`, given a polynomial-time
implementation of the test of the tables. -/
theorem detachedSpec_of_polytime (W : RouteWireSystem X) (K : RecordKit) (letters : List ℕ) (scale : ℕ → ℕ)
    (hdim : K.A.dim = (kit (routeBlocks X)).dim) (hdet : ∀ t ws N, K.detached t ws N = detachedMapR X t ws N)
    (hc : ∀ N, K.const (scale N) = detachedScale X N)
    (treeBits : BitEncoding (Bool × RTree × WordProgram))
    (hp : SymPlGH.Complexity.PolytimeComputable treeBits (optionBitEncoding natBitEncoding)
      (DetachedTables.tableTest W)) :
    DetachedSpec K (kit (routeBlocks X)) letters (routeBlocks X).decs (detachedBase X) scale :=
  ⟨DetachedTables.tableTest W, fun s t r nm _ _ hl hw hd hn =>
    detached_step_core W K letters scale hdim hdet hc s t r.program nm hl hw hd hn, treeBits, hp⟩

end Route

end SymPlGH.Paper.Section14Record
