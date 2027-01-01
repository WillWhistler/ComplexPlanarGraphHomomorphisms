module

public import SymPlGH.Paper.Section14RecordProgramDetached
public import SymPlGH.Paper.Section14RecordDetachedReversedGen
public import SymPlGH.Paper.Section14RecordDetachedReversedForm
public import SymPlGH.Paper.WireSystemRouteReplica

/-!
# Lemma 14.22 as printed

Lemma 14.22 (a detached tree is replaced by a box). Let `W` have finite type. The datum is read at its replica of
order one at roots (`replicaAtRoots`), which has the same matrix, and the wire system of Lemma 14.13 is the route wire
system there. For the value `ψ` of a closed tree of one side, on the string of the wires that leave it, one test,
computed in polynomial time from the side, the tree and the program of its strings (`listedTest`), decides whether
`ψ = 0`; when `ψ ≠ 0` it returns a displacement wire `N` of the side of the tree (the wire type of a vacuum of the side),
and the box `φ` (the map `φ_ψ` with its scalar) is a map of the system from `N` to the string of the tree with
`ψ = φ(base vector of N)`.

* `detached_step_full_at`: the clauses at a route entrance and a route wire system.
* `detached_step_full`: the lemma at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Decision.Even.Open
  SymPlGH.Complexity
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

private theorem comp_smul_f (dim : ℕ → ℕ) (x y : NVal) (c : ℂ) (o i : List ℕ) :
    (NVal.comp dim x (NVal.smul c y)).f o i = c * (NVal.comp dim x y).f o i := by
  by_cases h : x.tgt = y.src
  · simp only [NVal.comp, NVal.smul, h, ↓reduceIte, ← sumOver_mul_left, mul_assoc]
  · simp [NVal.comp, NVal.smul, h]

/-- **Lemma 14.22 at a route wire system**: the test `listedTest` is computed in polynomial time, and for every closed
tree of the side `s` of a record (well formed, of the listed readouts of the side, with distinct legs) it returns
`none` exactly when the value of the tree vanishes at every valid index list of its legs; when it returns `N`, then
`N` is the wire type of a vacuum of the side `s` (a displacement wire of the side), the box `φ` (`φ_ψ` with its scalar)
goes from `N` to the dual of the string of the tree and is a map of the system, and `φ` applied to the base vector of
`N` has the value of the tree, read at the reversed index list. -/
theorem detached_step_full_at (W : RouteWireSystem X) :
    PolytimeComputable treeBits (optionBitEncoding natBitEncoding) (listedTest W) ∧
    ∀ (letters : List ℕ) (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming),
      (t.toCTree ws nm).leaves = [] → (t.toCTree ws nm).WF ((kit (routeBlocks X)).strand s) letters →
      (t.toCTree ws nm).DecsIn ((routeBlocks X).decs s) → (t.toCTree ws nm).legs.Nodup →
      (listedTest W (s, t, ws) = none ↔ ∀ ℓ : ℕ → ℕ,
          Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks X)).strand s))
            ((t.toCTree ws nm).legs.map ℓ) →
          closedTreeValue (kit (routeBlocks X)) s ws nm t ℓ = 0) ∧
      ∀ N, listedTest W (s, t, ws) = some N →
        (∃ ω, ω ∈ (routeTable X (routeTyping X)).vacua s ∧ N = bankBlock s ω) ∧
        (NVal.smul (detachedScale X N) (detachedMapR X t ws N)).src = [(N, false)] ∧
        (NVal.smul (detachedScale X N) (detachedMapR X t ws N)).tgt =
          WordNode.dualWord ((t.toCTree ws nm).word ((kit (routeBlocks X)).strand s)) ∧
        genMap (routeBlocks X) (detachedMapR X t ws N).src (detachedMapR X t ws N).tgt
          (NVal.smul (detachedScale X N) (detachedMapR X t ws N)).f ∧
        ∀ ℓ : ℕ → ℕ,
          Valid (kit (routeBlocks X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks X)).strand s))
            ((t.toCTree ws nm).legs.map ℓ) →
          (NVal.comp (kit (routeBlocks X)).dim (detachedBase X N)
              (NVal.smul (detachedScale X N) (detachedMapR X t ws N))).f
            (((t.toCTree ws nm).legs).map ℓ).reverse [] = closedTreeValue (kit (routeBlocks X)) s ws nm t ℓ := by
  refine ⟨listedTest_polytime W, fun letters s t ws nm hl hw hd hn => ?_⟩
  obtain ⟨-, -, good, -⟩ := detached_setup s t ws nm letters hw hd hl
  have e : listedTest W (s, t, ws) = detachedTest X (s, t, ws) := by
    rw [listedTest_eq W s t ws (RTree.decsR_of_decsIn _ _ nm t hd), DetachedTables.tableTest_eq W s t ws good]
  rw [e]
  refine ⟨detachedTest_eq_none s t ws nm letters hw hd hl hn, fun N hN => ?_⟩
  obtain ⟨ω, hω, rfl⟩ := detachedTest_bank hN
  refine ⟨⟨ω, hω, rfl⟩, detachedMapR_src (X := X) t ws _, ?_, detachedMapR_scaled_genMap s t ws nm letters hw hd hl hN,
    fun ℓ vℓ => ?_⟩
  · show (detachedMapR X t ws (bankBlock s ω)).tgt = _
    simp only [detachedMapR, NVal.revOut, detachedMap, (bankBlock_digits s ω).2.2]
    rw [toCTree_word]
  · rw [comp_smul_f]
    exact detachedMapR_value s t ws nm letters hw hd hl hN ℓ vℓ

end Route

/-- **Lemma 14.22 (a detached tree is replaced by a box)**, at every even datum of finite raw type, read at its
replica of order one at roots: there is an entrance of the route with a route wire system (the wire system of
Lemma 14.13), and at every such wire system the test `listedTest` is computed in polynomial time and, for every
closed tree of one side of a record (well formed, of the listed readouts of the side, with distinct legs), decides
whether its value `ψ` vanishes; when it does not, it returns a displacement wire `N` of the side, and the box `φ`
(`φ_ψ` with its scalar) from `N` to the string of the tree is a map of the system with `ψ = φ(base vector of N)`. -/
theorem detached_step_full {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1), letI := E.nonempty;
      Nonempty (RouteWireSystem E.X) ∧ ∀ W : RouteWireSystem E.X,
      PolytimeComputable treeBits (optionBitEncoding natBitEncoding) (listedTest W) ∧
      ∀ (letters : List ℕ) (s : Bool) (t : RTree) (ws : WordProgram) (nm : Naming),
        (t.toCTree ws nm).leaves = [] → (t.toCTree ws nm).WF ((kit (routeBlocks E.X)).strand s) letters →
        (t.toCTree ws nm).DecsIn ((routeBlocks E.X).decs s) → (t.toCTree ws nm).legs.Nodup →
        (listedTest W (s, t, ws) = none ↔ ∀ ℓ : ℕ → ℕ,
            Valid (kit (routeBlocks E.X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks E.X)).strand s))
              ((t.toCTree ws nm).legs.map ℓ) →
            closedTreeValue (kit (routeBlocks E.X)) s ws nm t ℓ = 0) ∧
        ∀ N, listedTest W (s, t, ws) = some N →
          (∃ ω, ω ∈ (routeTable E.X (routeTyping E.X)).vacua s ∧ N = bankBlock s ω) ∧
          (NVal.smul (detachedScale E.X N) (detachedMapR E.X t ws N)).src = [(N, false)] ∧
          (NVal.smul (detachedScale E.X N) (detachedMapR E.X t ws N)).tgt =
            WordNode.dualWord ((t.toCTree ws nm).word ((kit (routeBlocks E.X)).strand s)) ∧
          genMap (routeBlocks E.X) (detachedMapR E.X t ws N).src (detachedMapR E.X t ws N).tgt
            (NVal.smul (detachedScale E.X N) (detachedMapR E.X t ws N)).f ∧
          ∀ ℓ : ℕ → ℕ,
            Valid (kit (routeBlocks E.X)).dim ((t.toCTree ws nm).word ((kit (routeBlocks E.X)).strand s))
              ((t.toCTree ws nm).legs.map ℓ) →
            (NVal.comp (kit (routeBlocks E.X)).dim (detachedBase E.X N)
                (NVal.smul (detachedScale E.X N) (detachedMapR E.X t ws N))).f
              (((t.toCTree ws nm).legs).map ℓ).reverse [] = closedTreeValue (kit (routeBlocks E.X)) s ws nm t ℓ := by
  obtain ⟨E, hW, -⟩ := exists_routeWireSystem_of_finiteRawType Cy even raw
  let _ := E.nonempty
  exact ⟨E, hW, fun W => detached_step_full_at W⟩

/-- **Lemma 14.22 (a detached tree is replaced by a box).** The printed statement: `detached_step_full`. -/
alias detached_step := detached_step_full

end SymPlGH.Paper.Section14Record
