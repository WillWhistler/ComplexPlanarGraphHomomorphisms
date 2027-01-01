module

public import PlanarHom.EdgeSubstitutionReduction
public import PlanarHom.UnaryLoopRealization
public import PlanarHom.MixedLabelAliasReductions
public import PlanarHom.TypedGadgetAppend
public import PlanarHom.ColoredEdgeGadgetJointReduction
public import PlanarHom.FisherLeafAttachments
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout

/-!
# Insertable lists: gadgets whose vertices carry unaries

A complement to Lemma 18.1 (insertable lists). A list of binaries `M` and unaries `U` over a
colour set is read as the problem of evaluating the planar graphs over it: planar graphs whose
edges carry binaries of the list and whose vertices carry unaries of the list
(`MixedCode.evaluationProblem`). The list is insertable for a problem `Π` when that evaluation
problem reduces to `Π` in polynomial time.

The value of any gadget with one or two terminals over the list, whose vertices (terminals
included) may carry unaries of the list, may be added to the list:

* `appendTwoTerminalWithUnariesReduction`, `insertableAppendTwoTerminal`: the binary of a
  plane outer-cofacial two-terminal gadget with unaries on its vertices;
* `appendOneTerminalWithUnariesReduction`, `insertableAppendOneTerminal`: the unary of a planar
  rooted gadget with unaries on its vertices.

A designated edge carrying the new binary is replaced by a copy of the gadget; a vertex carrying
the new unary receives a loop carrying the binary whose first terminal is the root of the gadget
and whose second terminal is an isolated vertex, and that loop is replaced by a copy of the
gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.InsertableUnaries

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.EdgeSubstitution PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open SymPlGH
open scoped BigOperators

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension bt ut p e : ℕ}

/-! ### Two terminals -/

/-- The vertex numbering of a two-terminal gadget: the two terminals first, then the private
vertices. -/
def vertexIndex (v : Bool ⊕ Fin p) : Fin (2 + p) :=
  finSumFinEquiv (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl (Fin p)) v)

/-- The template of a two-terminal gadget `G` whose edge `k` carries the binary `label k` and
whose vertices carry the unary occurrences `occ` (a vertex and the label of its unary). -/
def unaryTemplate (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) : Template where
  boundary := 2
  privateCount := p
  edges := (ofColoredTwoTerminal G label).edges
  unaries := occ.map fun o => ((vertexIndex o.1).val, o.2.val)

/-- **The value of a two-terminal gadget with unaries**: the sum over the colours of the
private vertices of the product of the binaries on the edges and the unaries on the vertices. -/
def gadgetValue (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) :
    Matrix C C K :=
  fun i j => ∑ η : Fin p → C,
    (∏ k, M (label k) (TwoTerminal.extend i j η (G.src k)) (TwoTerminal.extend i j η (G.dst k))) *
      (occ.map fun o => U o.2 (TwoTerminal.extend i j η o.1)).prod

theorem unaryTemplate_valid (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) : (unaryTemplate G label occ).code.Valid bt ut := by
  constructor
  · exact (ofColoredTwoTerminal_valid (ut := ut) G label).1
  · intro a ha
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨(vertexIndex o.1).isLt, o.2.isLt⟩

omit [Fintype C] [Algebra ℚ K] in
theorem extend_eq_mergeColor (τ : Fin 2 → C) (η : Fin p → C) (v : Bool ⊕ Fin p) :
    mergeColor τ η (vertexIndex v) = TwoTerminal.extend (τ 0) (τ 1) η v := by
  rcases v with (v | v)
  · cases v <;> simp [vertexIndex, mergeColor, TwoTerminal.extend] <;> rfl
  · simp [vertexIndex, mergeColor, TwoTerminal.extend]

omit [Fintype C] [Algebra ℚ K] in
theorem unaryTemplate_factor (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (τ : Fin 2 → C) (η : Fin p → C) :
    factor (unaryTemplate G label occ).code M U (mergeColor τ η) =
      factor (ofColoredTwoTerminal G label).code M U (mergeColor τ η) *
        (occ.map fun o => U o.2 (TwoTerminal.extend (τ 0) (τ 1) η o.1)).prod := by
  have hu (o : (Bool ⊕ Fin p) × Fin ut) :
      MixedCode.unaryValue (2 + p) ut U (mergeColor τ η) ((vertexIndex o.1).val, o.2.val) =
        U o.2 (TwoTerminal.extend (τ 0) (τ 1) η o.1) := by
    simp only [MixedCode.unaryValue, (vertexIndex o.1).isLt, o.2.isLt, and_self, ↓reduceDIte,
      Fin.eta]
    rw [extend_eq_mergeColor]
  have hcode : (ofColoredTwoTerminal G label).code.unaries = [] := rfl
  simp only [factor, hcode, List.map_nil, List.prod_nil, mul_one]
  congr 1
  simp only [unaryTemplate, Template.code, List.map_map, Function.comp_def]
  exact congrArg List.prod (List.map_congr_left fun o _ => hu o)

omit [Algebra ℚ K] in
theorem templateInteraction_unaryTemplate (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt) (occ : List ((Bool ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) :
    templateInteraction (unaryTemplate G label occ) M U = gadgetValue G label occ M U := by
  funext i j
  let τ : Fin 2 → C := fun v => if v.val = 0 then i else j
  have h0 : τ 0 = i := rfl
  have h1 : τ 1 = j := rfl
  have hsig := ofColoredTwoTerminal_signature G label M U τ
  unfold templateInteraction
  change templateSignature (unaryTemplate G label occ) M U τ = _
  unfold templateSignature
  change ∑ η : Fin p → C, factor (unaryTemplate G label occ).code M U (mergeColor τ η) = _
  simp only [unaryTemplate_factor, h0, h1]
  unfold gadgetValue
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  change factor (ofColoredFinGraph (twoTerminalFinGraph G) label).code M U (mergeColor τ η) = _
  rw [ofColoredFinGraph_factor]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hc (z : Bool ⊕ Fin p) :
      Sum.elim τ η ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) z) =
        TwoTerminal.extend i j η z := by
    rcases z with (z | z)
    · cases z <;> rfl
    · rfl
  exact congrArg₂ (M (label k)) (hc (G.src k)) (hc (G.dst k))

theorem unaryTemplate_planar (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (hG : TwoTerminal.PlanarEdgeGadget G) :
    TwoTerminal.PlanarEdgeGadget
      ((unaryTemplate G label occ).edgeGadget rfl (unaryTemplate_valid G label occ)) :=
  ofColoredTwoTerminal_planar (ut := ut) G label hG

/-- **A two-terminal gadget with unaries may be added to the list**: graphs over the list
together with the value of a plane outer-cofacial two-terminal gadget over the list, whose
vertices may carry unaries of the list, are evaluated with one query to the list. -/
def appendTwoTerminalWithUnariesReduction (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt) (occ : List ((Bool ⊕ Fin p) × Fin ut))
    (hG : TwoTerminal.PlanarEdgeGadget G) :
    PromisePolyTimeTuringReduction
      (evaluationProblem basis (appendOne M (gadgetValue G label occ M U)) U (fun _ => 1))
      (evaluationProblem basis M U (fun _ => 1)) := by
  let ts : List Template := List.ofFn (appendOne (fun l : Fin bt => identityTemplate l) (unaryTemplate G label occ))
  have hmem : ∀ t ∈ ts, (∃ l : Fin bt, t = identityTemplate l) ∨ t = unaryTemplate G label occ := by
    intro t ht
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ht
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · left; exact ⟨l, by simp only [appendOne, Fin.addCases_left]⟩
    · right; simp only [appendOne, Fin.addCases_right]
  have ht : ∀ t ∈ ts, t.code.Valid bt ut := by
    intro t h
    rcases hmem t h with ⟨l, rfl⟩ | rfl
    · exact ofColoredTwoTerminal_valid _ _
    · exact unaryTemplate_valid G label occ
  have hb : ∀ t ∈ ts, t.boundary = 2 := by
    intro t h
    rcases hmem t h with ⟨l, rfl⟩ | rfl <;> rfl
  have hp : ∀ t (h : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t h) (ht t h)) := by
    intro t h
    rcases hmem t h with ⟨l, rfl⟩ | rfl
    · exact ofColoredTwoTerminal_planar singleFinEdge (fun _ => l) singleFinEdge_planar
    · exact unaryTemplate_planar G label occ hG
  have r := fixedFamilyReduction basis ts M U ht hb hp
  have hlen : ts.length = bt + 1 := List.length_ofFn
  let ρ : Fin (bt + 1) → Fin ts.length := Fin.cast hlen.symm
  have hcomp : interactions ts M U ∘ ρ = appendOne M (gadgetValue G label occ M U) := by
    funext l
    simp only [Function.comp_apply, interactions, ρ, ts, List.get_eq_getElem, Fin.val_cast,
      List.getElem_ofFn]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [appendOne, Fin.addCases_left, Fin.eta, identityTemplate_signature]
    · simp only [appendOne, Fin.addCases_right, Fin.eta, templateInteraction_unaryTemplate]
  have relabel := binaryRelabelReduction basis ρ (interactions ts M U) U (fun _ => 1)
  rw [hcomp] at relabel
  exact relabel.trans r

/-- **Insertable lists stay insertable** when one adds the value of a two-terminal gadget over
the list whose vertices may carry unaries of the list. -/
def insertableAppendTwoTerminal {target : PromiseProblem} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (insertable : PromisePolyTimeTuringReduction (evaluationProblem basis M U (fun _ => 1)) target)
    (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (hG : TwoTerminal.PlanarEdgeGadget G) :
    PromisePolyTimeTuringReduction
      (evaluationProblem basis (appendOne M (gadgetValue G label occ M U)) U (fun _ => 1)) target :=
  (appendTwoTerminalWithUnariesReduction basis M U G label occ hG).trans insertable

/-! ### One terminal -/

/-- **The value of a rooted gadget with unaries**: the root has the colour `a`, and the sum runs
over the colours of the private vertices. -/
def rootedValue (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Unit ⊕ Fin p) × Fin ut)) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (a : C) : K :=
  ∑ η : Fin p → C,
    (∏ k, M (label k) (Sum.elim (fun _ => a) η (G.src k)) (Sum.elim (fun _ => a) η (G.dst k))) *
      (occ.map fun o => U o.2 (Sum.elim (fun _ => a) η o.1)).prod

/-- The root becomes the first terminal, and a new isolated vertex the second. -/
def rootVertex (p : ℕ) : ((Unit ⊕ Fin p) ⊕ Unit) ≃ (Bool ⊕ Fin p) where
  toFun
    | .inl (.inl _) => .inl false
    | .inl (.inr i) => .inr i
    | .inr _ => .inl true
  invFun
    | .inl false => .inl (.inl ())
    | .inl true => .inr ()
    | .inr i => .inl (.inr i)
  left_inv := by rintro ((⟨⟩ | i) | ⟨⟩) <;> rfl
  right_inv := by rintro (b | i); cases b <;> rfl; rfl

omit [Fintype C] in
theorem extend_rootVertex (a b : C) (η : Fin p → C) (v : Unit ⊕ Fin p) :
    TwoTerminal.extend a b η (rootVertex p (.inl v)) = Sum.elim (fun _ => a) η v := by
  cases v <;> rfl

/-- The two-terminal gadget of a rooted gadget, with an isolated second terminal. -/
def rootedTwoTerminal (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) : TwoTerminal (Fin p) (Fin e) :=
  (addIsolatedVertex G).reindex (rootVertex p) (Equiv.refl _)

theorem rootedTwoTerminal_planar (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (hG : G.Planar) :
    TwoTerminal.PlanarEdgeGadget (rootedTwoTerminal G) := by
  let root : Unit ⊕ Fin p := .inl ()
  have marker : (G.withEdge root root).Planar := hG.addIndexedLoops (fun _ : Unit => root)
  have edge := withEdge_planar_addIsolatedVertex G root root marker
  let transport : MultiGraph.IncidenceEquiv
      ((addIsolatedVertex G).withEdge (.inl root) (.inr ()))
      ((rootedTwoTerminal G).withEdge (.inl false) (.inl true)) :=
    { vertex := rootVertex p
      edge := Equiv.refl _
      src_eq := by rintro (k | ⟨⟩) <;> rfl
      dst_eq := by rintro (k | ⟨⟩) <;> rfl }
  exact planarEdgeGadget_of_withEdge_planar _ (transport.planar_iff.mp edge)

omit [Algebra ℚ K] in
theorem gadgetValue_rootedTwoTerminal (G : MultiGraph (Unit ⊕ Fin p) (Fin e))
    (label : Fin e → Fin bt) (occ : List ((Unit ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (i j : C) :
    gadgetValue (rootedTwoTerminal G) label (occ.map fun o => (rootVertex p (.inl o.1), o.2))
      M U i j = rootedValue G label occ M U i := by
  unfold gadgetValue rootedValue
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    change M (label k) (TwoTerminal.extend i j η (rootVertex p (.inl (G.src k))))
      (TwoTerminal.extend i j η (rootVertex p (.inl (G.dst k)))) = _
    rw [extend_rootVertex, extend_rootVertex]
  · simp only [List.map_map, Function.comp_def, extend_rootVertex]

/-- **A rooted gadget with unaries may be added to the list**: graphs over the list together with
the unary of a planar rooted gadget over the list, whose vertices may carry unaries of the list,
are evaluated with one query to the list. -/
def appendOneTerminalWithUnariesReduction (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (G : MultiGraph (Unit ⊕ Fin p) (Fin e))
    (label : Fin e → Fin bt) (occ : List ((Unit ⊕ Fin p) × Fin ut)) (hG : G.Planar) :
    PromisePolyTimeTuringReduction
      (evaluationProblem basis M (appendOne U (rootedValue G label occ M U)) (fun _ => 1))
      (evaluationProblem basis M U (fun _ => 1)) := by
  let occ2 := occ.map fun o => (rootVertex p (.inl o.1), o.2)
  let N : Matrix C C K := gadgetValue (rootedTwoTerminal G) label occ2 M U
  let M₁ := appendOne M N
  have hN (i j : C) : N i j = rootedValue G label occ M U i :=
    gadgetValue_rootedTwoTerminal G label occ M U i j
  -- forget the new binary
  have embed := binaryRelabelReduction basis (Fin.castSucc : Fin bt → Fin (bt + 1)) M₁
    (appendOne U (rootedValue G label occ M U)) (fun _ => 1)
  have hcast : M₁ ∘ Fin.castSucc = M := by
    funext l
    show Fin.addCases M (fun _ : Fin 1 => N) (Fin.castAdd 1 l) = M l
    exact Fin.addCases_left l
  rw [hcast] at embed
  -- the new unary is the diagonal of the new binary
  have diag := diagonalUnaryAppendReduction basis M₁ U (fun _ => 1) (Fin.last bt)
  have hdiag : (fun i => M₁ (Fin.last bt) i i) = rootedValue G label occ M U := by
    funext i
    have hl : M₁ (Fin.last bt) = N := by
      show Fin.addCases M (fun _ : Fin 1 => N) (Fin.natAdd bt (0 : Fin 1)) = N
      exact Fin.addCases_right (0 : Fin 1)
    rw [hl, hN]
  rw [hdiag] at diag
  -- the new binary is a two-terminal gadget value
  have two := appendTwoTerminalWithUnariesReduction basis M U (rootedTwoTerminal G) label occ2
    (rootedTwoTerminal_planar G hG)
  exact embed.trans (diag.trans two)

/-- **Insertable lists stay insertable** when one adds the value of a rooted gadget over the list
whose vertices may carry unaries of the list. -/
def insertableAppendOneTerminal {target : PromiseProblem} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (insertable : PromisePolyTimeTuringReduction (evaluationProblem basis M U (fun _ => 1)) target)
    (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (occ : List ((Unit ⊕ Fin p) × Fin ut)) (hG : G.Planar) :
    PromisePolyTimeTuringReduction
      (evaluationProblem basis M (appendOne U (rootedValue G label occ M U)) (fun _ => 1)) target :=
  (appendOneTerminalWithUnariesReduction basis M U G label occ hG).trans insertable

end SymPlGH.Paper.InsertableUnaries
