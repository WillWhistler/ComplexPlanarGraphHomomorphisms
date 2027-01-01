module

public import SymPlGH.Paper.TypedTemplatesWithUnaries
public import SymPlGH.Paper.InsertableGadgetsWithUnaries
public import SymPlGH.Problem.Actual.ActualNeutralSchurUnary

/-!
# Insertable lists, with prescribed domains: gadgets whose vertices carry unaries

A complement to Lemma 18.1 (insertable lists) in the setting of insertable lists of the library:
a list of binaries `M` and unaries `U` over colours with prescribed domains `D`, the binaries
permitted between the domains `B`, the unaries on the domains `T`, is insertable when it has a
`DomainProductQuery` (the values of its graphs are computed in polynomial time with the oracle of
the problem). The domains cover both kinds: for the bipartite problem the two sides are domains.

The value of any gadget with one or two terminals over an insertable list, whose vertices
(terminals included) may carry unaries of the list permitted on their domains, may be added to
the list:

* `typedAppendWithUnaries`: the binary `typedGadgetValue` of a plane outer-cofacial two-terminal
  gadget;
* `rootedAppendWithUnaries`: the unary `rootedDomainUnaryU` of a planar rooted gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TypedUnaries

open Classical
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.TypedGadgetAppend
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility SymPlGH.TypedPendant
open SymPlGH SymPlGH.TwoSorted SymPlGH.Reduction.Exact
open SymPlGH.Paper.InsertableUnaries (vertexIndex rootVertex extend_rootVertex rootedTwoTerminal
  rootedTwoTerminal_planar)
open scoped BigOperators

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension bt ut dt p e q : ℕ}

/-! ### The typed template of a gadget with unaries -/

/-- The typed template of a two-terminal gadget `G` whose edge `k` carries the binary `label k`,
whose private vertex `j` has the domain `privateTag j`, and whose vertices carry the unary
occurrences `occ` of the list. -/
def typedUnaryTemplate (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut)) : Template where
  boundary := 2
  privateCount := p
  edges := (ofTypedColoredTwoTerminal G label privateTag ut).edges
  unaries := occ.map (fun o => ((vertexIndex o.1).val, o.2.val)) ++
    (ofTypedColoredTwoTerminal G label privateTag ut).unaries

/-- **The value of a gadget with prescribed domains and unaries**: the sum over the colours of
the private vertices in their domains of the binaries on the edges times the unaries on the
vertices. -/
def typedGadgetValue (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) : Matrix C C K :=
  fun a b => ∑ η : Fin p → C,
    (∏ j, indicator (R := K) (D (privateTag j)) (η j)) *
      (∏ i, M (label i) (TwoTerminal.extend a b η (G.src i)) (TwoTerminal.extend a b η (G.dst i))) *
        (occ.map fun o => U o.2 (TwoTerminal.extend a b η o.1)).prod

theorem typedUnaryTemplate_valid (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut)) :
    (typedUnaryTemplate G label privateTag occ).code.Valid bt (ut + dt) := by
  have hv := ofTypedColoredTwoTerminal_valid G label privateTag ut (bt := bt) (dt := dt)
  refine ⟨hv.1, fun u hu => ?_⟩
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨(vertexIndex o.1).isLt, by have := o.2.isLt; omega⟩
  · exact hv.2 u hu

theorem typedUnaryTemplate_planar (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut))
    (hG : TwoTerminal.PlanarEdgeGadget G) :
    TwoTerminal.PlanarEdgeGadget ((typedUnaryTemplate G label privateTag occ).edgeGadget rfl
      (typedUnaryTemplate_valid G label privateTag occ)) :=
  ofTypedColoredTwoTerminal_planar G label privateTag ut hG

theorem typedUnaryTemplate_typing (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut)) (x y : Fin dt)
    (hedges : ∀ i, B (label i) (TwoTerminal.extend x y privateTag (G.src i))
      (TwoTerminal.extend x y privateTag (G.dst i)))
    (hunaries : ∀ o ∈ occ, T o.2 (TwoTerminal.extend x y privateTag o.1)) :
    TemplateTypingU B T (typedUnaryTemplate G label privateTag occ)
      (coloredNaturalTag x y privateTag) := by
  have typ := ofTypedColoredTwoTerminal_typing B G label privateTag ut x y hedges
  refine ⟨typedUnaryTemplate_valid G label privateTag occ, ?_, fun e he => typ.edges e he, ?_⟩
  · change (occ.map (fun o => ((vertexIndex o.1).val, o.2.val)) ++
      (ofTypedColoredTwoTerminal G label privateTag ut).unaries).filter _ = _
    have h1 : (occ.map (fun o => ((vertexIndex o.1).val, o.2.val))).filter
        (fun u => !isOrd ut u) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by
        obtain ⟨o, -, rfl⟩ := List.mem_map.mp hu
        simp [isOrd]
    have h2 : (ofTypedColoredTwoTerminal G label privateTag ut).unaries.filter
        (fun u => !isOrd ut u) = (ofTypedColoredTwoTerminal G label privateTag ut).unaries :=
      List.filter_eq_self.mpr fun u hu => by
        rw [ofTypedColoredTwoTerminal_unaries] at hu
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
        simp [isOrd]
    rw [List.filter_append, h1, h2, List.nil_append, typ.domains]
    rfl
  · intro u hu hlt
    change u ∈ occ.map (fun o => ((vertexIndex o.1).val, o.2.val)) ++
      (ofTypedColoredTwoTerminal G label privateTag ut).unaries at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hu
      change T ⟨o.2.val, hlt⟩ (coloredNaturalTag x y privateTag (vertexIndex o.1).val)
      rw [show vertexIndex o.1 = finSumFinEquiv ((Equiv.sumCongr finTwoEquiv.symm
        (Equiv.refl _)) o.1) from rfl, coloredNaturalTag_serialized]
      exact hunaries o ho
    · rw [ofTypedColoredTwoTerminal_unaries] at hu
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      simp at hlt

omit [Algebra ℚ K] in
theorem templateInteraction_typedUnaryTemplate (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt) (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) :
    templateInteraction (typedUnaryTemplate G label privateTag occ) M (extendedUnaries U D) =
      typedGadgetValue G label privateTag occ M U D := by
  funext a b
  let τ : Fin 2 → C := fun v => if v.val = 0 then a else b
  have hbase := ofTypedColoredTwoTerminal_signature_domains G label privateTag ut M U D τ
  have hfactor (η : Fin p → C) :
      factor (typedUnaryTemplate G label privateTag occ).code M (extendedUnaries U D)
          (mergeColor τ η) =
        factor (ofTypedColoredTwoTerminal G label privateTag ut).code M (extendedUnaries U D)
          (mergeColor τ η) *
          (occ.map fun o => U o.2 (TwoTerminal.extend a b η o.1)).prod := by
    have hu (o : (Bool ⊕ Fin p) × Fin ut) :
        MixedCode.unaryValue (2 + p) (ut + dt) (extendedUnaries U D) (mergeColor τ η)
          ((vertexIndex o.1).val, o.2.val) = U o.2 (TwoTerminal.extend a b η o.1) := by
      have hl : o.2.val < ut + dt := by have := o.2.isLt; omega
      simp only [MixedCode.unaryValue, (vertexIndex o.1).isLt, hl, and_self, ↓reduceDIte,
        Fin.eta]
      rw [SymPlGH.Paper.InsertableUnaries.extend_eq_mergeColor]
      have hc : (⟨o.2.val, hl⟩ : Fin (ut + dt)) = Fin.castAdd dt o.2 := rfl
      rw [hc]
      simp [extendedUnaries]
      rfl
    have h1 : factor (typedUnaryTemplate G label privateTag occ).code M (extendedUnaries U D)
        (mergeColor τ η) =
        ((ofTypedColoredTwoTerminal G label privateTag ut).edges.map
          (MixedCode.binaryValue (2 + p) bt M (mergeColor τ η))).prod *
        ((occ.map fun o => U o.2 (TwoTerminal.extend a b η o.1)).prod *
          ((ofTypedColoredTwoTerminal G label privateTag ut).unaries.map
            (MixedCode.unaryValue (2 + p) (ut + dt) (extendedUnaries U D)
              (mergeColor τ η))).prod) := by
      simp only [factor, typedUnaryTemplate, Template.code, List.map_append, List.prod_append,
        List.map_map, Function.comp_def]
      rw [List.map_congr_left (fun o _ => hu o)]
    have h2 : factor (ofTypedColoredTwoTerminal G label privateTag ut).code M
        (extendedUnaries U D) (mergeColor τ η) =
        ((ofTypedColoredTwoTerminal G label privateTag ut).edges.map
          (MixedCode.binaryValue (2 + p) bt M (mergeColor τ η))).prod *
          ((ofTypedColoredTwoTerminal G label privateTag ut).unaries.map
            (MixedCode.unaryValue (2 + p) (ut + dt) (extendedUnaries U D)
              (mergeColor τ η))).prod := rfl
    rw [h1, h2]
    ring
  unfold templateInteraction templateSignature at *
  change ∑ η : Fin p → C, factor (typedUnaryTemplate G label privateTag occ).code M
    (extendedUnaries U D) (mergeColor τ η) = _
  simp only [hfactor]
  unfold typedGadgetValue
  refine Finset.sum_congr rfl fun η _ => ?_
  have hη := ofTypedColoredFinGraph_factor (twoTerminalFinGraph G) label privateTag ut M
    (extendedUnaries U D) τ η
  change factor (ofTypedColoredFinGraph (twoTerminalFinGraph G) label privateTag ut).code M
    (extendedUnaries U D) (mergeColor τ η) * _ = _
  rw [hη]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [extendedUnaries]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hc (z : Bool ⊕ Fin p) :
        Sum.elim τ η ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)) z) =
          TwoTerminal.extend a b η z := by
      rcases z with (z | z)
      · cases z <;> rfl
      · rfl
    exact congrArg₂ (M (label k)) (hc (G.src k)) (hc (G.dst k))

/-! ### Appending the value of a gadget with unaries -/

/-- Append a typed template with unaries whose displayed matrix agrees with the template on the
permitted endpoint domains. -/
def appendStructuredFiniteQueryOnDomainsU
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (fallback : Fin dt) (t : Template)
    (ht : t.code.Valid bt (ut + dt)) (hb : t.boundary = 2)
    (hp : TwoTerminal.PlanarEdgeGadget (t.edgeGadget hb ht))
    (hnew : ∀ x y, A x y → ∃ tag, TemplateTypingU B T t tag ∧ tag 0 = x ∧ tag 1 = y)
    (N : Matrix C C K)
    (hN : ∀ x y, A x y → ∀ i ∈ D x, ∀ j ∈ D y,
      templateInteraction t M (extendedUnaries U D) i j = N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation (appendOne M N) (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  have he : (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
      totalEvaluation (appendOne M N) (extendedUnaries U D) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
      totalEvaluation
        (appendOne M (templateInteraction t M (extendedUnaries U D)))
        (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    apply totalEvaluation_congr_on_domains basis _ _ U (fun _ => 1)
      D (appendOne B A) T ?_ g.val g.property
    intro l
    refine Fin.addCases (fun l x y h i hi j hj => ?_)
      (fun l x y h i hi j hj => ?_) l
    · simp only [appendOne, Fin.addCases_left]
    · simp only [appendOne, Fin.addCases_right] at h ⊢
      exact (hN x y h i hi j hj).symm
  have r := appendStructuredFiniteQueryU basis M U D B T A fallback t ht hb hp hnew
  rw [← he] at r
  exact r

variable {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
  {oracle : Q → W}

/-- **A two-terminal gadget with unaries may be added to an insertable list (prescribed
domains).** Let `G` be a plane outer-cofacial two-terminal gadget whose edges carry binaries of
the list, whose private vertices have prescribed domains and whose vertices carry unaries of the
list, every edge and every unary being permitted for the domains `x, y` of the terminals allowed
by `A`. If the list has a `DomainProductQuery`, so has the list with a binary `N` that agrees
with the value of the gadget on the permitted domains. -/
def typedAppendWithUnaries (basis : Module.Basis (Fin dimension) ℚ K)
    (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin bt) (privateTag : Fin p → Fin dt)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (hG : TwoTerminal.PlanarEdgeGadget G)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (fallback : Fin dt)
    (hedges : ∀ x y, A x y → ∀ i, B (label i) (TwoTerminal.extend x y privateTag (G.src i))
      (TwoTerminal.extend x y privateTag (G.dst i)))
    (hunaries : ∀ x y, A x y → ∀ o ∈ occ, T o.2 (TwoTerminal.extend x y privateTag o.1))
    (N : Matrix (Fin q) (Fin q) K)
    (hN : ∀ x y, A x y → ∀ i ∈ D x, ∀ j ∈ D y,
      typedGadgetValue G label privateTag occ M U D i j = N i j)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    DomainProductQuery basis (appendOne M N) U (fun _ => 1) D (appendOne B A) T
      qbits wbits oracle :=
  available.comp (appendStructuredFiniteQueryOnDomainsU basis M U D B T A fallback
    (typedUnaryTemplate G label privateTag occ) (typedUnaryTemplate_valid G label privateTag occ)
    rfl (typedUnaryTemplate_planar G label privateTag occ hG)
    (fun x y hxy => ⟨coloredNaturalTag x y privateTag,
      typedUnaryTemplate_typing B T G label privateTag occ x y (hedges x y hxy)
        (hunaries x y hxy), coloredNaturalTag_zero x y privateTag,
      coloredNaturalTag_one x y privateTag⟩)
    N (fun x y hxy i hi j hj => by
      rw [templateInteraction_typedUnaryTemplate]
      exact hN x y hxy i hi j hj))

/-! ### One terminal -/

/-- **The value of a rooted gadget with prescribed domains and unaries**, the root of colour
`a`. -/
def rootedDomainUnaryU (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Unit ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) (a : C) : K :=
  ∑ η : Fin p → C, (∏ j, indicator (R := K) (D (privateTag j)) (η j)) *
    (∏ k, M (label k) (Sum.elim (fun _ => a) η (G.src k)) (Sum.elim (fun _ => a) η (G.dst k))) *
      (occ.map fun o => U o.2 (Sum.elim (fun _ => a) η o.1)).prod

omit [Algebra ℚ K] in
theorem typedGadgetValue_rootedTwoTerminal (G : MultiGraph (Unit ⊕ Fin p) (Fin e))
    (label : Fin e → Fin bt) (privateTag : Fin p → Fin dt) (occ : List ((Unit ⊕ Fin p) × Fin ut))
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C) (x y : C) :
    typedGadgetValue (rootedTwoTerminal G) label privateTag
        (occ.map fun o => (rootVertex p (.inl o.1), o.2)) M U D x y =
      rootedDomainUnaryU G label privateTag occ M U D x := by
  unfold typedGadgetValue rootedDomainUnaryU
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    change M (label k) (TwoTerminal.extend x y η (rootVertex p (.inl (G.src k))))
      (TwoTerminal.extend x y η (rootVertex p (.inl (G.dst k)))) = _
    rw [extend_rootVertex, extend_rootVertex]
  · simp only [List.map_map, Function.comp_def, extend_rootVertex]

set_option backward.isDefEq.respectTransparency false in
/-- **A rooted gadget with unaries may be added to an insertable list (prescribed domains).**
Let `G` be a planar rooted gadget whose edges carry binaries of the list, whose private vertices
have prescribed domains and whose vertices carry unaries of the list, every edge and every unary
being permitted when the root has the domain `tag`. If the list has a `DomainProductQuery`, so
has the list with the unary of the gadget on the domain `tag` (and the binary that reads it at
its first colour). -/
def rootedAppendWithUnaries
    (basis : Module.Basis (Fin dimension) ℚ K)
    (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (occ : List ((Unit ⊕ Fin p) × Fin ut)) (hG : G.Planar)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop) (tag : Fin dt)
    [Nonempty (D tag)]
    (edges : ∀ k, B (label k) (Sum.elim (fun _ => tag) privateTag (G.src k))
      (Sum.elim (fun _ => tag) privateTag (G.dst k)))
    (unaries : ∀ o ∈ occ, T o.2 (Sum.elim (fun _ => tag) privateTag o.1))
    (available : DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    let unary := rootedDomainUnaryU G label privateTag occ M U D
    DomainProductQuery basis
      (appendOne M (fun x _ => unary x)) (appendOne U unary) (fun _ => 1) D
      (appendOne B (fun x y => x = tag ∧ y = tag)) (appendOne T (· = tag)) qbits wbits oracle := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let unary := rootedDomainUnaryU G label privateTag occ M U D
  let N : Matrix (Fin q) (Fin q) K := fun x _ => unary x
  let A (x y : Fin dt) := x = tag ∧ y = tag
  let M₁ := appendOne M N
  let B₁ := appendOne B A
  let last := Fin.last bt
  have source : DomainProductQuery basis M₁ U (fun _ => 1) D B₁ T qbits wbits oracle :=
    typedAppendWithUnaries basis (rootedTwoTerminal G) label privateTag
      (occ.map fun o => (rootVertex p (.inl o.1), o.2)) (rootedTwoTerminal_planar G hG)
      M U D B T A tag (by
        intro x y placed k
        rcases placed with ⟨rfl, rfl⟩
        simpa only [rootedTwoTerminal, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply,
          addIsolatedVertex, extend_rootVertex] using edges k)
      (by
        intro x y placed o ho
        rcases placed with ⟨rfl, rfl⟩
        obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        simpa only [extend_rootVertex] using unaries o' ho')
      N (fun _ _ _ x _ y _ => typedGadgetValue_rootedTwoTerminal G label privateTag occ M U D x y)
      available
  have placed : B₁ last tag tag := by simp [B₁, last, A, appendOne_aux]
  let m := (Fintype.card (D tag) : K)
  have nonzero : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have table (x : Fin q) : unaryTable M₁ D last tag x = m * unary x := by
    rw [unaryTable_eq_domain_sum]
    simp [M₁, last, N, m, appendOne_aux, nsmul_eq_mul]
  have products : HasProductMaps (unaryTable M₁ D last tag) unary := by
    apply hasProductMaps_of_compatible
    intro xs ys sameLength _ _ collision
    have read (word : List (Fin q)) : (word.map (unaryTable M₁ D last tag)).prod =
        m ^ word.length * (word.map unary).prod := by
      have words : word.map (unaryTable M₁ D last tag) = word.map (fun x => m * unary x) :=
        List.map_congr_left (fun x _ => table x)
      rw [words, List.prod_map_mul]
      simp
    rw [read, read, sameLength] at collision
    exact mul_left_cancel₀ (pow_ne_zero _ nonzero) collision
  exact source.comp (replacementStructuredFiniteQuery basis M₁ U D B₁ T last tag tag placed
    unary (fun x zero => (mul_eq_zero.mp ((table x).symm.trans zero)).resolve_left nonzero) products)

end SymPlGH.Paper.TypedUnaries
