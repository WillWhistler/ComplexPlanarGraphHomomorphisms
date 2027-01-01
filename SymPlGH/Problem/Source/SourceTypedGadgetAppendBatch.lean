/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedGadgetAppend.lean`,
`TypedGadgetAppendTransport.lean`, `TypedGadgetAppendColoredReduction.lean`,
and `TypedContextualGadgetReduction.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedGadgetBatch
public import SymPlGH.Problem.Source.SourceTypedAppendRealizationBatch
public import SymPlGH.Problem.Source.SourceDomainAliasBatch
public import PlanarHom.TypedGadgetAppend
public import PlanarHom.TypedBipartiteSpectralTransport
public import PlanarHom.TypedGadgetAppendColoredReduction
public import PlanarHom.TypedContextualGadgetReduction

/-! Costed typed APPEND from indexed templates through canonical real-language
field presentation. Old companion labels and endpoint policies are retained. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedGadgetAppend
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork
open PlanarHom.EdgeSubstitution
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteSpectral
open SymPlGH.Reduction.Exact
variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension bt ut dt a : ℕ}

/-- Indexed finite template substitution with one exact query batch. -/
def indexedFamilyStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ts : Fin a → Template)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (BT : Fin a → Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (ht : ∀ l, (ts l).code.Valid bt (ut + dt))
    (hb : ∀ l, (ts l).boundary = 2)
    (hp : ∀ l, TwoTerminal.PlanarEdgeGadget
      ((ts l).edgeGadget (hb l) (ht l)))
    (hfamily : ∀ l x y, BT l x y → ∃ tag,
      TemplateTyping (ut:=ut) B (ts l) tag ∧ tag 0 = x ∧ tag 1 = y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation (fun l => templateInteraction (ts l) M (extendedUnaries U D))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let xs := List.ofFn ts
  let cast : Fin a ≃ Fin xs.length := (finCongr (by simp [xs])).symm
  let BX := BT ∘ cast.symm
  have hget (l : Fin xs.length) : xs.get l = ts (cast.symm l) := by
    simp only [xs, List.get_eq_getElem, List.getElem_ofFn]
    congr 1
  have hx : ∀ t ∈ xs, t.code.Valid bt (ut + dt) := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact ht l
  have hxb : ∀ t ∈ xs, t.boundary = 2 := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact hb l
  have hxp : ∀ t (h : t ∈ xs), TwoTerminal.PlanarEdgeGadget
      (t.edgeGadget (hxb t h) (hx t h)) := by
    intro t hm
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hm
    exact hp l
  have hxf : FamilyTyping (ut:=ut) xs B BX := by
    intro l x y h
    rw [hget]
    exact hfamily (cast.symm l) x y h
  have hv : interactions xs M (extendedUnaries U D) ∘ cast =
      fun l => templateInteraction (ts l) M (extendedUnaries U D) := by
    funext l i j
    change templateInteraction (xs.get (cast l)) M (extendedUnaries U D) i j = _
    rw [hget, Equiv.symm_apply_apply]
  have relabel := domainBinaryRelabelStructuredFiniteQuery basis cast
    (interactions xs M (extendedUnaries U D)) U (fun _ => 1)
    D BT BX T (by
      intro l x y h
      simpa only [BX, Function.comp_apply, Equiv.symm_apply_apply] using h)
  rw [hv] at relabel
  exact (familyStructuredFiniteQuery basis xs M U D B T BX fallback
    hx hxb hxp hxf).comp relabel


/-- A prescribed-domain evaluation depends only on entries at
permitted endpoint colours. -/
theorem totalEvaluation_congr_on_domains
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M N : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (hMN : ∀ l x y, B l x y → ∀ i ∈ D x, ∀ j ∈ D y,
      M l i j = N l i j)
    (g : MixedCode)
    (hg : EncodedGraph B T g) :
    totalEvaluation M (extendedUnaries U D) w g =
      totalEvaluation N (extendedUnaries U D) w g := by
  have hv := (hg.planarValid B T).1
  have hraw := domain_value_congr basis M N U w D B T hMN
    (encoding.encode g) hg
  simp only [domainEvaluationProblem, evaluationValue_encode basis M
    (extendedUnaries U D) w g hv,
    evaluationValue_encode basis N (extendedUnaries U D) w g hv] at hraw
  have he := (numberFieldEncoding basis).injective hraw
  simpa only [totalEvaluation_valid M (extendedUnaries U D) w g hv,
    totalEvaluation_valid N (extendedUnaries U D) w g hv] using he

/-- Append one typed planar edge gadget while retaining every original
binary and unary label. Identity templates carry old occurrences. -/
def appendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (t : Template)
    (ht : t.code.Valid bt (ut + dt))
    (hb : t.boundary = 2)
    (hp : TwoTerminal.PlanarEdgeGadget (t.edgeGadget hb ht))
    (hnew : ∀ x y, A x y → ∃ tag,
      TemplateTyping (ut:=ut) B t tag ∧ tag 0 = x ∧ tag 1 = y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation
          (appendOne M (templateInteraction t M (extendedUnaries U D)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let ts : Fin (bt + 1) → Template := appendOne identityTemplate t
  have hvalid : ∀ l, (ts l).code.Valid bt (ut + dt) := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa only [ts, appendOne, Fin.addCases_left, identityTemplate] using
        (ofColoredTwoTerminal_valid (ut:=ut+dt) singleFinEdge (fun _ => l))
    · simpa only [ts, appendOne, Fin.addCases_right] using ht
  have hboundary : ∀ l, (ts l).boundary = 2 := by
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [ts, appendOne, Fin.addCases_left,
        identityTemplate, ofColoredTwoTerminal_boundary]
    · simpa only [ts, appendOne, Fin.addCases_right] using hb
  have hplanar : ∀ l, TwoTerminal.PlanarEdgeGadget
      ((ts l).edgeGadget (hboundary l) (hvalid l)) := by
    have transfer (s z : Template)
        (hs : s.code.Valid bt (ut + dt))
        (hz : z.code.Valid bt (ut + dt))
        (bs : s.boundary = 2) (bz : z.boundary = 2)
        (he : s = z)
        (h : TwoTerminal.PlanarEdgeGadget (z.edgeGadget bz hz)) :
        TwoTerminal.PlanarEdgeGadget (s.edgeGadget bs hs) := by
      subst z
      exact h
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · exact transfer _ _ _
        (ofColoredTwoTerminal_valid singleFinEdge (fun _ => l))
        _ rfl
        (by simp only [ts, appendOne, Fin.addCases_left, identityTemplate])
        (ofColoredTwoTerminal_planar singleFinEdge
          (fun _ => l) singleFinEdge_planar)
    · exact transfer _ _ _ ht _ hb
        (by simp only [ts, appendOne, Fin.addCases_right]) hp
  have hfamily : ∀ l x y, appendOne B A l x y →
      ∃ tag, TemplateTyping (ut:=ut) B (ts l) tag ∧
        tag 0 = x ∧ tag 1 = y := by
    intro l
    refine Fin.addCases (fun l x y h => ?_) (fun l x y h => ?_) l
    · simp only [appendOne, Fin.addCases_left] at h
      simpa only [ts, appendOne, Fin.addCases_left, identityTemplate] using
        (identityTemplate_typed (ut:=ut) B l x y h)
    · simp only [appendOne, Fin.addCases_right] at h
      simpa only [ts, appendOne, Fin.addCases_right] using hnew x y h
  have he : (fun l => templateInteraction (ts l) M (extendedUnaries U D)) =
      appendOne M (templateInteraction t M (extendedUnaries U D)) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa only [ts, appendOne, Fin.addCases_left, identityTemplate] using
        (identityTemplate_signature l M (extendedUnaries U D))
    · simp only [ts, appendOne, Fin.addCases_right]
  have r := indexedFamilyStructuredFiniteQuery basis ts M U D B T
    (appendOne B A) fallback hvalid hboundary hplanar hfamily
  rw [he] at r
  exact r


/-- Append a typed template whose displayed matrix agrees with the literal
gadget signature at every permitted endpoint. -/
def appendStructuredFiniteQueryOnDomains
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (t : Template)
    (ht : t.code.Valid bt (ut + dt))
    (hb : t.boundary = 2)
    (hp : TwoTerminal.PlanarEdgeGadget (t.edgeGadget hb ht))
    (hnew : ∀ x y, A x y → ∃ tag,
      TemplateTyping (ut:=ut) B t tag ∧ tag 0 = x ∧ tag 1 = y)
    (N : Matrix C C K)
    (hN : ∀ x y, A x y → ∀ i ∈ D x, ∀ j ∈ D y,
      templateInteraction t M (extendedUnaries U D) i j = N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation (appendOne M N)
          (extendedUnaries U D) (fun _ => 1) g.val)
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
  have r := appendStructuredFiniteQuery basis M U D B T A fallback
    t ht hb hp hnew
  rw [← he] at r
  exact r


/-- A typed coloured two-terminal gadget can be appended using only the
entries it realizes on the permitted endpoint domains. -/
def coloredAppendStructuredFiniteQuery_on_domains
    {p e : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt)
    (hG : TwoTerminal.PlanarEdgeGadget G)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (hedges : ∀ x y, A x y → ∀ i,
      B (label i)
        (TwoTerminal.extend x y privateTag (G.src i))
        (TwoTerminal.extend x y privateTag (G.dst i)))
    (N : Matrix C C K)
    (hN : ∀ x y, A x y → ∀ i ∈ D x, ∀ j ∈ D y,
      coloredDomainInteraction G label privateTag M D i j = N i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation (appendOne M N)
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  apply appendStructuredFiniteQueryOnDomains basis M U D B T A fallback
    (ofTypedColoredTwoTerminal G label privateTag ut)
    (ofTypedColoredTwoTerminal_valid G label privateTag ut) rfl
    (ofTypedColoredTwoTerminal_planar G label privateTag ut hG)
    (ofTypedColoredTwoTerminal_typing_exists B A G label privateTag ut hedges)
    N
  rw [templateInteraction_typedColored]
  exact hN

end PlanarHom.TypedGadgetAppend

namespace PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open SymPlGH.Reduction.Exact
variable {q dt bt ut p e : ℕ}

/-- Canonical real-language append from a typed coloured planar gadget.
Its new matrix need agree with the gadget only at permitted endpoints. -/
def coloredAppendRealizationStructuredFiniteQuery
    (L : RealLanguage q bt ut)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt)
    (hG : TwoTerminal.PlanarEdgeGadget G)
    (NB : Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (hedges : ∀ a b, NB a b → ∀ k,
      B (label k)
        (TwoTerminal.extend a b privateTag (G.src k))
        (TwoTerminal.extend a b privateTag (G.dst k)))
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (NK : Matrix (Fin q) (Fin q) L.field)
    (hNK : ∀ i j, (NK i j : ℝ) = N i j)
    (hdomains : ∀ a b, NB a b → ∀ i ∈ D a, ∀ j ∈ D b,
      coloredDomainInteraction G label privateTag L.matricesK D i j = NK i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B NB) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding (L.appendBinary N hN).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B NB) T g} =>
        totalEvaluation (L.appendBinary N hN).matricesK
          (extendedUnaries (L.appendBinary N hN).unariesK D)
          (L.appendBinary N hN).weightsK g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation L.matricesK (extendedUnaries L.unariesK D)
          L.weightsK g.val) := by
  have hw : L.weightsK = fun _ => 1 := by
    funext i
    exact Subtype.ext (hunit i)
  have present := L.typedAppendBinaryRealizationStructuredFiniteQuery
    D B T NB N hN L.field L.basis
    L.matricesK L.unariesK L.weightsK NK
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hNK
  have operation := coloredAppendStructuredFiniteQuery_on_domains
    L.basis G label privateTag hG L.matricesK L.unariesK
    D B T NB fallback hedges NK hdomains
  rw [hw] at present
  simpa only [hw] using operation.comp present

end PlanarHom.TypedBipartiteContext
