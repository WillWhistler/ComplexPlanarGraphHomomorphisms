module

public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import PlanarHom.EdgeSubstitutionReduction
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.ColoredGadgetReindex

/-!
# Parallel products of labels in a binary palette with access

Replacing every occurrence of a new label by two parallel edges with the
labels `i` and `j` (a fixed edge-template substitution) evaluates the
entrywise product `M i ∘ M j`. The substitution keeps planarity and the
undirected charge balance when the new label carries the sum of the two
charges, so a binary palette with access under undirected balance gains
the label `M i ∘ M j` (`binaryPaletteAccessU_parallel`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

/-- Two parallel edges between the terminals. -/
def pairFinEdge : TwoTerminal (Fin 0) (Fin 2) := ⟨fun _ => .inl false, fun _ => .inl true⟩

/-- The two-edge parallel gadget is a planar edge gadget. -/
theorem pairFinEdge_planar : TwoTerminal.PlanarEdgeGadget pairFinEdge := by
  have h := TwoTerminal.reindexInternal_planar (singleFinEdge.parallel singleFinEdge)
    (Equiv.sumEmpty (Fin 0) (Fin 0)) finSumFinEquiv
    (TwoTerminal.PlanarEdgeGadget.parallel singleFinEdge_planar singleFinEdge_planar)
  convert h using 1
  unfold pairFinEdge TwoTerminal.reindexInternal
  congr 1 <;> funext k <;> fin_cases k <;> rfl

variable {b : ℕ}

/-- The template of a label of the extended palette: the old labels by
one edge, the new label by the two parallel edges `i`, `j`. -/
def parallelTemplate (i j : Fin b) (l : Fin (b + 1)) : Template :=
  if h : l.val < b then ofColoredTwoTerminal singleFinEdge (fun _ => (⟨l.val, h⟩ : Fin b))
  else ofColoredTwoTerminal pairFinEdge ![i, j]

/-- The parallel template keeps an old label as a single edge and replaces the new label by two
    parallel edges labelled `i` and `j`. -/
theorem parallelTemplate_eq (i j : Fin b) (l : Fin (b + 1)) :
    parallelTemplate i j l = if l.val < b then ⟨2, 0, [(0, 1, l.val)], []⟩
      else ⟨2, 0, [(0, 1, i.val), (0, 1, j.val)], []⟩ := by
  unfold parallelTemplate
  split_ifs with h
  · simp [ofColoredTwoTerminal, ofColoredFinGraph, twoTerminalFinGraph, singleFinEdge]
    exact ⟨rfl, rfl⟩
  · simp [ofColoredTwoTerminal, ofColoredFinGraph, twoTerminalFinGraph, pairFinEdge, List.ofFn_succ]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The extended palette with the parallel product as last label. -/
def parallelProductPalette {C K : Type} [Mul K] (M : Fin b → Matrix C C K) (i j : Fin b) :
    Fin (b + 1) → Matrix C C K :=
  fun l => if h : l.val < b then M ⟨l.val, h⟩ else fun x y => M i x y * M j x y

/-- The extended charges, the last one the sum of the two. -/
def parallelProductCharge (charge : Fin b → ℤ) (i j : Fin b) : Fin (b + 1) → ℤ :=
  fun l => if h : l.val < b then charge ⟨l.val, h⟩ else charge i + charge j

/-- The undirected tally of a template substitution whose templates have
no private vertex and only edges from terminal zero to terminal one is
the tally of the source graph with the template charges. -/
theorem undirectedTally_substitute (ts : List Template) (charge : Fin b → ℤ)
    (srcCharge : Fin ts.length → ℤ)
    (shape : ∀ l : Fin ts.length, (ts.get l).privateCount = 0 ∧ (ts.get l).boundary = 2 ∧
      (∀ e ∈ (ts.get l).edges, e.1 = 0 ∧ e.2.1 = 1) ∧
      ((ts.get l).edges.map (encodedEdgeCharge charge)).sum = srcCharge l)
    (g : MixedCode) (w : ℕ) :
    undirectedTally charge (substitute ts g).edges w = undirectedTally srcCharge g.edges w := by
  have step : ∀ (es : List (ℕ × (ℕ × ℕ))) (g0 : MixedCode),
      undirectedTally charge ((es.map gate).foldl (compileStep ts) g0).edges w =
        undirectedTally charge g0.edges w + undirectedTally srcCharge es w := by
    intro es
    induction es with
    | nil => intro g0; simp [undirectedTally]
    | cons e rest ih =>
      intro g0
      rw [List.map_cons, List.foldl_cons, ih]
      have tail : undirectedTally srcCharge (e :: rest) w =
          ((if e.1 = w then encodedEdgeCharge srcCharge e else 0) +
            (if e.2.1 = w then encodedEdgeCharge srcCharge e else 0)) +
          undirectedTally srcCharge rest w := by
        simp [undirectedTally]
      rw [tail]
      unfold compileStep attachTemplate
      rw [undirectedTally_append]
      have contrib : undirectedTally charge ((gateTemplate ts (gate e)).edges.map
          (remapEdge (gateTemplate ts (gate e)) g0.vertices (gate e).2)) w =
          (if e.1 = w then encodedEdgeCharge srcCharge e else 0) +
            (if e.2.1 = w then encodedEdgeCharge srcCharge e else 0) := by
        unfold gateTemplate gate encodedEdgeCharge
        by_cases hl : e.2.2 < ts.length
        · simp only [List.getD_eq_getElem _ _ hl, dite_eq_left hl]
          obtain ⟨_, hb, hedges, hsum⟩ := shape ⟨e.2.2, hl⟩
          have get : ts[e.2.2] = ts.get ⟨e.2.2, hl⟩ := rfl
          rw [get]
          unfold undirectedTally
          rw [List.map_map]
          have each : ∀ f ∈ (ts.get ⟨e.2.2, hl⟩).edges,
              ((fun e' => (if e'.1 = w then encodedEdgeCharge charge e' else 0) +
                (if e'.2.1 = w then encodedEdgeCharge charge e' else 0)) ∘
                remapEdge (ts.get ⟨e.2.2, hl⟩) g0.vertices [e.1, e.2.1]) f =
              ((if e.1 = w then 1 else 0) + (if e.2.1 = w then 1 else 0)) *
                encodedEdgeCharge charge f := by
            intro f hf
            obtain ⟨f1, f2⟩ := hedges f hf
            simp only [Function.comp_apply, remapEdge, remapVertex, hb, f1, f2]
            simp only [show (0 : ℕ) < 2 from by norm_num, show (1 : ℕ) < 2 from by norm_num,
              ite_true, List.getD_cons_zero, List.getD_cons_succ]
            have same : encodedEdgeCharge charge (e.1, e.2.1, f.2.2) = encodedEdgeCharge charge f := rfl
            rw [same]
            split_ifs <;> ring
          rw [List.map_congr_left each, List.sum_map_mul_left, hsum]
          split_ifs <;> ring
        · simp only [List.getD_eq_default _ _ (Nat.le_of_not_lt hl), dite_eq_right hl]
          simp [emptyTemplate, undirectedTally]
      rw [contrib]
      ring
  unfold substitute compile network
  rw [step]
  simp [undirectedTally]

section Access

variable {C : Type} [Fintype C]

private theorem totalEvaluation_cast {K : Type} [CommSemiring K] {n n' : ℕ} (h : n = n')
    (M₁ : Fin n → Matrix C C K) (M₂ : Fin n' → Matrix C C K) (read : ∀ l, M₁ l = M₂ (finCongr h l)) :
    totalEvaluation M₁ (fun l : Fin 0 => l.elim0) (fun _ => 1) =
      totalEvaluation M₂ (fun l : Fin 0 => l.elim0) (fun _ => 1) := by
  subst h
  have : M₁ = M₂ := funext read
  rw [this]

private theorem encodedEdgeCharge_cast {n n' : ℕ} (h : n = n') (c : Fin n' → ℤ) (e : ℕ × (ℕ × ℕ)) :
    encodedEdgeCharge (c ∘ finCongr h) e = encodedEdgeCharge c e := by
  subst h
  rfl

/-- **Parallel closure** (gadget substitution by two parallel edges):
a binary palette with access under undirected balance gains the
entrywise product `M i ∘ M j` as a label whose charge is the sum of the
two charges. -/
theorem binaryPaletteAccessU_parallel {h : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (access : BinaryPaletteAccessU host F M charge) (i j : Fin b) :
    BinaryPaletteAccessU host F (parallelProductPalette M i j) (parallelProductCharge charge i j) := by
  obtain ⟨query⟩ := access
  let ts := List.ofFn (parallelTemplate i j)
  have hlen : ts.length = b + 1 := List.length_ofFn
  have get (l : Fin ts.length) : ts.get l = parallelTemplate i j (finCongr hlen l) := by
    change (List.ofFn (parallelTemplate i j)).get l = _
    rw [List.get_ofFn]
    rfl
  have mem (t : Template) (ht : t ∈ ts) : ∃ l, t = parallelTemplate i j l := by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨l, rfl⟩
  have valid (t : Template) (ht : t ∈ ts) : t.code.Valid b 0 := by
    obtain ⟨l, rfl⟩ := mem t ht
    unfold parallelTemplate
    split_ifs
    · exact ofColoredTwoTerminal_valid _ _
    · exact ofColoredTwoTerminal_valid _ _
  have boundary (t : Template) (ht : t ∈ ts) : t.boundary = 2 := by
    obtain ⟨l, rfl⟩ := mem t ht
    unfold parallelTemplate
    split_ifs <;> rfl
  have planar (t : Template) (ht : t ∈ ts) :
      TwoTerminal.PlanarEdgeGadget (t.edgeGadget (boundary t ht) (valid t ht)) := by
    obtain ⟨l, rfl⟩ := mem t ht
    have ofEq (t' : Template) (equal : t' = parallelTemplate i j l) (w : t'.boundary = 2)
        (v : t'.code.Valid b 0) (p : TwoTerminal.PlanarEdgeGadget (t'.edgeGadget w v)) :
        TwoTerminal.PlanarEdgeGadget ((parallelTemplate i j l).edgeGadget
          (boundary _ ht) (valid _ ht)) := by
      subst t'
      exact p
    by_cases hl : l.val < b
    · exact ofEq _ (by simp [parallelTemplate, hl]) rfl _
        (ofColoredTwoTerminal_planar (ut := 0) singleFinEdge (fun _ => (⟨l.val, hl⟩ : Fin b))
          singleFinEdge_planar)
    · exact ofEq _ (by simp [parallelTemplate, hl]) rfl _
        (ofColoredTwoTerminal_planar (ut := 0) pairFinEdge ![i, j] pairFinEdge_planar)
  let srcCharge : Fin ts.length → ℤ := parallelProductCharge charge i j ∘ finCongr hlen
  have shape (l : Fin ts.length) : (ts.get l).privateCount = 0 ∧ (ts.get l).boundary = 2 ∧
      (∀ e ∈ (ts.get l).edges, e.1 = 0 ∧ e.2.1 = 1) ∧
      ((ts.get l).edges.map (encodedEdgeCharge charge)).sum = srcCharge l := by
    rw [get, parallelTemplate_eq]
    by_cases hl : l.val < b
    · have hl' : (finCongr hlen l).val < b := hl
      simp only [hl', ite_true]
      refine ⟨by simp, by simp, by simp, ?_⟩
      simp [srcCharge, parallelProductCharge, encodedEdgeCharge, hl]
    · have hl' : ¬ (finCongr hlen l).val < b := hl
      simp only [hl', ite_false]
      refine ⟨by simp, by simp, by simp, ?_⟩
      simp [srcCharge, parallelProductCharge, encodedEdgeCharge, hl, i.isLt, j.isLt]
  have interact (l : Fin ts.length) :
      interactions ts M (Fin.elim0 : Fin 0 → C → F.K) l = parallelProductPalette M i j (finCongr hlen l) := by
    unfold interactions
    rw [get]
    by_cases hl : (finCongr hlen l).val < b
    · simp only [parallelTemplate, parallelProductPalette, hl, ↓reduceDIte]
      rw [templateInteraction_colored]
      exact singleFinEdge_signature _ _
    · simp only [parallelTemplate, parallelProductPalette, hl, ↓reduceDIte]
      rw [templateInteraction_colored]
      funext x y
      simp [TwoTerminal.coloredSignature, pairFinEdge, TwoTerminal.extend, Fin.prod_univ_two]
  let field := numberFieldEncoding F.planarHomBasis
  have reduce : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (UndirectedPlaneValid (parallelProductCharge charge i j)))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (UndirectedPlaneValid charge))
      field.toFinEncoding field.toFinEncoding
      (fun g : {g // UndirectedPlaneValid (parallelProductCharge charge i j) g} =>
        totalEvaluation (parallelProductPalette M i j) (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g // UndirectedPlaneValid charge g} =>
        totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) := by
    apply sourceCertifiedBatchFiniteQuery encoding encoding field field
      (UndirectedPlaneValid (parallelProductCharge charge i j)) (UndirectedPlaneValid charge)
      (totalEvaluation (parallelProductPalette M i j) (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1))
      (fun g => [substitute ts g]) (fun _ answers => answers.sum)
      ((fp_substitute ts).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
      ((PlanarHom.Complexity.PairProjectionMachines.fp_snd encoding field.list).comp
        (PlanarHom.MaterializedFieldListMachines.fp_sum F.planarHomBasis))
    · intro g hg q hq
      obtain rfl := List.mem_singleton.mp hq
      have hg' : g.PlanarValid ts.length 0 := by rw [hlen]; exact hg.1
      refine ⟨substitute_planarValid ts valid boundary planar g hg', fun w => ?_⟩
      rw [undirectedTally_substitute ts charge srcCharge shape g w]
      have read := hg.2 w
      unfold undirectedTally at read ⊢
      simp only [srcCharge, encodedEdgeCharge_cast hlen] at *
      exact read
    · intro g hg
      have hg' : g.Valid ts.length 0 := by rw [hlen]; exact hg.1.1
      simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
      rw [totalEvaluation_valid _ _ _ _ (substitute_valid ts valid boundary g hg')]
      rw [evaluate_substitute ts valid boundary g hg' M Fin.elim0]
      rw [← totalEvaluation_valid _ _ _ _ hg']
      have e := totalEvaluation_cast hlen (interactions ts M (Fin.elim0 : Fin 0 → C → F.K))
        (parallelProductPalette M i j) interact
      have elim : (Fin.elim0 : Fin 0 → C → F.K) = fun l : Fin 0 => l.elim0 := funext fun l => l.elim0
      rw [← elim] at e ⊢
      exact congrFun e g
  exact ⟨query.comp reduce⟩

end Access

end SymPlGH.Hardness.Ordinary
