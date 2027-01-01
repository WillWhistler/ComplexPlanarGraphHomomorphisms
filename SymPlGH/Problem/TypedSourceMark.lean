module

public import SymPlGH.Problem.TypedIncidenceFiniteQuery
public import PlanarHom.RuntimePolynomialEvaluationMachines

/-!
# Ordered source-end marking in a typed language

Each selected edge is relabelled and writes a fixed number of
ordinary unary marks at its first endpoint. The tags and the
plane incidence graph are preserved, including loops and repeated
edges. The edge policy specifies where those marks are legal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedSourceMark

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.EndpointUnaryDecoration (Edge rewriteEdge rewriteEdge_bound fp_rewriteEdge
  product_flatMap)
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives
open SymPlGH.TypedIncidence (ordinaryMarks domainCode)
open SymPlGH.Reduction.Exact

variable {b u dt : ℕ}

abbrev sourceMarks (selected mark copies : ℕ) (e : Edge) : List (ℕ × ℕ) :=
  if e.2.2 = selected then List.replicate copies (e.1, mark) else []

abbrev rawQuery_typedSourceMark (selected old mark copies : ℕ) (g : MixedCode) : MixedCode :=
  ⟨g.vertices, g.edges.map (rewriteEdge selected old),
    g.unaries ++ g.edges.flatMap (sourceMarks selected mark copies)⟩

def query_typedSourceMark (selected old u mark copies : ℕ) (g : MixedCode) : MixedCode :=
  let data := rawQuery_typedSourceMark selected old mark copies { g with unaries := ordinaryMarks u g }
  { data with unaries := data.unaries ++ (domainCode u g).unaries }

theorem fp_query_typedSourceMark (selected old u mark copies : ℕ) :
    FP encoding encoding (query_typedSourceMark selected old u mark copies) := by
  let N := BitEncoding.nat
  let E := EndpointUnaryDecoration.edgeEncoding
  let U := EndpointUnaryDecoration.unaryEncoding
  have hl := (fp_snd N (N.prod N)).comp (fp_snd N N)
  have hs := fp_fst N (N.prod N)
  have ordinaryPred := ((fp_snd N N).pair (fp_const U N u)).comp BinaryArithmetic.fp_comparison
  have negate : FP BitEncoding.bool BitEncoding.bool (!·) :=
    ((fp_id BitEncoding.bool).pair (fp_const BitEncoding.bool BitEncoding.bool false)).comp
      (fp_bool_gate (fun p => !p.1))
  have domainPred : FP U BitEncoding.bool (fun m => decide (u ≤ m.2)) :=
    (ordinaryPred.comp negate).congr (fun m => by
      change (!decide (m.2 < u)) = decide (u ≤ m.2)
      by_cases h : m.2 < u
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_gt h])
  have ordinary := fp_unaries.comp (ListFilterMachines.fp_filter U _ ordinaryPred)
  have domains := fp_unaries.comp (ListFilterMachines.fp_filter U _ domainPred)
  have selectedTest := (hl.pair (fp_const E N selected)).comp NatListSumMachines.fp_equal
  have markPair := hs.pair (fp_const E N mark)
  have repeated := ((fp_const E BitEncoding.unaryNat copies).pair markPair).comp
    (RuntimePolynomialEvaluationMachines.fp_replicate U)
  have one : FP E U.list (sourceMarks selected mark copies) :=
    selectedTest.ite repeated (fp_const E U.list [])
  have more := (fp_edges.comp (ListMapMachines.fp_map E U.list _ one)).comp
    (ListFlattenMachines.fp_flatten U)
  have withMarks := (ordinary.pair more).comp (ListMutationMachines.fp_append U)
  have unaries := (withMarks.pair domains).comp (ListMutationMachines.fp_append U)
  have edges := fp_edges.comp
    (ListMapMachines.fp_map E E _ (fp_rewriteEdge selected old))
  exact (fp_vertices.pair (edges.pair unaries)).transportOutput (fun _ => rfl)

private theorem query_withDomains (old : Fin b) (mark : Fin u) (copies : ℕ)
    (g : MixedCode) (hg : g.Valid (b + 1) u) (δ : Fin g.vertices → Fin dt) :
    query_typedSourceMark b old.val u mark.val copies (withDomains (unaryTypes := u) g δ) =
      withDomains (unaryTypes := u) (rawQuery_typedSourceMark b old.val mark.val copies g) δ := by
  have ordinary : (g.unaries.filter fun m => decide (m.2 < u)) = g.unaries :=
    List.filter_eq_self.mpr (fun m hm => decide_eq_true (hg.2 m hm).2)
  have ordinaryDomain : ((domainOccurrences (unaryTypes := u) g δ).filter
      fun m => decide (m.2 < u)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    simp [show ¬u + (δ v).val < u by omega]
  have reservedOrdinary : (g.unaries.filter fun m => decide (u ≤ m.2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    simp [Nat.not_le.mpr (hg.2 m hm).2]
  have reserved : ((domainOccurrences (unaryTypes := u) g δ).filter
      fun m => decide (u ≤ m.2)) = domainOccurrences (unaryTypes := u) g δ :=
    List.filter_eq_self.mpr (fun m hm => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
      exact decide_eq_true (Nat.le_add_right _ _))
  simp only [query_typedSourceMark, rawQuery_typedSourceMark, ordinaryMarks, domainCode, withDomains,
    List.filter_append, ordinary, ordinaryDomain, reservedOrdinary, reserved,
    List.append_nil, List.nil_append]
  rfl

private theorem rawQuery_valid (old : Fin b) (mark : Fin u) (copies : ℕ)
    (g : MixedCode) (hg : g.Valid (b + 1) u) :
    (rawQuery_typedSourceMark b old.val mark.val copies g).Valid b u := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact rewriteEdge_bound old g hg f hf
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hg.2 m hm
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
      unfold sourceMarks at hm
      split at hm
      · obtain rfl := (List.mem_replicate.mp hm).2
        exact ⟨(hg.1 e he).1, mark.isLt⟩
      · simp at hm

private theorem rawQuery_typed
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (old : Fin b) (mark : Fin u) (copies : ℕ)
    (placed : ∀ x y, A x y → B old x y ∧ T mark x)
    (g : MixedCode) (hg : g.Valid (b + 1) u) (δ : Fin g.vertices → Fin dt)
    (typed : Typed (appendOne B A) T g hg δ) :
    Typed B T (rawQuery_typedSourceMark b old.val mark.val copies g)
      (rawQuery_valid old mark copies g hg) δ := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have allowed := typed.1 f hf
    have hv := hg.1 f hf
    have hr := rewriteEdge_bound old g hg f hf
    by_cases hl : f.2.2 = b
    · have last : (⟨f.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.last b := Fin.ext hl
      rw [last, appendOne_aux] at allowed
      have label : (⟨(rewriteEdge b old.val f).2.2, hr.2.2⟩ : Fin b) = old :=
        Fin.ext (by simp [rewriteEdge, hl])
      change B ⟨(rewriteEdge b old.val f).2.2, hr.2.2⟩ _ _
      rw [label]
      exact (placed _ _ allowed).1
    · have hlt : f.2.2 < b := by omega
      have first : (⟨f.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.castAdd 1 ⟨f.2.2, hlt⟩ := rfl
      rw [first, appendOne_old] at allowed
      have label : (⟨(rewriteEdge b old.val f).2.2, hr.2.2⟩ : Fin b) = ⟨f.2.2, hlt⟩ :=
        Fin.ext (by simp [rewriteEdge, hl])
      change B ⟨(rewriteEdge b old.val f).2.2, hr.2.2⟩ _ _
      rwa [label]
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact typed.2 m hm
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hm
      unfold sourceMarks at hm
      split at hm
      · rename_i selected
        obtain rfl := (List.mem_replicate.mp hm).2
        have allowed := typed.1 e he
        have last : (⟨e.2.2, (hg.1 e he).2.2⟩ : Fin (b + 1)) = Fin.last b := Fin.ext selected
        rw [last, appendOne_aux] at allowed
        exact (placed _ _ allowed).2
      · simp at hm

theorem query_encodedGraph_typedSourceMark
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (old : Fin b) (mark : Fin u) (copies : ℕ)
    (placed : ∀ x y, A x y → B old x y ∧ T mark x)
    (g : MixedCode) (hg : EncodedGraph (appendOne B A) T g) :
    EncodedGraph B T (query_typedSourceMark b old.val u mark.val copies g) := by
  obtain ⟨raw, hv, δ, ht, hp, he⟩ := hg
  rw [encoding.decode_encode] at he
  obtain rfl := Option.some.inj he
  rw [query_withDomains old mark copies raw hv δ]
  apply encodedInput_encode_withDomains (rawQuery_typed B T A old mark copies placed raw hv δ ht)
  simpa [MixedCode.underlying, rawQuery_typedSourceMark, List.map_map, Function.comp_def, rewriteEdge] using hp

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension : ℕ}

/-- Multiply the selected binary by a fixed power of a paid unary
at its ordered source. -/
def sourcePower (M : Matrix C C K) (v : C → K) (k : ℕ) : Matrix C C K :=
  fun x y => M x y * v x ^ k

omit [Fintype C] [Algebra ℚ K] in
private theorem edge_value
    (old : Fin b) (mark : Fin u) (copies : ℕ) (g : MixedCode) (hg : g.Valid (b + 1) u)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (σ : Fin g.vertices → C) (e : Edge) (he : e ∈ g.edges) :
    binaryValue g.vertices (b + 1) (appendOne M (sourcePower (M old) (U mark) copies)) σ e =
      binaryValue g.vertices b M σ (rewriteEdge b old.val e) *
        ((sourceMarks b mark.val copies e).map (unaryValue g.vertices u U σ)).prod := by
  have hv := hg.1 e he
  have hr := rewriteEdge_bound old g hg e he
  rw [binaryValue, dite_eq_left hv, binaryValue, dite_eq_left hr]
  by_cases hl : e.2.2 = b
  · have last : (⟨e.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.last b := Fin.ext hl
    have label : (⟨(rewriteEdge b old.val e).2.2, hr.2.2⟩ : Fin b) = old :=
      Fin.ext (by simp [rewriteEdge, hl])
    rw [last, appendOne_aux, label]
    have hmark : e.1 < g.vertices ∧ mark.val < u := ⟨hv.1, mark.isLt⟩
    simp [sourceMarks, hl, List.map_replicate, List.prod_replicate, unaryValue, hmark,
      rewriteEdge, sourcePower]
  · have hlt : e.2.2 < b := by omega
    have first : (⟨e.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.castAdd 1 ⟨e.2.2, hlt⟩ := rfl
    have label : (⟨(rewriteEdge b old.val e).2.2, hr.2.2⟩ : Fin b) = ⟨e.2.2, hlt⟩ :=
      Fin.ext (by simp [rewriteEdge, hl])
    rw [first, appendOne_old, label]
    simp [sourceMarks, rewriteEdge, hl]

omit [Algebra ℚ K] in
theorem query_value_typedSourceMark
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C) (w : C → K)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (old : Fin b) (mark : Fin u) (copies : ℕ)
    (g : MixedCode) (hg : EncodedGraph (appendOne B A) T g) :
    totalEvaluation M (extendedUnaries U D) w (query_typedSourceMark b old.val u mark.val copies g) =
      totalEvaluation (appendOne M (sourcePower (M old) (U mark) copies))
        (extendedUnaries U D) w g := by
  classical
  obtain ⟨raw, hv, δ, _, _, he⟩ := hg
  rw [encoding.decode_encode] at he
  obtain rfl := Option.some.inj he
  rw [query_withDomains old mark copies raw hv δ]
  rw [totalEvaluation_valid M (extendedUnaries U D) w _
        (withDomains_valid _ (rawQuery_valid old mark copies raw hv) δ),
    totalEvaluation_valid _ _ _ _ (withDomains_valid raw hv δ),
    evaluate_withDomains _ (rawQuery_valid old mark copies raw hv),
    evaluate_withDomains raw hv]
  unfold evaluateRestricted
  apply Finset.sum_congr rfl
  intro σ _
  change Fin raw.vertices → C at σ
  by_cases h : Allowed D δ σ
  · simp only [rawQuery_typedSourceMark, ite_eq_left h, List.map_map, List.map_append,
      List.prod_append, product_flatMap]
    have products :
        (raw.edges.map (binaryValue raw.vertices (b + 1)
          (appendOne M (sourcePower (M old) (U mark) copies)) σ)).prod =
        (raw.edges.map (fun e => binaryValue raw.vertices b M σ (rewriteEdge b old.val e))).prod *
          (raw.edges.map (fun e => ((sourceMarks b mark.val copies e).map
            (unaryValue raw.vertices u U σ)).prod)).prod := by
      rw [← List.prod_map_mul]
      apply congrArg List.prod
      apply List.map_congr_left
      exact fun e he => edge_value old mark copies raw hv M U σ e he
    rw [products]
    simp only [Function.comp_def]
    ring
  · simp only [rawQuery_typedSourceMark, ite_eq_right h]

/-- Append a marked binary label by a single typed planar query.
Every selected incidence admits the old binary and the indicated
unary on its source domain. -/
def appendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C) (w : C → K)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (A : Fin dt → Fin dt → Prop) (old : Fin b) (mark : Fin u) (copies : ℕ)
    (placed : ∀ x y, A x y → B old x y ∧ T mark x) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B A) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B A) T g} =>
        totalEvaluation (appendOne M (sourcePower (M old) (U mark) copies))
          (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph (appendOne B A) T) (EncodedGraph B T)
    (totalEvaluation (appendOne M (sourcePower (M old) (U mark) copies)) (extendedUnaries U D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (fun g => [query_typedSourceMark b old.val u mark.val copies g]) (fun _ answers => answers.sum)
  · exact ((fp_query_typedSourceMark b old.val u mark.val copies).pair (fp_const encoding encoding.list [])).comp
      (ListMutationMachines.fp_cons encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact query_encodedGraph_typedSourceMark B T A old mark copies placed g hg
  · intro g hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact query_value_typedSourceMark M U D w B T A old mark copies g hg

end SymPlGH.TypedSourceMark
