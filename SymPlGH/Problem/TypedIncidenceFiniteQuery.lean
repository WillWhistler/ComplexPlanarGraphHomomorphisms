module

public import SymPlGH.Problem.TypedIncidenceMachines
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery

/-!
# Exact typed endpoint decoration

At each incidence the designated mark agrees with the required
factor on the endpoint's declared domain. Replacing the marked
binary interaction is therefore an exact one-query reduction on
the same plane graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedIncidence

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.EndpointUnaryDecoration
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C R : Type} [Fintype C] [CommSemiring R]
variable {b u dt : ℕ}

omit [Fintype C] in
private theorem edge_value
    (old : Fin b) (select : Fin dt → Fin u) (g : MixedCode) (hg : g.Valid (b + 1) u)
    (δ : Fin g.vertices → Fin dt) (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (a : C → R)
    (hU : ∀ tag c, c ∈ D tag → U (select tag) c = a c)
    (σ : Fin g.vertices → C) (hs : Allowed D δ σ) (e : Edge) (he : e ∈ g.edges) :
    binaryValue g.vertices (b + 1) (appendOne M (decorated (M old) a)) σ e =
      binaryValue g.vertices b M σ (rewriteEdge b old.val e) *
        ((endpointMarks b (rawLabel select δ) e).map (unaryValue g.vertices u U σ)).prod := by
  have hv := hg.1 e he
  have hr := rewriteEdge_bound old g hg e he
  rw [binaryValue, dite_eq_left hv, binaryValue, dite_eq_left hr]
  by_cases hl : e.2.2 = b
  · have hlast : (⟨e.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.last b := Fin.ext hl
    have hlabel : (⟨(rewriteEdge b old.val e).2.2, hr.2.2⟩ : Fin b) = old :=
      Fin.ext (by simp [rewriteEdge, hl])
    rw [hlast, appendOne_aux, hlabel]
    let x : Fin g.vertices := ⟨e.1, hv.1⟩
    let y : Fin g.vertices := ⟨e.2.1, hv.2.1⟩
    have first : unaryValue g.vertices u U σ (e.1, rawLabel select δ e.1) =
        U (select (δ x)) (σ x) := by
      have h : e.1 < g.vertices ∧ rawLabel select δ e.1 < u :=
        ⟨hv.1, by simp [rawLabel, hv.1]⟩
      rw [unaryValue, dite_eq_left h]
      have eq : (⟨rawLabel select δ e.1, h.2⟩ : Fin u) = select (δ x) :=
        Fin.ext (by simp [rawLabel, hv.1, x])
      rw [eq]
    have second : unaryValue g.vertices u U σ (e.2.1, rawLabel select δ e.2.1) =
        U (select (δ y)) (σ y) := by
      have h : e.2.1 < g.vertices ∧ rawLabel select δ e.2.1 < u :=
        ⟨hv.2.1, by simp [rawLabel, hv.2.1]⟩
      rw [unaryValue, dite_eq_left h]
      have eq : (⟨rawLabel select δ e.2.1, h.2⟩ : Fin u) = select (δ y) :=
        Fin.ext (by simp [rawLabel, hv.2.1, y])
      rw [eq]
    simp only [endpointMarks, ite_eq_left hl, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, first, second, hU _ _ (hs x), hU _ _ (hs y), decorated]
    change a (σ x) * M old (σ x) (σ y) * a (σ y) =
      M old (σ x) (σ y) * (a (σ x) * a (σ y))
    ac_rfl
  · have heold : e.2.2 < b := by omega
    have heq : (⟨e.2.2, hv.2.2⟩ : Fin (b + 1)) = Fin.castAdd 1 ⟨e.2.2, heold⟩ := rfl
    rw [heq, appendOne_old]
    have hlabel : (⟨(rewriteEdge b old.val e).2.2, hr.2.2⟩ : Fin b) = ⟨e.2.2, heold⟩ :=
      Fin.ext (by simp [rewriteEdge, hl])
    rw [hlabel]
    simp [endpointMarks, rewriteEdge, hl]

private theorem restricted_value
    (old : Fin b) (select : Fin dt → Fin u) (g : MixedCode) (hg : g.Valid (b + 1) u)
    (δ : Fin g.vertices → Fin dt) (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (w a : C → R)
    (hU : ∀ tag c, c ∈ D tag → U (select tag) c = a c) :
    evaluateRestricted (rawQuery b old.val (rawLabel select δ) g)
      (rawQuery_valid old select g hg δ) M U w D δ =
    evaluateRestricted g hg (appendOne M (decorated (M old) a)) U w D δ := by
  classical
  unfold evaluateRestricted
  apply Finset.sum_congr rfl
  intro σ _
  change Fin g.vertices → C at σ
  by_cases h : Allowed D δ σ
  · simp only [rawQuery, ite_eq_left h, List.map_map, List.map_append, List.prod_append,
      product_flatMap]
    have products :
        (g.edges.map (binaryValue g.vertices (b + 1)
          (appendOne M (decorated (M old) a)) σ)).prod =
        (g.edges.map (fun e => binaryValue g.vertices b M σ (rewriteEdge b old.val e))).prod *
          (g.edges.map (fun e => ((endpointMarks b (rawLabel select δ) e).map
            (unaryValue g.vertices u U σ)).prod)).prod := by
      rw [← List.prod_map_mul]
      apply congrArg List.prod
      apply List.map_congr_left
      exact fun e he => edge_value old select g hg δ M U D a hU σ h e he
    rw [products]
    simp only [Function.comp_def]
    ac_rfl
  · simp only [rawQuery, ite_eq_right h]

/-- The one-query value equality for typed endpoint decoration. -/
theorem query_value
    (M : Fin b → Matrix C C R) (U : Fin u → C → R)
    (D : Fin dt → Set C) (w a : C → R)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (select : Fin dt → Fin u)
    (hU : ∀ tag c, c ∈ D tag → U (select tag) c = a c)
    (g : MixedCode) (hg : EncodedGraph (appendOne B (B old)) T g) :
    totalEvaluation M (extendedUnaries U D) w (query b old.val select g) =
      totalEvaluation (appendOne M (decorated (M old) a)) (extendedUnaries U D) w g := by
  obtain ⟨raw, hv, δ, _, _, he⟩ := hg
  rw [encoding.decode_encode] at he
  obtain rfl := Option.some.inj he
  rw [query_withDomains old select raw hv δ]
  rw [totalEvaluation_valid M (extendedUnaries U D) w _
        (withDomains_valid _ (rawQuery_valid old select raw hv δ) δ),
    totalEvaluation_valid _ _ _ _ (withDomains_valid raw hv δ),
    evaluate_withDomains, evaluate_withDomains]
  exact restricted_value old select raw hv δ M U D w a hU

variable {K : Type} [Field K] [Algebra ℚ K] {dimension : ℕ}

/-- Pay for one decorated binary label with a typed, planar, exact
field query to its original label and the given unary tables. -/
def appendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C) (w a : C → K)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (select : Fin dt → Fin u) (hT : ∀ tag, T (select tag) tag)
    (hU : ∀ tag c, c ∈ D tag → U (select tag) c = a c) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (decorated (M old) a)) (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph (appendOne B (B old)) T) (EncodedGraph B T)
    (totalEvaluation (appendOne M (decorated (M old) a)) (extendedUnaries U D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (fun g => [query b old.val select g]) (fun _ answers => answers.sum)
  · exact ((fp_query b old.val select).pair (fp_const encoding encoding.list [])).comp
      (ListMutationMachines.fp_cons encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact query_encodedGraph B T old select hT g hg
  · intro g hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact query_value M U D w a B T old select hU g hg

end SymPlGH.TypedIncidence
