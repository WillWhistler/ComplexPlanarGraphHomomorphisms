module

public import SymPlGH.Problem.PromiseCore
public import SymPlGH.Problem.Balanced.BalancedProductInterpolation
public import SymPlGH.Problem.Balanced.BalancedFieldTransport

/-!
# Neutral queries on a charge promise

The queries of Lemma 21.2 that pay new neutral labels, on any `ChargePromise`:
relabelling (`promiseRelabelStructuredFiniteQuery`), product interpolation at
one neutral label (`promiseReplaceNeutralStructuredFiniteQuery`,
`promiseAppendNeutralProductStructuredFiniteQuery`), substitution of
templates (`promiseFamilyStructuredFiniteQuery`), fixed scalars on labels
(`promiseScaledBinaryStructuredFiniteQuery`), a change of exact field
(`promiseFieldMapStructuredFiniteQuery`, `promiseFieldDescentStructuredFiniteQuery`),
and the paid families built from them: indexed templates, cofacial mixed
values, finite products of neutral specializations and rosters of such
products. Every query uses the graph and promise of its source; only the
closure properties of the promise enter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.FiniteLabelLookupMachines PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility PlanarHom.ProductInterpolationPreparationMachines
open PlanarHom.PreparedRecoveryCorrectness PlanarHom.GraphInterpolationQueries
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.FixedFieldEncodingTransport
open PlanarHom.EdgeSubstitution PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable (Pr : ChargePromise)

section Basic

variable {K : Type} [Field K] [Algebra ℚ K] {dimension q b : ℕ}

/-- Relabelling through a map of labels. -/
def promiseRelabelStructuredFiniteQuery {C : Type} [Fintype C] {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (ρ : Fin a → Fin b)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    PromiseGraphQuery Pr basis (M ∘ ρ) (charge ∘ ρ) M charge := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (Pr.valid (charge ∘ ρ)) (Pr.valid charge)
    (totalEvaluation (M ∘ ρ) Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g.relabelBinary (finTable ρ)]) (fun _ answers => answers.sum)
    ((fp_relabelBinary (finTable ρ)).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g h queried used
    obtain rfl := List.mem_singleton.mp used
    exact Pr.relabel ρ charge h
  · intro g h
    have valid := (Pr.planar h).1
    have result := relabelBinary_valid (finTable ρ) valid (lookup_finTable_lt ρ)
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ result, totalEvaluation_valid _ _ _ _ valid]
    exact evaluate_relabelBinary g valid ρ M Fin.elim0 (fun _ => 1)

def promiseReplaceNeutralFinStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M N : Fin b → Matrix (Fin q) (Fin q) K) (charge : Fin b → ℤ)
    (selected : Fin b) (neutral : charge selected = 0)
    (retained : ∀ l, l.val ≠ selected.val → N l = M l)
    (zeros : ∀ x y, M selected x y = 0 → N selected x y = 0)
    (products : HasProductMaps (fun p : Fin q × Fin q => M selected p.1 p.2)
      (fun p : Fin q × Fin q => N selected p.1 p.2)) :
    PromiseGraphQuery Pr basis N charge M charge := by
  classical
  let A := binaryAlphabet (M selected)
  let B := binaryAlphabet (N selected)
  apply sourceCertifiedPipelineFiniteQuery encoding encoding (metadataEncoding basis A)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (Pr.valid charge) (Pr.valid charge)
    (totalEvaluation N Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (binaryPreparation A B selected.val) (recoverContext A)
    (fp_binaryPreparation basis A B selected.val) (fp_recover_context basis A)
  · intro g balanced query used
    obtain ⟨copies, _, _, rfl⟩ := mem_queries used
    exact Pr.parallel_neutral balanced selected neutral copies
  · intro g balanced
    have valid := (Pr.planar balanced).1
    rw [totalEvaluation_valid _ _ _ _ valid]
    exact binary_preparation_recovery_correct g valid selected M N Fin.elim0 (fun _ => 1)
      retained zeros (compatible_of_hasProductMaps _ _ products)

/-- Reindexing colours by an equivalence does not change the total evaluation. -/
theorem totalEvaluation_colourReindex_of_valid {C X : Type} [Fintype C] [Fintype X]
    (e : X ≃ C) (M : Fin b → Matrix C C K) (g : MixedCode) (valid : g.Valid b 0) :
    totalEvaluation (fun i x y => M i (e x) (e y)) Fin.elim0 (fun _ => 1) g =
      totalEvaluation M Fin.elim0 (fun _ => 1) g := by
  let numbered (i : Fin b) : Matrix X X K := (M i).submatrix e e
  change totalEvaluation numbered Fin.elim0 (fun _ => 1) g = totalEvaluation M Fin.elim0 (fun _ => 1) g
  rw [totalEvaluation_valid numbered Fin.elim0 (fun _ => 1) g valid,
    totalEvaluation_valid M Fin.elim0 (fun _ => 1) g valid]
  have h := evaluate_colorReindex e g valid M (Fin.elim0 : Fin 0 → C → K) (fun _ => 1)
  have noUnaries : (fun (l : Fin 0) (i : X) => (Fin.elim0 : Fin 0 → C → K) l (e i)) =
      Fin.elim0 := funext fun l => l.elim0
  rwa [noUnaries] at h

/-- Interpolate one neutral table. -/
def promiseReplaceNeutralStructuredFiniteQuery {C : Type} [Fintype C]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M N : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (selected : Fin b) (neutral : charge selected = 0)
    (retained : ∀ l, l.val ≠ selected.val → N l = M l)
    (zeros : ∀ x y, M selected x y = 0 → N selected x y = 0)
    (products : HasProductMaps (fun p : C × C => M selected p.1 p.2)
      (fun p : C × C => N selected p.1 p.2)) :
    PromiseGraphQuery Pr basis N charge M charge := by
  let e := (Fintype.equivFin C).symm
  let M' (i : Fin b) : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) K :=
    (M i).submatrix e e
  let N' (i : Fin b) : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) K :=
    (N i).submatrix e e
  have compatible := compatible_of_hasProductMaps _ _ products
  have result := promiseReplaceNeutralFinStructuredFiniteQuery Pr basis M' N' charge selected neutral
    (fun l h => congrArg (fun A : Matrix C C K => A.submatrix e e) (retained l h))
    (fun x y => zeros (e x) (e y))
    (hasProductMaps_of_compatible _ _ (compatible.comp
      (fun p : Fin (Fintype.card C) × Fin (Fintype.card C) => (e p.1, e p.2))))
  exact result.changeSemantics
    (funext fun g => totalEvaluation_colourReindex_of_valid e N g.val (Pr.planar g.property).1)
    (funext fun g => totalEvaluation_colourReindex_of_valid e M g.val (Pr.planar g.property).1)

/-- One neutral product-compatible table can be appended. -/
def promiseAppendNeutralProductStructuredFiniteQuery {C : Type} [Fintype C]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (old : Fin b) (neutral : charge old = 0) (N : Matrix C C K)
    (zeros : ∀ x y, M old x y = 0 → N x y = 0)
    (products : HasProductMaps (fun p : C × C => M old p.1 p.2)
      (fun p : C × C => N p.1 p.2)) :
    PromiseGraphQuery Pr basis (appendOne M N) (appendOne charge 0) M charge := by
  let relabelTo := aliasAux old
  have chargeRead : charge ∘ relabelTo = appendOne charge 0 := by
    rw [show charge ∘ relabelTo = appendOne charge (charge old) from comp_aliasAux charge old, neutral]
  have rename := promiseRelabelStructuredFiniteQuery Pr basis relabelTo M charge
  rw [chargeRead, show M ∘ relabelTo = appendOne M (M old) from comp_aliasAux M old] at rename
  exact rename.comp (promiseReplaceNeutralStructuredFiniteQuery Pr basis (appendOne M (M old))
    (appendOne M N) (appendOne charge 0) (Fin.last b) (appendOne_aux charge 0)
    (fun label h => appendOne_eq_of_ne_aux M N (M old) label h)
    (by simpa only [appendOne_aux] using zeros) (by simpa only [appendOne_aux] using products))

end Basic

section Families

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension b : ℕ}

/-- Substitution of templates carrying the charges of the replaced labels. -/
def promiseFamilyStructuredFiniteQuery (ts : List Template)
    (ht : ∀ t ∈ ts, t.code.Valid b 0) (hb : ∀ t ∈ ts, t.boundary = 2)
    (sourceCharge : Fin ts.length → ℤ) (charge : Fin b → ℤ)
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (plane : ∀ t (mem : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem)))
    (boundary : ∀ l : Fin ts.length,
      Pr.Carries (ts.get l) (hb _ (List.get_mem _ l)) (ht _ (List.get_mem _ l)) charge (sourceCharge l)) :
    PromiseGraphQuery Pr basis (interactions ts M Fin.elim0) sourceCharge M charge := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (Pr.valid sourceCharge) (Pr.valid charge)
    (totalEvaluation (interactions ts M Fin.elim0) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [EdgeSubstitution.substitute ts g]) (fun _ answers => answers.sum)
    ((fp_substitute ts).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact Pr.substitute ts ht hb sourceCharge charge plane boundary g hg
  · intro g hg
    have valid := (Pr.planar hg).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ (substitute_valid ts ht hb g valid),
      totalEvaluation_valid _ _ _ _ valid]
    exact evaluate_substitute ts ht hb g valid M Fin.elim0

def PromiseQueries.lookupScale (table : List (ℕ × K)) (n : ℕ) : K :=
  match table with
  | [] => 1
  | (i,c) :: rest => if n = i then c else PromiseQueries.lookupScale rest n
open PromiseQueries

omit [Fintype C] [Algebra ℚ K] in
private theorem lookupScale_read (table : List (ℕ × K)) (n : ℕ) (c : K)
    (present : (n,c) ∈ table) (unique : ∀ p ∈ table, p.1 = n → p.2 = c) :
    lookupScale table n = c := by
  induction table with
  | nil => simp at present
  | cons first tail ih =>
    by_cases head : n = first.1
    · have matchFirst := unique first (List.mem_cons_self) head.symm
      rcases first with ⟨i, value⟩
      simp only [lookupScale, head, ite_true]
      exact matchFirst
    · have inTail : (n,c) ∈ tail := by
        rcases List.mem_cons.mp present with eq | member
        · exact False.elim (head (congrArg Prod.fst eq))
        · exact member
      obtain ⟨i, value⟩ := first
      simpa only [lookupScale, ite_eq_right head] using
        ih inTail (fun p hp => unique p (List.mem_cons_of_mem _ hp))

def PromiseQueries.scaleTable (scale : Fin b → K) : List (ℕ × K) :=
  List.ofFn fun i => (i.val, scale i)

omit [Fintype C] [Algebra ℚ K] in
private theorem lookupScale_scaleTable (scale : Fin b → K) (i : Fin b) :
    lookupScale (scaleTable scale) i.val = scale i := by
  apply lookupScale_read
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro p hp key
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact congrArg scale (Fin.ext key)

omit [Fintype C] in
private theorem fp_lookupScale (basis : Module.Basis (Fin dimension) ℚ K)
    (table : List (ℕ × K)) :
    FP BitEncoding.nat (numberFieldEncoding basis) (lookupScale table) := by
  induction table with
  | nil => exact fp_const _ _ 1
  | cons entry tail ih =>
    obtain ⟨i, c⟩ := entry
    have key := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat i)).comp
      PlanarHom.NatListSumMachines.fp_equal
    exact key.ite (fp_const _ _ c) ih

def PromiseQueries.scaleProduct (scale : Fin b → K) (g : MixedCode) : K :=
  (g.edges.map fun e => lookupScale (scaleTable scale) e.2.2).prod

omit [Fintype C] in
theorem PromiseQueries.fp_scaleProduct (basis : Module.Basis (Fin dimension) ℚ K) (scale : Fin b → K) :
    FP encoding (numberFieldEncoding basis) (scaleProduct scale) := by
  let N := BitEncoding.nat
  have label : FP (N.prod (N.prod N)) N (fun e => e.2.2) :=
    (fp_snd N (N.prod N)).comp (fp_snd N N)
  have coefficient := label.comp (fp_lookupScale basis (scaleTable scale))
  exact fp_edges.comp
    ((ListMapMachines.fp_map _ _ _ coefficient).comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))

omit [Algebra ℚ K] in
theorem PromiseQueries.evaluate_scaleBinaryFamily (g : MixedCode) (valid : g.Valid b 0)
    (M : Fin b → Matrix C C K) (scale : Fin b → K) :
    g.evaluate valid (fun i => scale i • M i) Fin.elim0 (fun _ => 1) =
      scaleProduct scale g * g.evaluate valid M Fin.elim0 (fun _ => 1) := by
  have product (σ : Fin g.vertices → C) :
      (g.edges.map (binaryValue g.vertices b (fun i => scale i • M i) σ)).prod =
        scaleProduct scale g * (g.edges.map (binaryValue g.vertices b M σ)).prod := by
    have weighted :
        g.edges.map (binaryValue g.vertices b (fun i => scale i • M i) σ) =
          g.edges.map (fun e => lookupScale (scaleTable scale) e.2.2 *
            binaryValue g.vertices b M σ e) := by
      apply List.map_congr_left
      intro e he
      have h := valid.1 e he
      let i : Fin b := ⟨e.2.2, h.2.2⟩
      have read := lookupScale_scaleTable scale i
      change lookupScale (scaleTable scale) e.2.2 = scale i at read
      simp only [binaryValue, dite_eq_left h, Matrix.smul_apply, smul_eq_mul, read]
      rfl
    rw [weighted, List.prod_map_mul]
    rfl
  simp only [evaluate, Finset.mul_sum, product]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Fixed scalars on the labels, recovered from the occurrences. -/
def promiseScaledBinaryStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (scale : Fin b → K) (charge : Fin b → ℤ) :
    PromiseGraphQuery Pr basis (fun i => scale i • M i) charge M charge := by
  let F := numberFieldEncoding basis
  have scalar : FP (encoding.prod F.list) F (fun p : MixedCode × List K => scaleProduct scale p.1) :=
    (fp_fst encoding F.list).comp (fp_scaleProduct basis scale)
  have answer : FP (encoding.prod F.list) F (fun p : MixedCode × List K => p.2.sum) :=
    (fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding F F
    (Pr.valid charge) (Pr.valid charge)
    (totalEvaluation (fun i => scale i • M i) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun g answers => scaleProduct scale g * answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    ((scalar.pair answer).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis))
  · intro g h q hq
    obtain rfl := List.mem_singleton.mp hq
    exact h
  · intro g h
    have valid := (Pr.planar h).1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    simp only [totalEvaluation_valid _ _ _ _ valid]
    exact (evaluate_scaleBinaryFamily g valid M scale).symm

private theorem promiseGraphQuery_cast {a n : ℕ} (length : n = a)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (source : Fin a → Matrix C C K) (sourceCharge : Fin a → ℤ)
    (target : Fin b → Matrix C C K) (targetCharge : Fin b → ℤ)
    (query : PromiseGraphQuery Pr basis (source ∘ finCongr length) (sourceCharge ∘ finCongr length)
      target targetCharge) :
    Nonempty (PromiseGraphQuery Pr basis source sourceCharge target targetCharge) := by
  subst n
  exact ⟨query⟩

/-- There is a promise graph query for the scaled indexed template interactions. -/
theorem exists_scaledPromiseIndexedTemplateQuery {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) (sourceCharge : Fin a → ℤ)
    (templates : Fin a → Template) (scale : Fin a → K)
    (valid : ∀ i, (templates i).code.Valid b 0) (width : ∀ i, (templates i).boundary = 2)
    (plane : ∀ i, TwoTerminal.PlanarEdgeGadget ((templates i).edgeGadget (width i) (valid i)))
    (balance : ∀ i, Pr.Carries (templates i) (width i) (valid i) charge (sourceCharge i)) :
    Nonempty (PromiseGraphQuery Pr basis
      (fun i => scale i • templateInteraction (templates i) M Fin.elim0) sourceCharge M charge) := by
  let ts := List.ofFn templates
  let length : ts.length = a := List.length_ofFn
  let cast := finCongr length
  have read (i : Fin ts.length) : ts.get i = templates (cast i) := by
    simp only [ts, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have vt (t : Template) (m : t ∈ ts) : t.code.Valid b 0 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact valid i
  have bt (t : Template) (m : t ∈ ts) : t.boundary = 2 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact width i
  have pt (t : Template) (m : t ∈ ts) : TwoTerminal.PlanarEdgeGadget (t.edgeGadget (bt t m) (vt t m)) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact plane i
  have ct (i : Fin ts.length) : Pr.Carries (ts.get i) (bt _ (List.get_mem _ i))
      (vt _ (List.get_mem _ i)) charge ((sourceCharge ∘ cast) i) := by
    have transport (s : Template) (m : s ∈ ts) (eq : s = templates (cast i)) :
        Pr.Carries s (bt s m) (vt s m) charge (sourceCharge (cast i)) := by
      subst s
      exact balance (cast i)
    exact transport _ (List.get_mem _ i) (read i)
  let values (i : Fin a) := templateInteraction (templates i) M Fin.elim0
  have interactionsRead : interactions ts M Fin.elim0 = values ∘ cast := by
    funext i
    change templateInteraction (ts.get i) M Fin.elim0 =
      templateInteraction (templates (cast i)) M Fin.elim0
    rw [read]
  have raw := promiseFamilyStructuredFiniteQuery Pr ts vt bt (sourceCharge ∘ cast) charge basis M pt ct
  rw [interactionsRead] at raw
  let scales := promiseScaledBinaryStructuredFiniteQuery Pr basis (values ∘ cast) (scale ∘ cast)
    (sourceCharge ∘ cast)
  exact promiseGraphQuery_cast Pr length basis (fun i => scale i • values i) sourceCharge M charge
    (raw.comp scales)

/-- Append paid templates with their declared output charges while retaining the old language. -/
theorem exists_promisePaidIndexedTemplateFamily {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (new : Fin a → Template) (newCharge : Fin a → ℤ) (alive : ∀ j, (new j).code.Valid b 0)
    (width : ∀ j, (new j).boundary = 2) (scalar : Fin a → K)
    (plane : ∀ j, TwoTerminal.PlanarEdgeGadget ((new j).edgeGadget (width j) (alive j)))
    (balance : ∀ j, Pr.Carries (new j) (width j) (alive j) charge (newCharge j)) :
    Nonempty (PromiseGraphQuery Pr basis
      (appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0))
      (appendFamily charge newCharge) M charge) := by
  let old (i : Fin b) := ofColoredTwoTerminal singleFinEdge (fun _ => i)
  let T := appendFamily old new
  let scale := appendFamily (fun _ : Fin b => (1 : K)) scalar
  let charge' := appendFamily charge newCharge
  have valid (i : Fin (b+a)) : (T i).code.Valid b 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [T, appendFamily_old] using ofColoredTwoTerminal_valid singleFinEdge (fun _ => j)
    · simpa only [T, appendFamily_new] using alive j
  have ports (i : Fin (b+a)) : (T i).boundary = 2 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [T, appendFamily_old, old, ofColoredTwoTerminal_boundary]
    · simpa only [T, appendFamily_new] using width j
  have transfer (i : Fin (b+a)) (s : Template) (same : s = T i)
      (hs : s.boundary = 2) (vs : s.code.Valid b 0) (n : ℤ)
      (drawing : TwoTerminal.PlanarEdgeGadget (s.edgeGadget hs vs))
      (carries : Pr.Carries s hs vs charge n) :
      TwoTerminal.PlanarEdgeGadget ((T i).edgeGadget (ports i) (valid i)) ∧
        Pr.Carries (T i) (ports i) (valid i) charge n := by
    subst s
    exact ⟨drawing, carries⟩
  have both (i : Fin (b+a)) : TwoTerminal.PlanarEdgeGadget ((T i).edgeGadget (ports i) (valid i)) ∧
      Pr.Carries (T i) (ports i) (valid i) charge (charge' i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := transfer (Fin.castAdd a j) (old j) (by simp only [T, appendFamily_old]) rfl
        (ofColoredTwoTerminal_valid singleFinEdge (fun _ => j)) (charge j)
        (ofColoredTwoTerminal_planar singleFinEdge (fun _ => j) singleFinEdge_planar)
        (Pr.carries_single charge j)
      simpa only [charge', appendFamily_old] using this
    · have := transfer (Fin.natAdd b j) (new j) (by simp only [T, appendFamily_new]) (width j) (alive j) (newCharge j)
        (plane j) (balance j)
      simpa only [charge', appendFamily_new] using this
  obtain ⟨query⟩ := exists_scaledPromiseIndexedTemplateQuery Pr basis M charge charge' T scale valid ports
    (fun i => (both i).1) (fun i => (both i).2)
  have reads : (fun i => scale i • templateInteraction (T i) M Fin.elim0) =
      appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [T, scale, appendFamily_old, old, one_smul, templateInteraction_colored]
      exact singleFinEdge_signature _ _
    · simp only [T, scale, appendFamily_new]
  rw [reads] at query
  exact ⟨query⟩

/-- There is a paid family of neutral templates meeting the promise for the given charges. -/
theorem exists_promisePaidNeutralTemplateFamily {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (new : Fin a → Template) (alive : ∀ j, (new j).code.Valid b 0)
    (width : ∀ j, (new j).boundary = 2) (scalar : Fin a → K)
    (plane : ∀ j, TwoTerminal.PlanarEdgeGadget ((new j).edgeGadget (width j) (alive j)))
    (balance : ∀ j, Pr.Carries (new j) (width j) (alive j) charge 0) :
    Nonempty (PromiseGraphQuery Pr basis
      (appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0))
      (appendFamily charge (fun _ => 0)) M charge) :=
  exists_promisePaidIndexedTemplateFamily Pr basis M charge new (fun _ => 0) alive width scalar plane balance

/-- Any fixed finite family of cofacial mixed values of the neutral labels
and the allowed cycle words is jointly adjoinable. -/
theorem exists_promisePaidMixedCofacialFamily {t a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b) (allowed : Pr.SidesOK (fun l i => charge (sides l i)))
    (A : Fin a → Matrix C C K)
    (placed : ∀ j, SymPlGH.MixedTriangles.PlacedBinaryValue {X | ∃ l, charge l = 0 ∧ M l = X}
      (Set.range (SymPlGH.MixedTriangles.Code.cycleTable M sides)) (A j)) :
    Nonempty (PromiseGraphQuery Pr basis (appendFamily M A)
      (appendFamily charge (fun _ => 0)) M charge) := by
  choose new alive width scalar plane balance read using fun j =>
    Pr.placedTemplate M charge sides allowed (A j) (placed j)
  have query := exists_promisePaidNeutralTemplateFamily Pr basis M charge new alive width
    (fun j => (scalar j : K)) plane balance
  rw [← funext read] at query
  exact query

end Families

section Fields

variable {C K L : Type} [Fintype C] [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
variable {d e b : ℕ}

theorem map_promiseValue (φ : K →ₐ[ℚ] L) (M : Fin b → Matrix C C K) (g : MixedCode)
    (valid : g.Valid b 0) :
    φ (totalEvaluation M Fin.elim0 (fun _ => 1) g) =
      totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g := by
  rw [totalEvaluation_valid M Fin.elim0 (fun _ => 1) g valid,
    totalEvaluation_valid (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g valid]
  have noUnaries : (fun (i : Fin 0) (x : C) =>
      φ.toRingHom ((Fin.elim0 : Fin 0 → C → K) i x)) = Fin.elim0 :=
    funext fun i => i.elim0
  have mapped := map_evaluate φ.toRingHom g valid M (Fin.elim0 : Fin 0 → C → K) (fun _ => 1)
  rw [noUnaries] at mapped
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_one] using mapped

/-- The same graph across a field embedding: the answer is mapped. -/
def promiseFieldMapStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K) (bL : Module.Basis (Fin e) ℚ L) (φ : K →ₐ[ℚ] L)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid charge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid charge))
      (numberFieldEncoding bL).toFinEncoding (numberFieldEncoding bK).toFinEncoding
      (fun g : {g // Pr.valid charge g} =>
        totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // Pr.valid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let input := numberFieldEncoding bK
  apply sourceCertifiedBatchFiniteQuery encoding encoding (numberFieldEncoding bL) input
    (Pr.valid charge) (Pr.valid charge)
    (totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => φ answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    (((fp_snd encoding input.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum bK)).comp
      (fp_fieldEmbedding bK bL φ))
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    exact map_promiseValue φ M g (Pr.planar hg).1

/-- The same graph across a field embedding: the answer is pulled back by a
left inverse. -/
def promiseFieldDescentStructuredFiniteQuery
    (bK : Module.Basis (Fin d) ℚ K) (bL : Module.Basis (Fin e) ℚ L) (φ : K →ₐ[ℚ] L)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid charge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid charge))
      (numberFieldEncoding bK).toFinEncoding (numberFieldEncoding bL).toFinEncoding
      (fun g : {g // Pr.valid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // Pr.valid charge g} =>
        totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1) g.val) := by
  let input := numberFieldEncoding bL
  let retraction := exists_fp_leftInverse bK bL φ.toLinearMap φ.injective
  let recover := Classical.choose retraction
  have hr := Classical.choose_spec retraction
  apply sourceCertifiedBatchFiniteQuery encoding encoding (numberFieldEncoding bK) input
    (Pr.valid charge) (Pr.valid charge)
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (totalEvaluation (fun i x y => φ (M i x y)) Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => recover answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    (((fp_snd encoding input.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum bL)).comp hr.2)
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    exact hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero,
      ← map_promiseValue φ M g (Pr.planar hg).1]
    exact hr.1 _

end Fields

section Products

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension a b : ℕ}

/-- The structured finite query for neutral products of labels on a charge promise, when every new
    label is supported inside a neutral old label. -/
def promiseFiniteNeutralProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (N : Fin a → Matrix C C K) (old : Fin a → Fin b)
    (neutral : ∀ i, charge (old i) = 0)
    (zero : ∀ i x y, M (old i) x y = 0 → N i x y = 0)
    (products : ∀ i, HasProductMaps (fun p : C × C => M (old i) p.1 p.2)
      (fun p => N i p.1 p.2)) :
    PromiseGraphQuery Pr basis (appendFamily M N) (appendFamily charge (fun _ => 0)) M charge := by
  induction a with
  | zero =>
    simpa only [appendFamily_zero, Function.comp_id] using
      (promiseRelabelStructuredFiniteQuery Pr basis (id : Fin b → Fin b) M charge)
  | succ a ih =>
    let prev := ih (fun i => N i.castSucc) (fun i => old i.castSucc)
      (fun i => neutral i.castSucc) (fun i => zero i.castSucc) (fun i => products i.castSucc)
    let add := promiseAppendNeutralProductStructuredFiniteQuery Pr basis
      (appendFamily M (fun i : Fin a => N i.castSucc))
      (appendFamily charge (fun _ : Fin a => 0)) ((old (Fin.last a)).castAdd a)
      (by simpa only [appendFamily_old] using neutral (Fin.last a))
      (N (Fin.last a))
      (by simpa only [appendFamily_old] using zero (Fin.last a))
      (by simpa only [appendFamily_old] using products (Fin.last a))
    rw [appendFamily_succ M N, appendFamily_succ charge (fun _ : Fin (a + 1) => 0)]
    exact prev.comp add

/-- Parallel placement of a fixed neutral word pays its entrywise product. -/
theorem exists_promiseAppendParallelProductQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (word : Fin a → Fin b) (neutral : ∀ i, charge (word i) = 0) :
    Nonempty (PromiseGraphQuery Pr basis (appendOne M (fun x y => ∏ i, M (word i) x y))
      (appendOne charge 0) M charge) := by
  let G := TwoTerminal.parallelEdges a
  let empty : Empty ≃ Fin 0 := Fintype.equivFin Empty
  let H := G.reindexInternal empty (Equiv.refl (Fin a))
  let T := ofColoredTwoTerminal H word
  have plane : TwoTerminal.PlanarEdgeGadget H :=
    G.reindexInternal_planar empty (Equiv.refl _) (TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget a)
  have read : templateInteraction T M Fin.elim0 = fun x y => ∏ i, M (word i) x y := by
    rw [templateInteraction_colored]
    have rename : TwoTerminal.coloredSignature H (M ∘ word) (fun _ => 1) =
        TwoTerminal.coloredSignature G (M ∘ word) (fun _ => 1) :=
      G.coloredSignature_reindexInternal empty (Equiv.refl (Fin a)) (M ∘ word) (fun _ => 1)
    exact rename.trans (by
      funext x y
      simp [G, TwoTerminal.parallelEdges, TwoTerminal.coloredSignature, TwoTerminal.extend])
  have pay := exists_promisePaidNeutralTemplateFamily Pr basis M charge (fun _ : Fin 1 => T)
    (fun _ => ofColoredTwoTerminal_valid H word) (fun _ => ofColoredTwoTerminal_boundary H word)
    (fun _ => 1) (fun _ => ofColoredTwoTerminal_planar H word plane)
    (fun _ => Pr.carries_neutral H word charge neutral)
  have readScaled : (1 : K) • templateInteraction T M Fin.elim0 = fun x y => ∏ i, M (word i) x y :=
    (one_smul K _).trans read
  rw [appendFamily_succ (r := 0) M, appendFamily_succ (r := 0) charge,
    appendFamily_zero M, appendFamily_zero charge] at pay
  simpa only [readScaled] using pay

/-- Keep the old labels and the final appended label. -/
def promiseRetainAppendedStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (N : Fin a → Matrix C C K) (T : Matrix C C K)
    (charge : Fin b → ℤ) (extra : Fin a → ℤ) (grade : ℤ) :
    PromiseGraphQuery Pr basis (appendOne M T) (appendOne charge grade)
      (appendOne (appendFamily M N) T) (appendOne (appendFamily charge extra) grade) := by
  let keep : Fin (b + 1) → Fin (b + a + 1) :=
    appendOne (fun j : Fin b => (j.castAdd a).castAdd 1) (Fin.last (b + a))
  have read {B : Type} (old : Fin b → B) (factors : Fin a → B) (x : B) :
      appendOne (appendFamily old factors) x ∘ keep = appendOne old x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, keep, appendOne_old, appendFamily_old]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have last : (0 : Fin 1).natAdd b = Fin.last b := Fin.ext rfl
      simp only [Function.comp_apply, last, keep, appendOne_aux]
  have select := promiseRelabelStructuredFiniteQuery Pr basis keep
    (appendOne (appendFamily M N) T) (appendOne (appendFamily charge extra) grade)
  rw [read M N T, read charge extra grade] at select
  exact select

/-- One product of separately interpolated factors. -/
theorem exists_promiseAppendSpecializedProductQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (N : Fin a → Matrix C C K) (old : Fin a → Fin b)
    (neutral : ∀ i, charge (old i) = 0)
    (zero : ∀ i x y, M (old i) x y = 0 → N i x y = 0)
    (products : ∀ i, HasProductMaps (fun p : C × C => M (old i) p.1 p.2)
      (fun p => N i p.1 p.2)) :
    Nonempty (PromiseGraphQuery Pr basis (appendOne M (fun x y => ∏ i, N i x y))
      (appendOne charge 0) M charge) := by
  let labels := appendFamily M N
  let charges := appendFamily charge (fun _ : Fin a => 0)
  let word (i : Fin a) := i.natAdd b
  let table : Matrix C C K := fun x y => ∏ i, N i x y
  let pay := promiseFiniteNeutralProductStructuredFiniteQuery Pr basis M charge N old neutral zero products
  obtain ⟨parallel⟩ := exists_promiseAppendParallelProductQuery Pr basis labels charges word
    (fun j => appendFamily_new charge (fun _ => 0) j)
  have product : (fun x y => ∏ i, labels (word i) x y) = table := by
    funext x y
    simp only [labels, word, table, appendFamily_new]
  rw [product] at parallel
  let select := promiseRetainAppendedStructuredFiniteQuery Pr basis M N table charge (fun _ => 0) 0
  exact ⟨pay.comp (parallel.comp select)⟩

/-- A roster of products of neutral specializations. -/
theorem exists_promiseAppendSpecializedProductRosterQuery {n : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (N : Fin a → Fin n → Matrix C C K) (old : Fin n → Fin b) (neutral : ∀ i, charge (old i) = 0)
    (zero : ∀ j i x y, M (old i) x y = 0 → N j i x y = 0)
    (products : ∀ j i, HasProductMaps (fun p : C × C => M (old i) p.1 p.2)
      (fun p : C × C => N j i p.1 p.2)) :
    Nonempty (PromiseGraphQuery Pr basis (appendFamily M (fun j => Matrix.of fun x y => ∏ i, N j i x y))
      (appendFamily charge (fun _ => 0)) M charge) := by
  induction a with
  | zero =>
    rw [appendFamily_zero M, appendFamily_zero charge]
    exact ⟨promiseRelabelStructuredFiniteQuery Pr basis id M charge⟩
  | succ a ih =>
    obtain ⟨previous⟩ := ih (fun j => N j.castSucc) (fun j => zero j.castSucc)
      (fun j => products j.castSucc)
    let table (j : Fin a) : Matrix C C K := fun x y => ∏ i, N j.castSucc i x y
    let enlarged := appendFamily M table
    let grade := appendFamily charge (fun _ : Fin a => 0)
    let keep (i : Fin n) := (old i).castAdd a
    obtain ⟨next⟩ := exists_promiseAppendSpecializedProductQuery Pr basis enlarged grade (N (Fin.last a))
      keep (fun i => (appendFamily_old _ _ _).trans (neutral i))
      (fun i x y => by simpa only [enlarged, keep, appendFamily_old] using zero (Fin.last a) i x y)
      (fun i => by simpa only [enlarged, keep, appendFamily_old] using products (Fin.last a) i)
    rw [appendFamily_succ M, appendFamily_succ charge]
    exact ⟨previous.comp next⟩

end Products

end PlanarHom.Complexity.MixedCode
