module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.TypedSideSourceAccess
public import PlanarHom.VertexMomentUnarySource
public import PlanarHom.FisherExpansionMachines

/-!
# Fixed vertex weights from a typed unary on its support

An unlabelled weighted graph is evaluated by placing an already
available binary at every edge and an already available unary at
every vertex. All original vertices carry the designated tag.
The source colour set is the nonzero support of the unary within
that tag's domain. Isolated vertices receive the unary as well.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.EndpointUnarySource
open PlanarHom.FiniteLabelLookupMachines
open PlanarHom.TypedSideSourceAccess (unaries_nil relabeled_valid)
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C R : Type} [Fintype C] [CommSemiring R]

theorem evaluate_constantDomain
    {bt ut dt : ℕ} (g : MixedCode) (hg : g.Valid bt ut)
    (M : Fin bt → Matrix C C R) (U : Fin ut → C → R)
    (D : Fin dt → Set C) (tag : Fin dt) :
    (withDomains (unaryTypes := ut) g (fun _ => tag)).evaluate
      (withDomains_valid g hg _) M (extendedUnaries U D) (fun _ => 1) =
        g.evaluate hg M U (indicator (D tag)) := by
  rw [evaluate_withDomains g hg]
  unfold evaluateRestricted evaluate
  apply Finset.sum_congr rfl
  intro σ _
  rw [indicator_product (R := R) D (fun _ => tag) σ]
  by_cases allowed : Allowed D (fun _ => tag) σ <;> simp [allowed]

section ColourRestriction

local instance (priority := 10000) finClassicalDecidableEq (n : ℕ) :
    DecidableEq (Fin n) := Classical.decEq _

/-- Restricting every vertex to a fixed colour subset preserves the
weighted value in that subset. -/
theorem evaluate_weighted_subset_colors
    (g : MixedCode) (hg : g.Valid 1 0)
    (M : Matrix C C R) (w : C → R) (S : Set C) [Fintype S] :
    g.evaluate hg (fun _ : Fin 1 => M) Fin.elim0 (fun i => indicator S i * w i) =
      g.evaluate hg (fun _ : Fin 1 => fun i j : S => M i.val j.val)
        Fin.elim0 (fun i : S => w i.val) := by
  classical
  rw [evaluate_homogeneous g hg M,
    evaluate_homogeneous g hg (fun i j : S => M i.val j.val)]
  let G := g.toMultiGraph hg
  let f := G.assignmentWeight M w
  let D : Fin 1 → Set C := fun _ => S
  let δ : Fin g.vertices → Fin 1 := fun _ => 0
  unfold MultiGraph.partition
  calc
    (∑ σ, G.assignmentWeight M (fun i => indicator S i * w i) σ) =
        ∑ σ, f σ * ∏ v, indicator S (σ v) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [f, MultiGraph.assignmentWeight, Finset.prod_mul_distrib]
      ac_rfl
    _ = ∑ σ : {σ // Allowed D δ σ}, f σ.val :=
      (sum_restricted_eq_indicators (R := R) D δ f).symm
    _ = ∑ τ : Fin g.vertices → S,
        G.assignmentWeight (fun i j : S => M i.val j.val) (fun i : S => w i.val) τ := by
      exact ((allowedColorEquiv g.vertices S).sum_comp (fun σ => f σ.val)).symm

end ColourRestriction

section Writer

variable {bt ut dt : ℕ}

def weightBase (binary : Fin bt) (mark : Fin ut) (g : MixedCode) : MixedCode :=
  momentTransform mark 1 (g.relabelBinary (finTable (fun _ : Fin 1 => binary)))

def weightCode (binary : Fin bt) (mark : Fin ut) (tag : Fin dt) (g : MixedCode) :
    MixedCode :=
  (weightBase binary mark g).withFreshDomains 0 (ut + tag.val)

theorem fp_weightCode (binary : Fin bt) (mark : Fin ut) (tag : Fin dt) :
    FP encoding encoding (weightCode binary mark tag) := by
  have base := (fp_relabelBinary (finTable (fun _ : Fin 1 => binary))).comp
    (fp_momentTransform mark 1)
  exact ((fp_const encoding BitEncoding.unaryNat 0).pair base).comp
    (fp_withFreshDomains (ut + tag.val))

theorem weightCode_eq (binary : Fin bt) (mark : Fin ut) (tag : Fin dt) (g : MixedCode) :
    weightCode binary mark tag g =
      withDomains (unaryTypes := ut) (weightBase binary mark g) (fun _ => tag) := by
  unfold weightCode withFreshDomains withDomains domainOccurrences
  congr 2
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem weighted_base_planar (binary : Fin bt) (mark : Fin ut)
    (g : MixedCode) (hg : g.PlanarValid 1 0) :
    (weightBase binary mark g).PlanarValid bt ut :=
  momentTransform_planar mark 1 _
    ⟨relabeled_valid (fun _ : Fin 1 => binary) g hg.1,
      by simpa only [relabelBinary_underlying] using hg.2⟩

theorem weightCode_encodedGraph (binary : Fin bt) (mark : Fin ut) (tag : Fin dt)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (hB : B binary tag tag) (hT : T mark tag)
    (g : MixedCode) (hg : g.PlanarValid 1 0) :
    EncodedGraph B T (weightCode binary mark tag g) := by
  rw [weightCode_eq]
  apply encodedInput_encode_withDomains
    (hg := (weighted_base_planar binary mark g hg).1) _ (weighted_base_planar binary mark g hg).2
  constructor
  · intro e he
    change e ∈ g.edges.map (fun e => (e.1, e.2.1,
      lookup (finTable (fun _ : Fin 1 => binary)) e.2.2)) at he
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    have hv := hg.1.1 old hold
    have hlabel : lookup (finTable (fun _ : Fin 1 => binary)) old.2.2 = binary.val :=
      lookup_finTable (fun _ : Fin 1 => binary) ⟨old.2.2, hv.2.2⟩
    change B ⟨lookup (finTable (fun _ : Fin 1 => binary)) old.2.2, _⟩ tag tag
    have he : (⟨lookup (finTable (fun _ : Fin 1 => binary)) old.2.2,
        lookup_finTable_lt (fun _ : Fin 1 => binary) _ hv.2.2⟩ : Fin bt) = binary :=
      Fin.ext hlabel
    rw [he]
    exact hB
  · intro u hu
    change u ∈ g.unaries ++
      (momentVertices 1 (g.relabelBinary (finTable (fun _ : Fin 1 => binary)))).map
        (fun r => (r, mark.val)) at hu
    rw [unaries_nil g hg.1, List.nil_append] at hu
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
    exact hT

end Writer

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q count dimension bt ut dt : ℕ}

/-- One costed query evaluates the weighted homogeneous source on the
literal support of the selected unary. The binary and unary labels
must both be paid on the fixed tag. -/
def domainSupportedWeightStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (binary : Fin bt) (mark : Fin ut) (tag : Fin dt) (hB : B binary tag tag) (hT : T mark tag)
    (e : Fin count ≃ {i : Fin q // i ∈ D tag ∧ U mark i ≠ 0}) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun (_ : Fin 1) i j => M binary (e i).val (e j).val)
          Fin.elim0 (fun i => U mark (e i).val) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  classical
  let S : Set (Fin q) := {i | i ∈ D tag ∧ U mark i ≠ 0}
  let weight (i : Fin q) := indicator (R := K) (D tag) i * U mark i
  let ρ : Fin 1 → Fin bt := fun _ => binary
  let encodeQuery := weightCode binary mark tag
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis) (PlanarValid 1 0) (EncodedGraph B T)
    (totalEvaluation (fun (_ : Fin 1) i j => M binary (e i).val (e j).val)
      Fin.elim0 (fun i => U mark (e i).val))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    (fun g => [encodeQuery g]) (fun _ answers => answers.sum)
  · exact (fp_weightCode binary mark tag).comp (FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hit
    obtain rfl := List.mem_singleton.mp hit
    exact weightCode_encodedGraph binary mark tag B T hB hT g hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    change totalEvaluation M (extendedUnaries U D) (fun _ => 1)
      (weightCode binary mark tag g) = _
    rw [weightCode_eq]
    let hbase := (weighted_base_planar binary mark g hg).1
    rw [totalEvaluation_valid M (extendedUnaries U D) (fun _ => 1)
      (withDomains (unaryTypes := ut) (weightBase binary mark g) (fun _ => tag))
      (withDomains_valid _ hbase _),
      totalEvaluation_valid
        (fun (_ : Fin 1) i j => M binary (e i).val (e j).val)
        (fun l : Fin 0 => l.elim0) (fun i => U mark (e i).val) g hg.1,
      evaluate_constantDomain (weightBase binary mark g) hbase M U D tag]
    have hrelabeled : (g.relabelBinary (finTable ρ)).Valid bt ut :=
      relabeled_valid ρ g hg.1
    have expanded :
        (weightBase binary mark g).evaluate hbase M U (indicator (D tag)) =
          (g.relabelBinary (finTable ρ)).evaluate hrelabeled M U
            (fun i => indicator (D tag) i * (U mark i) ^ 1) :=
      evaluate_momentTransform mark 1
        (g.relabelBinary (finTable ρ)) hrelabeled M U (indicator (D tag)) hbase
    rw [expanded]
    let promoted : g.Valid 1 ut := ⟨hg.1.1, by simp [unaries_nil g hg.1]⟩
    rw [evaluate_relabelBinary g promoted ρ M U]
    simp only [pow_one]
    have hweight : weight = fun i => indicator S i * U mark i := by
      funext i
      by_cases active : U mark i = 0
      · simp [weight, active]
      · simp [weight, indicator, S, active]
    have forget :
        g.evaluate promoted (M ∘ ρ) U weight =
          g.evaluate hg.1 (fun _ : Fin 1 => M binary) Fin.elim0 weight := by
      simp only [evaluate, ρ, unaries_nil g hg.1, List.map_nil,
        List.prod_nil, mul_one]
      rfl
    rw [show (fun i => indicator (D tag) i * U mark i) = weight from rfl, forget, hweight]
    rw [evaluate_weighted_subset_colors g hg.1 (M binary) (U mark) S]
    have reindex := evaluate_color_equiv (show Fin count ≃ S from e) g hg.1
      (fun (_ : Fin 1) (i j : S) => M binary i.val j.val)
      (fun l : Fin 0 => l.elim0) (fun i : S => U mark i.val)
    have noLabels :
        (fun (l : Fin 0) (i : Fin count) => (l.elim0 : S → K) (e i)) =
          (Fin.elim0 : Fin 0 → Fin count → K) := by
      funext l
      exact l.elim0
    exact (by simpa only [noLabels] using reindex.symm)

end PlanarHom.Complexity.MixedCode
