module

public import SymPlGH.Problem.Paid.PaidDiamondSampleModes
public import SymPlGH.Problem.Paid.PaidDiamondSampleQuery
public import SymPlGH.Problem.Paid.PaidDiamondSampleCompanions
public import SymPlGH.Problem.Source.SourceSpectralSampleQuery
public import SymPlGH.Reduction.StructuredFiniteQueryPostprocess
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport

/-!
# The paid stationary quotient chord in the original public field

The only queried graphs are the numbered positive-depth annuli
inside their typed host. A fixed extension holds the mode recovery,
and a costed rational-linear retraction returns the exact class-mean
value in the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.EdgeSubstitution
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.MatrixFamilyInterpolationMachines
open PlanarHom.FixedFieldEncodingTransport
open SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open Filter
open scoped Classical Matrix BigOperators Topology

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

abbrev fieldBits_paidDiamondStationaryQuery (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)
local notation "U" K => extendedUnaries (Fin.elim0 : Fin 0 → Colour → K) Dom

private theorem map_placed_value {b u : ℕ} {E : ExactFieldPresentation} (lift : F.K →+* E.K)
    (M : Fin b → Matrix Colour Colour F.K) (marks : Fin u → Colour → F.K)
    (g : MixedCode) (valid : g.Valid b (u+2)) :
    lift (totalEvaluation M (extendedUnaries marks Dom) (fun _ => 1) g) =
      totalEvaluation (fun i => (M i).map lift)
        (extendedUnaries (fun label c => lift (marks label c)) Dom) (fun _ => 1) g := by
  rw [totalEvaluation_valid _ _ _ _ valid, totalEvaluation_valid _ _ _ _ valid, map_evaluate lift,
    map_extendedUnaries]
  simp only [map_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stationary_from_sample_program {b u : ℕ} (Q : D.PaidQuotientPump tag)
    (positive : 0 < q) (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1)
    (A : Fin b → Matrix Colour Colour F.K) (B : Fin b → Fin 2 → Fin 2 → Prop)
    (marks : Fin u → Colour → F.K) (T : Fin u → Fin 2 → Prop)
    (transform : ℕ → MixedCode → MixedCode)
    (writer : FP PlanarHom.GraphInterpolationQueries.inputEncoding encoding (fun p => transform p.1 p.2))
    (targetGood : MixedCode → Prop) (sampleValue : MixedCode → F.K)
    (payment : StructuredFiniteQuery (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits_paidDiamondStationaryQuery F) (fieldBits_paidDiamondStationaryQuery F)
      (fun g : {g // targetGood g} => sampleValue g.val) (value D.originalPresentation.symmetricBlockPresentation))
    (admitted : ∀ g, EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g →
      ∀ n, 1 ≤ n → targetGood (transform n g))
    (reads : ∀ g, EncodedGraph (appendOne B (fun s t => s = tag ∧ t = tag)) T g →
      ∀ n, 1 ≤ n → sampleValue (transform n g) = totalEvaluation
        (appendOne A (templateInteraction (paidDiamondSample (D.period*period) tag n)
          ![D.nativeTable,Q.ambientTable] (U F.K))) (extendedUnaries marks Dom) (fun _ => 1) g) :
    ∃ classes : Setoid (Fin q × Fin q),
      Tendsto (fun n : ℕ => ((doubleDiamondStep
        (F.complexEmbedding.mapMatrix (Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K))))^[n]) Q.real_table)
        atTop (𝓝 (entryClassMean classes Q.real_table)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis
        (appendOne A (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
        marks (fun _ => 1) Dom
        (appendOne B (fun s t => s = tag ∧ t = tag)) T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits_paidDiamondStationaryQuery F)
            (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨E,f,classes,k,freq,keep,classesTables,_,hzero,compatible,converges,paid,stationary⟩ :=
    Q.exists_paidDiamondSampleModes_withLimit positive width positiveWidth fibres scalar period period_pos hadamard
        torsion
  let embed := f.toRatAlgHom
  let transport := Program.ofPolytime (fieldBits_paidDiamondStationaryQuery F) (fieldBits_paidDiamondStationaryQuery E) f
    (fp_fieldEmbedding F.planarHomBasis E.planarHomBasis embed)
  obtain ⟨ret,inverse,fpRet⟩ := exists_fp_leftInverse F.planarHomBasis E.planarHomBasis
    embed.toLinearMap embed.injective
  let back := Program.ofPolytime (fieldBits_paidDiamondStationaryQuery E) (fieldBits_paidDiamondStationaryQuery F) ret fpRet
  let targets (i j : Colour) := entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)
  let M : Fin (b+1) → Matrix Colour Colour E.K := fun k => (appendOne A targets k).map f
  let tables (m : Fin k) : Matrix Colour Colour E.K := fun i j =>
    classesTables m (D.quotientClass i) (D.quotientClass j)
  let sourcePolicy := appendOne B (fun s t => s = tag ∧ t = tag)
  let sourceGood := EncodedGraph sourcePolicy T
  let liftedMarks (label : Fin u) (c : Colour) := f (marks label c)
  let marked := extendedUnaries liftedMarks Dom
  let answer (g : MixedCode) := f (sampleValue g)
  have valid (g : MixedCode) (legal : sourceGood g) : g.Valid (b+1) (u+2) := (legal.planarValid _ _).1
  have sameOriginal (lifted : Matrix Colour Colour F.K) (w : Fin k → E.K)
      (read : ∀ x y : Dom tag, f (lifted x.val y.val) = ∑ m, w m * tables m x.val y.val)
      (g : MixedCode) (legal : sourceGood g) :
      f (totalEvaluation (appendOne A lifted) (extendedUnaries marks Dom) (fun _ => 1) g) =
        totalEvaluation (spectralLabels M (Fin.last b) tables w) marked (fun _ => 1) g := by
    rw [map_placed_value f _ marks g (valid g legal)]
    apply totalEvaluation_congr_on_domains E.planarHomBasis _ _ liftedMarks
      (fun _ => 1) Dom sourcePolicy T ?_ g legal
    intro label s t atLabel i hi j hj
    revert atLabel
    refine Fin.lastCases ?_ ?_ label
    · intro atLabel
      have exactShore : s = tag ∧ t = tag := by simpa only [sourcePolicy,appendOne_aux] using atLabel
      have left : i ∈ Dom tag := exactShore.1 ▸ hi
      have right : j ∈ Dom tag := exactShore.2 ▸ hj
      rw [appendOne_aux,Matrix.map_apply,read ⟨i,left⟩ ⟨j,right⟩]
      simp only [spectralLabels,↓reduceIte,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    · intro label _
      have original : label.castSucc = label.castAdd 1 := Fin.ext rfl
      have different : label.castAdd 1 ≠ Fin.last b := by
        intro equality
        exact label.isLt.ne (congrArg (fun i : Fin (b+1) => i.val) equality)
      simp only [spectralLabels,ite_eq_right different,M,original,appendOne_old]
  have samples (g : MixedCode) (legal : sourceGood g) (n : ℕ) (pos : 1 ≤ n) :
      answer (transform n g) = g.evaluate (valid g legal) (spectralLabels M (Fin.last b) tables (fun i => freq i^n))
        marked (fun _ => 1) := by
    change f (sampleValue (transform n g)) = _
    rw [reads g legal n pos,← totalEvaluation_valid _ _ _ _ (valid g legal)]
    exact sameOriginal _ _ (fun x y => (paid n x y).symm) g legal
  let recover := certifiedSpectralSampleFiniteQuery E.planarHomBasis M marked (fun _ => 1) (Fin.last b) tables
    freq keep hzero compatible transform writer sourceGood targetGood answer valid admitted samples
  let query := ((payment.postprocessSource transport).comp recover).postprocessSource back
  refine ⟨classes,converges,⟨query.changeSemantics ?_ rfl⟩⟩
  funext g
  change ret (totalEvaluation (spectralLabels M (Fin.last b) tables keep) marked (fun _ => 1) g.val) = _
  have valueRead := sameOriginal targets keep (fun x y => (stationary (D.quotientClass x.val)
    (D.quotientClass y.val)).symm) g.val g.property
  rw [← valueRead]
  have law (z : F.K) : ret (f z) = z := inverse z
  rw [law]

/-- The same stationary chord appends to the entire earlier paid
language, preserving its fields, labels, and permitted incidences. -/
theorem exists_markedJointPaidDiamondStationaryQuery_withLimit {u : ℕ} (Q : D.PaidQuotientPump tag) (positive : 0 < q)
    (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1)
    (marks : Fin u → Colour → F.K) (T : Fin u → Fin 2 → Prop)
    (paid : DomainProductQuery F.planarHomBasis Q.payment.tables marks (fun _ => 1)
      Dom Q.payment.policy T SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits_paidDiamondStationaryQuery F)
      (value D.originalPresentation.symmetricBlockPresentation)) :
    ∃ classes : Setoid (Fin q × Fin q),
      Tendsto (fun n : ℕ => ((doubleDiamondStep
        (F.complexEmbedding.mapMatrix (Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K))))^[n]) Q.real_table)
        atTop (𝓝 (entryClassMean classes Q.real_table)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis
        (appendOne Q.payment.tables (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
        marks (fun _ => 1) Dom
        (appendOne Q.payment.policy (fun s t => s = tag ∧ t = tag)) T
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits_paidDiamondStationaryQuery F)
            (value D.originalPresentation.symmetricBlockPresentation)) := by
  let common := D.period * period
  have commonPositive : 0 < common := Nat.mul_pos D.period_pos period_pos
  let A : Fin 2 → Matrix Colour Colour F.K := ![D.nativeTable,Q.ambientTable]
  let M : Fin (2+Q.payment.count) → Matrix Colour Colour F.K := Fin.addCases A Q.payment.tables
  let B : Fin (2+Q.payment.count) → Fin 2 → Fin 2 → Prop := Fin.addCases (PaidDiamondPolicy tag) Q.payment.policy
  exact stationary_from_sample_program Q positive width positiveWidth fibres scalar period period_pos hadamard torsion
    Q.payment.tables Q.payment.policy marks T (paidMarkedDiamondCompanionSample Q.payment.count u common tag)
    (fp_paidMarkedDiamondCompanionSample Q.payment.count u common commonPositive tag) (EncodedGraph B T)
    (fun g => totalEvaluation M (extendedUnaries marks Dom) (fun _ => 1) g)
        (Q.payment.markedDiamondCompanionBaseQuery marks T paid)
    (fun g legal n _ => paidMarkedDiamondCompanionSample_encoded Q.payment.policy T common commonPositive tag n g legal)
    (fun g legal n _ => by
      rw [paidMarkedDiamondCompanionSample_value Q.payment.policy T common commonPositive tag n g legal
        A Q.payment.tables marks Dom, paidMarkedDiamondSample_value_eq])

/-- The same stationary chord appends to the entire earlier paid
language, preserving its fields, labels, and permitted incidences. -/
theorem exists_jointPaidDiamondStationaryQuery_withLimit (Q : D.PaidQuotientPump tag) (positive : 0 < q)
    (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) :
    ∃ classes : Setoid (Fin q × Fin q),
      Tendsto (fun n : ℕ => ((doubleDiamondStep
        (F.complexEmbedding.mapMatrix (Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K))))^[n]) Q.real_table)
        atTop (𝓝 (entryClassMean classes Q.real_table)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis
        (appendOne Q.payment.tables (fun i j => entryClassMean classes Q.table (D.quotientClass i) (D.quotientClass j)))
        (Fin.elim0 : Fin 0 → Colour → F.K) (fun _ => 1) Dom
        (appendOne Q.payment.policy (fun s t => s = tag ∧ t = tag)) emptyPolicies
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (fieldBits_paidDiamondStationaryQuery F)
            (value D.originalPresentation.symmetricBlockPresentation)) :=
  Q.exists_markedJointPaidDiamondStationaryQuery_withLimit positive width positiveWidth fibres
    scalar period period_pos hadamard torsion Fin.elim0 emptyPolicies Q.payment.access

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
