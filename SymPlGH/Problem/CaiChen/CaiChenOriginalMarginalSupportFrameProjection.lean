module

public import SymPlGH.Problem.CaiChen.CaiChenUnionExpandedFrameSemantic
public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixType
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRayLabelOracle

/-!
Support frames of the original marginal from class states: a cover assigns each printed constituent
a supported marginal class, the union of the class relations is then the support, and the costed
union expansion projects class frames to a support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenOriginalMarginalSupportFrameProjection.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenOriginalMarginalSupportFrameProjection

/-- A printed constituent is assigned one supported marginal class.
The cover condition concerns the classes, not a completed ray table. -/
def OriginalMarginalClassStateCover
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (label : (Fin (originalMarginalPrefixArity P L base) →
      Fin d) → Fin d)
    (states : List (ClassState d))
    (classOf : ClassState d → Fin d) : Prop :=
  ∀ tuple, OriginalMarginalRowSupported P L base tuple →
    ∃ state ∈ states, label tuple = classOf state

/-- Coverage identifies the union of supplied class relations with
the support of this original weighted marginal. -/
theorem originalMarginal_classState_union_eq_support
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (label : (Fin (originalMarginalPrefixArity P L base) →
      Fin d) → Fin d)
    (states : List (ClassState d))
    (classOf : ClassState d → Fin d)
    (hcover : OriginalMarginalClassStateCover
      P L base label states classOf) :
    (fun tuple => ∃ state ∈ states,
      LabelledClassFiber
        (OriginalMarginalRowSupported P L base)
        label (classOf state) tuple) =
      OriginalMarginalRowSupported P L base := by
  funext tuple
  apply propext
  constructor
  · rintro ⟨state, _, hclass⟩
    exact hclass.1
  · intro hsupported
    obtain ⟨state, hstate, hlabel⟩ :=
      hcover tuple hsupported
    exact ⟨state, hstate, hsupported, hlabel⟩

/-- The costed union expansion projects supplied class frames to a
physical support frame for the original marginal. Each constituent
frame and its preservation proof is an independent input resource. -/
theorem originalMarginal_supportFrame_from_classStates
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (label : (Fin (originalMarginalPrefixArity P L base) →
      Fin d) → Fin d)
    (states : List (ClassState d))
    (classOf : ClassState d → Fin d)
    (hcover : OriginalMarginalClassStateCover
      P L base label states classOf)
    (hstates : ∀ state ∈ states,
      state.1.length =
        originalMarginalPrefixArity P L base ∧
      (∀ row ∈ state.2,
        row.length =
          originalMarginalPrefixArity P L base) ∧
      PreservesRelation operation
        (LabelledClassFiber
          (OriginalMarginalRowSupported P L base)
          label (classOf state)) ∧
      MalTsevFrame
        (LabelledClassFiber
          (OriginalMarginalRowSupported P L base)
          label (classOf state))
        (fun tuple => List.ofFn tuple ∈ state.2))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base) :
    MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈
        (unionExpandedFrameProgram d fallback operation).run
          (markers, states)) := by
  let relation : ClassState d →
      (Fin (originalMarginalPrefixArity P L base) →
        Fin d) → Prop :=
    fun state => LabelledClassFiber
      (OriginalMarginalRowSupported P L base)
      label (classOf state)
  have hunion :
      (fun tuple => ∃ state ∈ states, relation state tuple) =
        OriginalMarginalRowSupported P L base :=
    originalMarginal_classState_union_eq_support
      P L base label states classOf hcover
  have hunionPreserves :
      PreservesRelation operation
        (fun tuple => ∃ state ∈ states,
          relation state tuple) := by
    rw [hunion]
    exact hpreserves
  have hframe := unionExpandedFrameRows_isFrame
    fallback operation hmalTsev relation states
    hstates hunionPreserves markers hlen
  rw [unionExpandedFrameProgram_run]
  rw [← hunion]
  exact hframe

end SymPlGH.Problem.CaiChen
