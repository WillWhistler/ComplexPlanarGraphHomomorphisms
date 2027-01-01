module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRecordHistory
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount

/-!
# Marginal structure from a closed record family

A family may contain functions of unbounded arity. Its closure under
products, identifications and last-coordinate sums allows each finite
selection to be treated as a finite weighted language for structural
purposes. Compactness on the finite alphabet gives one common
Mal'tsev operation for all support and row-ray relations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement
open scoped BigOperators

variable {d : ℕ}

/-- Weighted functions on the common alphabet, with the literal
closure operations used for support tests and suffix marginals. -/
structure ClosedRecordFamily (P : Presentation d) where
  functions : (n : ℕ) → Set ((Fin n → Fin d) → P.K)
  one : ∀ n, (fun _ => 1) ∈ functions n
  mul : ∀ {n f g}, f ∈ functions n → g ∈ functions n → (fun a => f a * g a) ∈ functions n
  reindex : ∀ {n m f}, f ∈ functions n → (index : Fin n → Fin m) →
    (fun a => f (a ∘ index)) ∈ functions m
  sumLast : ∀ {n f}, f ∈ functions (n + 1) → (fun a => ∑ c : Fin d, f (Fin.snoc a c)) ∈ functions n

namespace ClosedRecordFamily

variable (P : Presentation d) (family : ClosedRecordFamily P)

local notation "Member" => Σ n : ℕ, {f : (Fin n → Fin d) → P.K // f ∈ family.functions n}
local notation "RowMember" => Σ n : ℕ, {f : (Fin (n + 1) → Fin d) → P.K // f ∈ family.functions (n + 1)}
local notation "FiniteFrame" => Set.Finite (projectiveRay P.K '' family.functions (d * d))

private def selectedLanguage (items : List Member) : WeightedLanguage P.K d where
  signatureCount := items.length
  arity i := (items.get i).1
  signature i := (items.get i).2.val

private theorem selectedLanguage_realizes (items : List Member) (item : Member) (member : item ∈ items) :
    NonplanarRealizable (selectedLanguage P family items) item.1 item.2.val := by
  obtain ⟨index, read⟩ := List.mem_iff_get.mp member
  let L := selectedLanguage P family items
  have actual : (fun t : Member => NonplanarRealizable L t.1 t.2.val) (items.get index) :=
    NonplanarRealizable.generator (L := L) index
  exact read ▸ actual

private theorem selectedLanguage_mem (items : List Member)
    {n f} (realized : NonplanarRealizable (selectedLanguage P family items) n f) :
    f ∈ family.functions n := by
  induction realized with
  | generator label => exact (items.get label).2.property
  | one n => exact family.one n
  | mul _ _ first second => exact family.mul first second
  | reindex _ index mem => exact family.reindex mem index
  | sumLast _ mem => exact family.sumLast mem

private theorem selectedLanguage_finiteFrame (items : List Member) (finite : FiniteFrame) :
    (selectedLanguage P family items).FiniteFrameAt (d * d) := by
  apply finite.subset
  intro r member
  change ∃ f, NonplanarRealizable (selectedLanguage P family items) (d * d) f ∧ projectiveRay P.K f = r at member
  obtain ⟨f, h, rfl⟩ := member
  exact ⟨f, selectedLanguage_mem P family items h, rfl⟩

private def predicateArity : Member ⊕ RowMember → ℕ
  | .inl item => item.1
  | .inr item => item.1 + item.1

private def predicate : (item : Member ⊕ RowMember) → (Fin (predicateArity P family item) → Fin d) → Prop
  | .inl item => fun a => item.2.val a ≠ 0
  | .inr item => NonplanarNonzeroRowRayRelation P item.2.val

private def generator : Member ⊕ RowMember → Member
  | .inl item => item
  | .inr item => ⟨item.1 + 1, item.2⟩

/-- One operation preserves both ordinary support and the relation
of lying on the same nonzero row ray, at every arity of the family. -/
theorem exists_commonMalTsev (finite : FiniteFrame) :
    ∃ op : Fin d → Fin d → Fin d → Fin d, IsMalTsev op ∧
      (∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.functions n →
        PreservesRelation op (fun a => f a ≠ 0)) ∧
      (∀ n (f : (Fin (n + 1) → Fin d) → P.K), f ∈ family.functions (n + 1) →
        PreservesRelation op (NonplanarNonzeroRowRayRelation P f)) := by
  classical
  obtain ⟨op, malTsev, preserves⟩ :=
    commonMalTsev_of_finite_sublanguages (predicateArity P family) (predicate P family)
      (fun selected => by
        let items := selected.toList.map (generator P family)
        let L := selectedLanguage P family items
        have hfinite := selectedLanguage_finiteFrame P family items finite
        obtain ⟨op, hm, pp⟩ := (L.finite_type_structural_certificate P hfinite).commonMalTsev
        refine ⟨op, hm, ?_⟩
        intro item member
        have used : generator P family item ∈ items :=
          List.mem_map.mpr ⟨item, Finset.mem_toList.mpr member, rfl⟩
        have language := selectedLanguage_realizes P family items (generator P family item) used
        cases item with
        | inl item =>
            exact pp item.1 _ (NonplanarPPRelation.support language)
        | inr item =>
            exact pp (item.1 + item.1) _ (language.nonzeroRowRayRelation_pp P L hfinite))
  exact ⟨op, malTsev, (fun n f mem => preserves (.inl ⟨n, f, mem⟩)),
    (fun n f mem => preserves (.inr ⟨n, f, mem⟩))⟩

/-- The paid evaluator keeps at most one nonzero class for each
letter of the fixed domain at every marginal split. -/
theorem nonzeroRowRaySet_card_le (finite : FiniteFrame) {n : ℕ}
    (f : (Fin (n + 1) → Fin d) → P.K) (mem : f ∈ family.functions (n + 1)) :
    (nonplanarNonzeroRowRaySet P f).card ≤ d := by
  let item : Member := ⟨n + 1, f, mem⟩
  have actual := selectedLanguage_realizes P family [item] item (List.mem_cons_self)
  exact actual.nonzeroRowRaySet_card_le P (selectedLanguage P family [item])
    (selectedLanguage_finiteFrame P family [item] finite)

end ClosedRecordFamily

variable {Context : Type} (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)

local notation "P" => F.toMatrixValuePresentation d

variable (family : ClosedRecordFamily (F.toMatrixValuePresentation d))

set_option backward.isDefEq.respectTransparency false in
private theorem recordMarginal_mem
    (base : ∀ source, (fun tuple : Fin (arity source) → Fin d => entry.run (source, List.ofFn tuple)) ∈
      family.functions (arity source))
    (source : Context) (suffix live : ℕ) (aligned : live + suffix = arity source) :
    entryMarginalFunction (t := live) (fun a => entry.run (source, a)) suffix ∈ family.functions live := by
  induction suffix generalizing live with
  | zero =>
      simp only [Nat.add_zero] at aligned
      subst live
      exact base source
  | succ suffix ih =>
      have higher := ih (live + 1) (by omega)
      have mem : sumLastRow P (entryMarginalFunction (t := live + 1) (fun a => entry.run (source, a)) suffix) ∈
          family.functions live := family.sumLast higher
      have same := funext (sumLastRow_entryMarginalFunction (t := live) P
        (fun a => entry.run (source, a)) suffix)
      rw [same] at mem
      exact mem

/-- A common operation on a closed family preserves the marginal
supports and row relations. The same operation can also be used on
the other members of the family while building the base witness. -/
theorem RecordMarginalStructure.of_closedFamily
    (finite : (projectiveRay (P).K '' family.functions (d * d)).Finite)
    (base : ∀ source, (fun tuple : Fin (arity source) → Fin d => entry.run (source, List.ofFn tuple)) ∈
      family.functions (arity source))
    (op : Fin d → Fin d → Fin d → Fin d)
    (support : ∀ n (f : (Fin n → Fin d) → (P).K), f ∈ family.functions n →
      PreservesRelation op (fun a => f a ≠ 0))
    (pairs : ∀ n (f : (Fin (n + 1) → Fin d) → (P).K), f ∈ family.functions (n + 1) →
      PreservesRelation op (NonplanarNonzeroRowRayRelation P f)) :
    RecordMarginalStructure F contextBits op entry arity := by
  have mem := recordMarginal_mem F contextBits entry arity family base
  exact ⟨fun source live suffix aligned => support live _ (mem source suffix live aligned),
    fun source rows suffix aligned => ClosedRecordFamily.nonzeroRowRaySet_card_le P family finite _
      (mem source suffix (rows + 1) aligned),
    fun source rows suffix aligned => pairs rows _ (mem source suffix (rows + 1) aligned)⟩

end SymPlGH.Problem.CaiChen
