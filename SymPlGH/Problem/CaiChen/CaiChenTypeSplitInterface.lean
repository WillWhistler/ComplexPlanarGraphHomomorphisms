module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCaiChenCommonOperation

/-!
# Prefix types and the costed label-oracle interface

The first semantic slice of Cai–Chen Lemma 28. A prefix type is the
set of row-class labels attainable by its supported complete
extensions. Type Partition makes a cached type identifiable from one
label. A parent prefix's type is the union of its next-coordinate
child types. The class-label oracle remains an explicit standard-TM2
resource carrying its bit cost; no recursive witness split is hidden
in these definitions.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open scoped BigOperators

/-- A uniform, proof-carrying label query. `Context` can contain a
public CSP code and the already printed higher-level row data. The
program is polynomial-time for all encoded inputs. Correctness is
required only for complete tuples in the indicated support. -/
structure CostedClassLabelOracle
    (Context : Type) (contextEncoding : BitEncoding Context)
    (d : ℕ) (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d) where
  program : Program (Context × List (Fin d)) ℕ
    (prodBitEncoding contextEncoding
      (listBitEncoding (finBitEncoding d)))
    natBitEncoding
  correct : ∀ context tuple,
    support context tuple →
      program.run (context, List.ofFn tuple) =
        (label context tuple).val

/-- The labels of all supported complete tuples extending one
possibly empty list prefix. Unsupported prefixes have empty type. -/
noncomputable def prefixType
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d)) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun classId =>
    ∃ tuple : Fin n → Fin d,
      support tuple ∧
      (List.ofFn tuple).take pre.length = pre ∧
      label tuple = classId

/-- A class lies in the prefix type of `pre` exactly when some supported tuple extending `pre` has
    that label. -/
theorem mem_prefixType_iff
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d)) (classId : Fin d) :
    classId ∈ prefixType support label pre ↔
      ∃ tuple : Fin n → Fin d,
        support tuple ∧
        (List.ofFn tuple).take pre.length = pre ∧
        label tuple = classId := by
  classical
  simp [prefixType]

/-- The equal-or-disjoint form of Type Partition for every pair of
prefixes of the same length. It follows from the checked finite-type
extension-count theorem. -/
def IsPrefixTypePartition
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d) : Prop :=
  ∀ left right : List (Fin d),
    left.length = right.length →
      prefixType support label left =
        prefixType support label right ∨
      Disjoint (prefixType support label left)
        (prefixType support label right)

/-- One supported full extension certifies that its class label
belongs to its prefix's exact type. -/
theorem label_mem_prefixType
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (tuple : Fin n → Fin d)
    (hsupport : support tuple)
    (hprefix :
      (List.ofFn tuple).take pre.length = pre) :
    label tuple ∈ prefixType support label pre := by
  exact (mem_prefixType_iff support label pre
    (label tuple)).2
      ⟨tuple, hsupport, hprefix, rfl⟩

/-- A cached type containing the label of one supported extension
must be the exact type of that prefix. This is the equality test in
Cai–Chen's `ComputeType` and later type lookup. -/
theorem prefixType_eq_of_shared_label
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (left right : List (Fin d))
    (hlength : left.length = right.length)
    (classId : Fin d)
    (hleft : classId ∈ prefixType support label left)
    (hright : classId ∈ prefixType support label right) :
    prefixType support label left =
      prefixType support label right := by
  rcases hpartition left right hlength with
    hequal | hdisjoint
  · exact hequal
  · exact False.elim
      ((Finset.disjoint_left.mp hdisjoint)
        hleft hright)

/-- The parent type is exactly the union of child types over the
next domain value. This includes children with empty type. -/
theorem prefixType_eq_childUnion
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (hlen : pre.length < n) :
    prefixType support label pre =
      (Finset.univ : Finset (Fin d)).biUnion
        (fun value =>
          prefixType support label (pre ++ [value])) := by
  classical
  ext classId
  rw [mem_prefixType_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨tuple, hsupport, hprefix, hlabel⟩
    let value := tuple ⟨pre.length, hlen⟩
    refine ⟨value, Finset.mem_univ _, ?_⟩
    apply (mem_prefixType_iff support label
      (pre ++ [value]) classId).2
    refine ⟨tuple, hsupport, ?_, hlabel⟩
    have htake := List.take_succ_eq_append_getElem
      (l := List.ofFn tuple)
      (i := pre.length)
      (by simpa using hlen)
    simpa [value, hprefix] using htake
  · rintro ⟨value, _, hchild⟩
    obtain ⟨tuple, hsupport, hprefix, hlabel⟩ :=
      (mem_prefixType_iff support label
        (pre ++ [value]) classId).1 hchild
    refine ⟨tuple, hsupport, ?_, hlabel⟩
    have htaken := congrArg
      (List.take pre.length) hprefix
    simpa [List.take_take, List.take_left] using
      htaken

/-- Distinct nonempty types at one prefix length. This is the finite
state alphabet for one level of `ComputeType`. -/
noncomputable def levelTypes
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (length : ℕ) : Finset (Finset (Fin d)) := by
  classical
  exact ((Finset.univ :
    Finset (Fin length → Fin d)).image
      (fun pre => prefixType support label
        (List.ofFn pre))).filter Finset.Nonempty

/-- Equal-or-disjoint types spend at least one distinct domain label
each, so a level has at most `d` nonempty types. This is the finite
combinatorial bound behind the recursive-call budget. -/
theorem levelTypes_card_le_domain
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (length : ℕ) :
    (levelTypes support label length).card ≤ d := by
  classical
  let types := levelTypes support label length
  let pick : {typeSet // typeSet ∈ types} → Fin d :=
    fun selected => selected.val.min'
      ((Finset.mem_filter.mp selected.property).2)
  have hpick (selected : {typeSet // typeSet ∈ types}) :
      pick selected ∈ selected.val := by
    exact Finset.min'_mem _ _
  have hinjective : Function.Injective pick := by
    intro first second hequal
    have hfirstImage : first.val ∈
        (Finset.univ : Finset (Fin length → Fin d)).image
          (fun pre => prefixType support label
            (List.ofFn pre)) :=
      (Finset.mem_filter.mp first.property).1
    have hsecondImage : second.val ∈
        (Finset.univ : Finset (Fin length → Fin d)).image
          (fun pre => prefixType support label
            (List.ofFn pre)) :=
      (Finset.mem_filter.mp second.property).1
    obtain ⟨left, _, hleft⟩ :=
      Finset.mem_image.mp hfirstImage
    obtain ⟨right, _, hright⟩ :=
      Finset.mem_image.mp hsecondImage
    have hsharedLeft : pick first ∈
        prefixType support label (List.ofFn left) := by
      rw [hleft]
      exact hpick first
    have hsharedRight : pick first ∈
        prefixType support label (List.ofFn right) := by
      rw [hright]
      rw [hequal]
      exact hpick second
    have hsame :=
      prefixType_eq_of_shared_label support label
        hpartition (List.ofFn left)
        (List.ofFn right) (by simp)
        (pick first) hsharedLeft hsharedRight
    apply Subtype.ext
    calc
      first.val = prefixType support label
          (List.ofFn left) := hleft.symm
      _ = prefixType support label
          (List.ofFn right) := hsame
      _ = second.val := hright
  have hbound :
      Fintype.card {typeSet // typeSet ∈ types} ≤
        Fintype.card (Fin d) :=
    Fintype.card_le_of_injective pick hinjective
  simpa [types] using hbound

/-- A partial type list stores only genuine types at each level.
Closedness is a separate invariant of the recursive update. -/
def IsPartialTypeList
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (known : Fin (n + 1) →
      Finset (Finset (Fin d))) : Prop :=
  ∀ level, known level ⊆
    levelTypes support label level.val

/-- Forgetting the final coordinates of a prefix can only enlarge
its set of attainable labels. -/
theorem prefixType_subset_take
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d)) (length : ℕ)
    (hle : length ≤ pre.length) :
    prefixType support label pre ⊆
      prefixType support label (pre.take length) := by
  intro classId hclass
  obtain ⟨tuple, hsupport, hpre, hlabel⟩ :=
    (mem_prefixType_iff support label pre classId).1
      hclass
  apply (mem_prefixType_iff support label
    (pre.take length) classId).2
  refine ⟨tuple, hsupport, ?_, hlabel⟩
  have htake := congrArg (List.take length) hpre
  simpa [List.take_take, hle] using htake

/-- Every nonempty type at level `ℓ+1` is contained in the type of
its literal length-`ℓ` parent prefix. -/
theorem levelTypes_succ_parent
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (length : ℕ)
    (child : Finset (Fin d))
    (hchild : child ∈
      levelTypes support label (length + 1)) :
    ∃ parent ∈ levelTypes support label length,
      child ⊆ parent := by
  classical
  have hchildImage :=
    (Finset.mem_filter.mp hchild).1
  have hchildNonempty :=
    (Finset.mem_filter.mp hchild).2
  obtain ⟨pre, _, hpre⟩ :=
    Finset.mem_image.mp hchildImage
  let parentPre : Fin length → Fin d :=
    pre ∘ Fin.castSucc
  have htake : List.ofFn parentPre =
      (List.ofFn pre).take length := by
    apply List.ext_getElem
    · simp
    · intro index hleft hright
      rw [List.getElem_take]
      rw [List.getElem_ofFn]
      rw [List.getElem_ofFn]
      rfl
  let parent := prefixType support label
    (List.ofFn parentPre)
  have hsubset : child ⊆ parent := by
    rw [← hpre]
    simpa only [parent, htake] using
      (prefixType_subset_take support label
        (List.ofFn pre) length (by simp))
  refine ⟨parent, ?_, hsubset⟩
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_image.mpr
      ⟨parentPre, Finset.mem_univ _, rfl⟩
  · obtain ⟨classId, hclass⟩ := hchildNonempty
    exact ⟨classId, hsubset hclass⟩

/-- Immediate successor closure suffices for the paper's full
closed-partial-list invariant. Every actual child type beneath a
known parent is already stored. -/
def IsSuccessorClosedTypeList
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (known : Fin (n + 1) →
      Finset (Finset (Fin d))) : Prop :=
  ∀ level : Fin n,
    ∀ parent ∈ known level.castSucc,
      ∀ child ∈
        levelTypes support label (level.val + 1),
        child ⊆ parent →
          child ∈ known level.succ

/-- Cai–Chen Lemma 29 in successor-closure form: a partial type
list containing the complete root type and closed under actual
children already contains every type at every level. -/
theorem partialTypeList_complete_of_root_closed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (known : Fin (n + 1) →
      Finset (Finset (Fin d)))
    (hpartial : IsPartialTypeList support label known)
    (hclosed : IsSuccessorClosedTypeList
      support label known)
    (hroot : known ⟨0, Nat.zero_lt_succ n⟩ =
      levelTypes support label 0) :
    ∀ level : Fin (n + 1),
      known level =
        levelTypes support label level.val := by
  have hcomplete (length : ℕ) (hle : length ≤ n) :
      known ⟨length, by omega⟩ =
        levelTypes support label length := by
    induction length with
    | zero => exact hroot
    | succ length ih =>
        have hprev : length ≤ n := by omega
        have hlt : length < n := by omega
        have hparentEq := ih hprev
        apply Finset.Subset.antisymm
        · exact hpartial ⟨length + 1, by omega⟩
        · intro child hchild
          obtain ⟨parent, hparent, hsubset⟩ :=
            levelTypes_succ_parent support label
              length child hchild
          have hknown : parent ∈
              known (⟨length, hlt⟩ : Fin n).castSucc := by
            change parent ∈ known ⟨length, by omega⟩
            simpa only [hparentEq] using hparent
          exact hclosed ⟨length, hlt⟩
            parent hknown child hchild hsubset
  intro level
  simpa using hcomplete level.val
    (Nat.lt_succ_iff.mp level.isLt)

end SymPlGH.Problem.CaiChen
