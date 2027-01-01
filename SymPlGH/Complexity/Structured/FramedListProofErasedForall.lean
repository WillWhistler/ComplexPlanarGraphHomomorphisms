module

public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Encoding.List

/-!
# Erasing pointwise certificates through a framed list

A proof that every element of a framed raw list satisfies a predicate
can be moved to each element without changing any encoded bit. This
lets a standard list host apply a proof-erased typed client to every
entry of a public word while retaining the public source encoding.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

variable {α : Type} (predicate : α → Prop)

/-- Attach a supplied all-elements certificate to every raw entry. -/
def listSubtypeOfForall :
    (values : List α) →
      (∀ value ∈ values, predicate value) →
        List {value : α // predicate value}
  | [], _ => []
  | value :: rest, h =>
      ⟨value, h value (by simp)⟩ ::
        listSubtypeOfForall rest (by
          intro x hx
          exact h x (by simp [hx]))

/-- Forgetting the certificates of the subtype list recovers the original list. -/
@[simp] theorem listSubtypeOfForall_map_val
    (values : List α)
    (h : ∀ value ∈ values, predicate value) :
    (listSubtypeOfForall predicate values h).map Subtype.val =
      values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp only [listSubtypeOfForall, List.map_cons]
      congr 1
      exact ih _

/-- The elementwise proof attachment is byte-for-byte the original
framed list, including all length and separator markers. -/
theorem listSubtypeOfForall_encode
    (encoding : BitEncoding α)
    (values : List α)
    (h : ∀ value ∈ values, predicate value) :
    (listBitEncoding (BitEncoding.restrict encoding predicate)).encode
        (listSubtypeOfForall predicate values h) =
      (listBitEncoding encoding).encode values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      rw [listSubtypeOfForall,
        listBitEncoding_encode_cons,
        listBitEncoding_encode_cons]
      rw [ih]
      simp [framedListElement]

/-- The byte-level identity machine transports the global
all-elements proof into elementwise erased certificates. -/
noncomputable def proofErasedForallListProgram
    (encoding : BitEncoding α) :
    Program
      {values : List α // ∀ value ∈ values, predicate value}
      (List {value : α // predicate value})
      (BitEncoding.restrict (listBitEncoding encoding)
        (fun values => ∀ value ∈ values, predicate value))
      (listBitEncoding (BitEncoding.restrict encoding predicate)) where
  run source := listSubtypeOfForall predicate source.val source.property
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun source :
        {values : List α // ∀ value ∈ values, predicate value} =>
          source.val)
      (function := fun source =>
        listSubtypeOfForall predicate source.val source.property)
      (raw := (Program.identity (listBitEncoding encoding)).outputSize)
    · intro _; rfl
    · intro source
      exact (listSubtypeOfForall_encode predicate encoding
        source.val source.property).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source :
        {values : List α // ∀ value ∈ values, predicate value} =>
          source.val)
      (function := fun source =>
        listSubtypeOfForall predicate source.val source.property)
      (raw := (Program.identity (listBitEncoding encoding)).polytime)
    · intro _; rfl
    · intro source
      exact (listSubtypeOfForall_encode predicate encoding
        source.val source.property).symm

/-- The program sends a certified list to the list of its entries, each with its certificate. -/
@[simp] theorem proofErasedForallListProgram_run
    (encoding : BitEncoding α)
    (source :
      {values : List α // ∀ value ∈ values, predicate value}) :
    (proofErasedForallListProgram predicate encoding).run source =
      listSubtypeOfForall predicate source.val source.property :=
  rfl

end SymPlGH.Complexity.Structured
