module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivEncodedSource
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product
public import SymPlGH.Encoding.Subtype

/-!
# Encoded singleton-pinned two-equivalence sources

The two equality graph words retain their checked common variable count.
Singleton pins are framed triples of a variable, row label and column
label; diagonal marks are a separate framed variable list. Range proofs
are erased by the source encoding. Duplicate and conflicting pins remain
distinct physical list entries.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH

/-- A pin word stores a variable index followed by its row and column
labels, all as ordinary binary naturals. -/
abbrev RawPinWord := ℕ × (ℕ × ℕ)

/-- The physical fields of a pinned two-equivalence instance. -/
abbrev RawPinnedTwoEquivCode :=
  TwoEquivCode × (List RawPinWord × List ℕ)

/-- Every stored index is within the declared variable count and the
fixed rectangular label domain. -/
def RawPinnedTwoEquivCode.Valid (k l : ℕ)
    (raw : RawPinnedTwoEquivCode) : Prop :=
  (∀ pin ∈ raw.2.1,
    pin.1 < raw.1.val.1.val.variableCount ∧
      pin.2.1 < k ∧ pin.2.2 < l) ∧
  (∀ vertex ∈ raw.2.2,
    vertex < raw.1.val.1.val.variableCount)

/-- A pinned source with erased range certificates. -/
abbrev PinnedTwoEquivCode (k l : ℕ) :=
  {raw : RawPinnedTwoEquivCode // raw.Valid k l}

/-- Read the in-range singleton pins from the physical triple list. -/
def PinnedTwoEquivCode.pins
    {k l : ℕ} (source : PinnedTwoEquivCode k l) :
    List (Fin source.val.1.val.1.val.variableCount ×
      (Fin k × Fin l)) :=
  source.val.2.1.attach.map fun pin =>
    (⟨pin.val.1, (source.property.1 pin.val pin.property).1⟩,
      (⟨pin.val.2.1,
          (source.property.1 pin.val pin.property).2.1⟩,
       ⟨pin.val.2.2,
          (source.property.1 pin.val pin.property).2.2⟩))

/-- Read the in-range diagonal marks from the physical variable list. -/
def PinnedTwoEquivCode.diagonal
    {k l : ℕ} (source : PinnedTwoEquivCode k l) :
    List (Fin source.val.1.val.1.val.variableCount) :=
  source.val.2.2.attach.map fun vertex =>
    ⟨vertex.val,
      source.property.2 vertex.val vertex.property⟩

/-- Self-delimiting encoding of one raw pin word. -/
def rawPinWordBitEncoding : BitEncoding RawPinWord :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- The physical fields have a fixed, self-delimiting product and
framed-list encoding. -/
noncomputable def rawPinnedTwoEquivCodeBitEncoding :
    BitEncoding RawPinnedTwoEquivCode :=
  prodBitEncoding twoEquivCodeBitEncoding
    (prodBitEncoding
      (listBitEncoding rawPinWordBitEncoding)
      (listBitEncoding natBitEncoding))

/-- The checked source uses exactly the bits of its physical fields. -/
noncomputable def pinnedTwoEquivCodeBitEncoding
    (k l : ℕ) : BitEncoding (PinnedTwoEquivCode k l) :=
  BitEncoding.restrict rawPinnedTwoEquivCodeBitEncoding
    (RawPinnedTwoEquivCode.Valid k l)

/-- The encoding encodes the underlying raw code. -/
@[simp] theorem pinnedTwoEquivCodeBitEncoding_encode
    {k l : ℕ} (source : PinnedTwoEquivCode k l) :
    (pinnedTwoEquivCodeBitEncoding k l).encode source =
      rawPinnedTwoEquivCodeBitEncoding.encode source.val :=
  rfl

end SymPlGH.Problem.GraphMatrix
