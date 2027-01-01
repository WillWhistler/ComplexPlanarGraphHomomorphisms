module

public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product

/-!
# Encoded record of a completed black leaf
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

/-- The original tip flag and shore, the immutable retired host row,
the retained unbent word address, and the selected inverse bank. -/
abbrev BlackLeafDetachedOwnerReceipt := (ℕ × Bool) × (ℕ × (ℕ × ℕ))

/-- The bit encoding of `BlackLeafDetachedOwnerReceipt`. -/
abbrev blackLeafDetachedOwnerReceiptBits : BitEncoding BlackLeafDetachedOwnerReceipt :=
  prodBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)
    (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- The selected completion, its instruction root, and the ordered
seam and occurrence names used to read the resulting coefficient. -/
abbrev BlackLeafDetachedRecordRoot := BlackLeafDetachedOwnerReceipt × (ℕ × (List ℕ × List ℕ))

/-- The bit encoding of `BlackLeafDetachedRecordRoot`. -/
abbrev blackLeafDetachedRecordRootBits : BitEncoding BlackLeafDetachedRecordRoot :=
  let names := listBitEncoding natBitEncoding
  prodBitEncoding blackLeafDetachedOwnerReceiptBits (prodBitEncoding natBitEncoding (prodBitEncoding names names))

end SymPlGH.Record
