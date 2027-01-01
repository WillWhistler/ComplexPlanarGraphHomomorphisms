module

public import SymPlGH.Paper.Section14RecordFormsNodes

/-!
# The operations of a kit on base-vector forms (proof of Lemma 14.23, `Boxes`)

The rules for the base-vector forms of the record (rotation and juxtaposition) take, from the kit, maps of the system
with their constants. `KitFormOps` collects them, each law universal in the wires and the strings:

* **rotation**: for a bank wire `b` of a side and a string `Q` of listed wire types, the wire `rotWire s Q b` whose
  base vector the transport of `Q` (`K.transport Q (rotWire s Q b) rotInv`, from `rotWire s Q b` followed by `Q` to `Q`
  followed by `b`) carries across `Q` to the constant `rotC s Q b` times the base vector of `b`; the transport is a
  generated map natural for both passages; the fixed scalar `rotConst R L Q` is the inverse of the product of the
  constants of the present sides (an absent side has the constant `1` and the identity for its transport);
* **juxtaposition**: for four optional bank wires `R₁`, `L₁`, `R₂`, `L₂` (of the right, left, right and left side), the
  gathered wires `gatherR`, `gatherL`, the label `gatherTag` of the gather map, a fixed map of the kit from the base
  vectors of the gathered wires to those of the four, sending them to the constant `gatherC` times the four, natural
  and generated, and the fixed scalar `gatherConst` with the inverse constant.
  The gathering of a single wire keeps it, with the constant `1` (`gather_one`); its label is `holdTag`.

Proof of Lemma 14.23 (`Boxes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-- The string of the base vectors of two optional wires, the right one first, in the letters of the kit. -/
def RecordKit.baseWordOf (K : RecordKit) (R L : Option ℕ) : Word := R.toList.map K.wire ++ L.toList.map K.wire

/-- The value of a fixed map of the kit between two strings. -/
def RecordKit.fixedVal (K : RecordKit) (t : ℕ) (U V : Word) : NVal := ⟨U, V, K.A.coupon t U V⟩

/-- An optional wire of a bank. -/
def OptBank (bank : Bool → ℕ → Prop) (s : Bool) (o : Option ℕ) : Prop := ∀ b ∈ o, bank s b

/-- The optional right wire of a single wire `b` of the side `s`. -/
def holdR (s : Bool) (b : ℕ) : Option ℕ := if s then some b else none

/-- The optional left wire of a single wire `b` of the side `s`. -/
def holdL (s : Bool) (b : ℕ) : Option ℕ := if s then none else some b

/-- **The operations of the kit `K` on base-vector forms**, for the open kit `Kt`, the listed letters `letters`, the
bank wires `bank s` of each side and the class `Gen` of the generated maps. -/
structure KitFormOps (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (bank : Bool → ℕ → Prop)
    (Gen : NVal → Prop) where
  /-- The base vector of a bank wire `b` goes from the empty string to the wire. -/
  base_src : ∀ s b, bank s b → (K.base b).src = []
  base_tgt : ∀ s b, bank s b → (K.base b).tgt = [K.wire b]
  /-- The label of the fixed tensor of the base vector of a bank wire. -/
  baseTag : ℕ → ℕ
  /-- The fixed tensor at `baseTag b` is the base vector of `b` at the valid index lists. -/
  base_fixed : ∀ s b, bank s b → ∀ o i, Valid K.A.dim [K.wire b] o → Valid K.A.dim [] i →
    (K.fixedVal (baseTag b) [] [K.wire b]).f o i = (K.base b).f o i
  /-- The label of the number `1` on the empty string (the boxes contain it). -/
  unitTag : ℕ
  unit_fixed : (K.fixedVal unitTag [] []).f [] [] = 1
  /-- The index of the fixed scalar of the number of colours (the value of an empty closed tree). -/
  qConst : ℕ
  q_const : K.const qConst = (Kt.q : ℂ)
  arity_pos : 1 ≤ K.arity
  /-- The fixed maps of the kit stand at six letters (the gathering of two forms with their wires). -/
  arity_six : 6 ≤ K.arity
  /-- The wire carried across `Q` to the bank wire `b` of the side `s`. -/
  rotWire : Bool → Word → ℕ → ℕ
  /-- The orientation flag of the transport node of a rotation. -/
  rotInv : Bool
  /-- The constant of the transport of `Q` at the wire `b` of the side `s`. -/
  rotC : Bool → Word → ℕ → ℂ
  /-- The index of the fixed scalar of a rotation with the wires `R`, `L` across `Q`. -/
  rotConst : Option ℕ → Option ℕ → Word → ℕ
  rotWire_bank : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q → bank s (rotWire s Q b)
  rotC_ne : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q → rotC s Q b ≠ 0
  rot_src : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q →
    (K.transport Q (rotWire s Q b) rotInv).src = [K.wire (rotWire s Q b)] ++ Q
  rot_tgt : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q →
    (K.transport Q (rotWire s Q b) rotInv).tgt = Q ++ [K.wire b]
  /-- **The carrying law of a transport** in the shape of `rotG_sends`. -/
  rot_sends : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q →
    SendsM K.A.dim (K.transport Q (rotWire s Q b) rotInv) ((K.base (rotWire s Q b)).tensor (identVal Q))
      (NVal.smul (rotC s Q b) ((identVal Q).tensor (K.base b)))
  rot_natural : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q →
    NaturalVal Kt (K.transport Q (rotWire s Q b) rotInv)
  rot_gen : ∀ s Q b, bank s b → MagicBlocks.OnWord letters Q → Gen (K.transport Q (rotWire s Q b) rotInv)
  /-- The fixed scalar of a rotation: the inverse of the product of the constants of the present sides. -/
  rot_const : ∀ R L Q, OptBank bank true R → OptBank bank false L → MagicBlocks.OnWord letters Q →
    K.const (rotConst R L Q) = ((R.elim 1 (rotC true Q)) * (L.elim 1 (rotC false Q)))⁻¹
  /-- The gathered wires and the label, the constant and the index of the fixed scalar of a gather map. -/
  gatherR : Option ℕ → Option ℕ → Option ℕ → Option ℕ → Option ℕ
  gatherL : Option ℕ → Option ℕ → Option ℕ → Option ℕ → Option ℕ
  gatherTag : Option ℕ → Option ℕ → Option ℕ → Option ℕ → ℕ
  gatherC : Option ℕ → Option ℕ → Option ℕ → Option ℕ → ℂ
  gatherConst : Option ℕ → Option ℕ → Option ℕ → Option ℕ → ℕ
  gather_bankR : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ → OptBank bank true (gatherR R₁ L₁ R₂ L₂)
  gather_bankL : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ → OptBank bank false (gatherL R₁ L₁ R₂ L₂)
  gatherC_ne : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ → gatherC R₁ L₁ R₂ L₂ ≠ 0
  gather_const : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ → K.const (gatherConst R₁ L₁ R₂ L₂) = (gatherC R₁ L₁ R₂ L₂)⁻¹
  /-- **The gathering law** in the shape of `formSound_juxt`. -/
  gather_sends : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ →
    SendsM K.A.dim (K.fixedVal (gatherTag R₁ L₁ R₂ L₂) (K.baseWordOf (gatherR R₁ L₁ R₂ L₂) (gatherL R₁ L₁ R₂ L₂))
        (K.baseWordOf R₁ L₁ ++ K.baseWordOf R₂ L₂))
      (K.baseOf (gatherR R₁ L₁ R₂ L₂) (gatherL R₁ L₁ R₂ L₂))
      (NVal.smul (gatherC R₁ L₁ R₂ L₂) ((K.baseOf R₁ L₁).tensor (K.baseOf R₂ L₂)))
  gather_natural : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ →
    NaturalVal Kt (K.fixedVal (gatherTag R₁ L₁ R₂ L₂) (K.baseWordOf (gatherR R₁ L₁ R₂ L₂) (gatherL R₁ L₁ R₂ L₂))
      (K.baseWordOf R₁ L₁ ++ K.baseWordOf R₂ L₂))
  gather_gen : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
    OptBank bank false L₂ →
    Gen (K.fixedVal (gatherTag R₁ L₁ R₂ L₂) (K.baseWordOf (gatherR R₁ L₁ R₂ L₂) (gatherL R₁ L₁ R₂ L₂))
      (K.baseWordOf R₁ L₁ ++ K.baseWordOf R₂ L₂))
  /-- **The gathering of a single wire** keeps the wire, with the constant `1`. -/
  gather_one : ∀ s b, bank s b → gatherR (holdR s b) (holdL s b) none none = holdR s b ∧
    gatherL (holdR s b) (holdL s b) none none = holdL s b ∧ gatherC (holdR s b) (holdL s b) none none = 1

/-- **The label of the gathering of a single wire** `b` of the side `s`: a fixed map from the base vector of `b` to
itself. -/
def KitFormOps.holdTag {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (b : ℕ) : ℕ :=
  ops.gatherTag (holdR s b) (holdL s b) none none

end SymPlGH.Paper.Section14Record
