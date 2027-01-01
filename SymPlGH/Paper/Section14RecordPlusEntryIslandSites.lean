module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteNodes

/-!
# The island sites of a detached tree (Section 14.10; Lemma 14.37)

The expansion of a detached tree is a list of local tensors with their legs (`wrapUnits`): an occurrence between two
chains of legs, each leg carrying a variable or not (`chainFlags`). The local tensors of the forced coupons `fc` (the
inclusion and the equality tensors of one, two and three legs) carry the label `c₁`; the others are the listed
readouts, in the order of the variables. The island core of the tree is a list of decoders (`decoderUnits`), each an
occurrence read at all its outputs but the last, in the order of its tree.

The island sites (`islandSites`) take the variable of the `m`-th decoder occurrence from the `m`-th listed readout,
and its `o`-th read from the `o`-th output of that readout where that output carries a variable; the other reads are
added. No other variable of the expansion has a source, and only the occurrences of the forced coupons are forced.
With the bank start (`islandSitesB`) the reads on the source legs of the inclusion, the first local tensor, are kept
by the reads of the bank wire before the closure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr)

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- A leg carrying a variable or not: a reader or a selection, or the identity. -/
def legPiece : CExpr S → Bool
  | .read _ => true
  | .select _ => true
  | .identity _ => true
  | _ => false

/-- **A chain of legs**: the identity of a word closing a tensor product of legs. -/
def isLegChain : CExpr S → Bool
  | .identity _ => true
  | .tensor l rest => legPiece l && isLegChain rest
  | _ => false

/-- The legs of a chain that carry a variable. -/
def chainFlags : CExpr S → List Bool
  | .tensor l rest => isReadLeg l :: chainFlags rest
  | _ => []

/-- **A local tensor with its legs**: its coupon and the legs of its source and of its target carrying a variable. -/
abbrev WrapUnit (S : CouponSignature n) := Fin S.coupons × List Bool × List Bool

/-- **The local tensors with their legs of an expression**, in the order of its variables. -/
def wrapUnits : CExpr S → List (WrapUnit S)
  | .comp f g =>
      match f, g with
      | f, .comp (.occ k) g' =>
          if isLegChain f && isLegChain g' then [(k, chainFlags f, chainFlags g')]
          else wrapUnits f ++ wrapUnits (.comp (.occ k) g')
      | f, g => wrapUnits f ++ wrapUnits g
  | .tensor f g => wrapUnits f ++ wrapUnits g
  | _ => []

/-- The number of variables of a local tensor with its legs. -/
def WrapUnit.nVars (u : WrapUnit S) : ℕ := (u.2.1.count true) + 1 + (u.2.2.count true)

/-- **The decoders of an island core**, in the order of its tree: the coupon and the number of reads. -/
def decoderUnits : CExpr S → List (Fin S.coupons × ℕ)
  | .comp f g =>
      match f, g with
      | .select _, .comp (.occ k) (.tensor (.select ls) _) => [(k, ls.length)]
      | f, g => decoderUnits f ++ decoderUnits g
  | .tensor f g => decoderUnits f ++ decoderUnits g
  | _ => []

/-- The forced labels of the variables of the local tensors: `c₁` at the occurrence of a forced coupon. -/
def unitsForced (fc : Fin S.coupons → Bool) (c₁ : Fin d) (U : List (WrapUnit S)) : List (Option (Fin d)) :=
  U.flatMap fun u => List.replicate (u.2.1.count true) none ++ [if fc u.1 then some c₁ else none] ++
    List.replicate (u.2.2.count true) none

/-- The listed readouts among the local tensors, each with the position of its first variable. -/
def readoutUnits (fc : Fin S.coupons → Bool) : ℕ → List (WrapUnit S) → List (ℕ × WrapUnit S)
  | _, [] => []
  | off, u :: U => (if fc u.1 then [] else [(off, u)]) ++ readoutUnits fc (off + u.nVars) U

/-- The position of the variable of the output `o` of a listed readout whose first variable is at `off`, if the output
carries one. -/
def outPos (off : ℕ) (u : WrapUnit S) (o : ℕ) : Option ℕ :=
  if u.2.2.getD o false then some (off + u.2.1.count true + 1 + (u.2.2.take o).count true) else none

/-- The sources of the variables of one decoder with `m` reads, read off a listed readout. -/
def decoderSrc (ru : Option (ℕ × WrapUnit S)) (m : ℕ) : List (Option ℕ) :=
  match ru with
  | some (off, u) => some (off + u.2.1.count true) :: (List.range m).map (outPos off u)
  | none => none :: List.replicate m none

/-- **The island sites** of the expansion `c` of a detached tree and its island core `c'`. -/
def islandSites (fc : Fin S.coupons → Bool) (c₁ : Fin d) (c c' : CExpr S) : List (Option ℕ) × List (Option (Fin d)) :=
  let R := readoutUnits fc 0 (wrapUnits c)
  (((decoderUnits c').zipIdx).flatMap fun dm => decoderSrc R[dm.2]? dm.1.2, unitsForced fc c₁ (wrapUnits c))

/-- **The bank start**: the private sources of the reads on the source legs of the first local tensor, when it is a
forced one (the inclusion of the bank wire); none otherwise. -/
def bankSrc (fc : Fin S.coupons → Bool) : List (WrapUnit S) → List (Option ℕ)
  | u :: _ =>
      if fc u.1 then ((List.range u.2.1.length).filter fun o => u.2.1.getD o false).map
        fun o => some ((u.2.1.take o).count true)
      else []
  | [] => []

/-- **The island sites with the bank start**: the reads of the bank wire before the closure kept from the legs of the
inclusion, then the island sites. -/
def islandSitesB (fc : Fin S.coupons → Bool) (c₁ : Fin d) (c c' : CExpr S) :
    List (Option ℕ) × List (Option (Fin d)) :=
  (bankSrc fc (wrapUnits c) ++ (islandSites fc c₁ c c').1, (islandSites fc c₁ c c').2)

end SymPlGH.Paper.Section14Record
