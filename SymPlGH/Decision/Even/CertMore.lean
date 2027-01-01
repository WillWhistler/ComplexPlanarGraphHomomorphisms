module

public import SymPlGH.Decision.Even.CertHad
public import SymPlGH.Decision.Even.CertValid

/-!
# The roles of the slots of an even certificate and the identities of (Theorem 42.1)

Theorem 42.1 (the four groups of equations) with Section 42. The second
further identity of a shape carries, like the header, the number of its **roles** (`EvenRoles`): for every
old letter its dimension, the slots of the passages of the two strands through it and through its dual, and
the sources of its path; the literal unit columns of each letter dimension; the slot of the Hadamard matrix
`H`; the slots of the crossings at the sources; the coupons (states on words, stored as columns, with the
strands for which they are natural); and the decoders (`q × dim Z` matrices, with their shore). The identities
of Theorem 42.1 for these data (`roleIds`) are the further identities that the even checks require
(`moreOf`); when the roles are ill formed (`rolesOK` fails), `moreOf` requires an identity that does not
evaluate, so no sentence holds.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct

/-- A letter: `(dimension, P_L, Q_L, P_R, Q_R, first source, last source)`, `P` through the letter and `Q`
through its dual. -/
abbrev RoleLetter := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
/-- A coupon: `(label, word, column slot, natural for A_L, natural for A_R)`. -/
abbrev RoleCoupon := ℕ × List (ℕ × Bool) × ℕ × Bool × Bool
/-- A decoder: `(label, shore, word, slot)`. -/
abbrev RoleDecoder := ℕ × Bool × List (ℕ × Bool) × ℕ
/-- **The roles of an even certificate**: letters, unit columns per dimension, the Hadamard slot, the crossing
slots of the sources, coupons and decoders. -/
abbrev EvenRoles := List RoleLetter × List (ℕ × List ℕ) × ℕ × List ℕ × List RoleCoupon × List RoleDecoder

namespace EvenRoles
variable (R : EvenRoles)
/-- The letter roles. -/
def letters : List RoleLetter := R.1
/-- The unit roles. -/
def units : List (ℕ × List ℕ) := R.2.1
/-- The `h` slot. -/
def hslot : ℕ := R.2.2.1
/-- The crossing slots. -/
def cross : List ℕ := R.2.2.2.1
/-- The coupon roles. -/
def coupons : List RoleCoupon := R.2.2.2.2.1
/-- The decoder roles. -/
def decoders : List RoleDecoder := R.2.2.2.2.2
/-- The letter record of a table letter. -/
def letter (x : ℕ) : RoleLetter := R.letters.getD x default
/-- The dimension of a table letter. -/
def dim (x : ℕ) : ℕ := (R.letter x).1
/-- The passage slot of an oriented letter for the strand `A_L` (`false`) or `A_R` (`true`). -/
def slot (s : Bool) (a : Letter) : ℕ :=
  match s, a.2 with
  | false, false => (R.letter a.1).2.1
  | false, true => (R.letter a.1).2.2.1
  | true, false => (R.letter a.1).2.2.2.1
  | true, true => (R.letter a.1).2.2.2.2.1
/-- The unit columns of a dimension. -/
def unitSlots (d : ℕ) : ℕ → ℕ := fun a => ((R.units.find? fun e => e.1 = d).map Prod.snd).getD [] |>.getD a 0
/-- The crossing slot of a source. -/
def crossSlot (src : ℕ) : ℕ := R.cross.getD src 0
end EvenRoles

/-- The number carried by the second further identity of a shape. -/
def header2 (s : Shape) : ℕ :=
  match s.extra.getD 1 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The roles read from a shape.** -/
def rolesOf (s : Shape) : EvenRoles := (Encodable.decode (α := EvenRoles) (header2 s)).getD default

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles)

/-- The unit columns of length `q` and `q²` of the augmented shape. -/
def uq (a : ℕ) : ℕ := unitP s lay a
/-- The unit slot of piece `a`. -/
def uqq (a : ℕ) : ℕ := unitPP s lay a

/-- **The identities of Theorem 42.1 for the roles.** -/
def roleIds : List (List MTok × List MTok) :=
  let q := lay.P
  let u := uq s lay
  let v := uqq s lay
  (R.letters.flatMap fun e =>
    let d := e.1
    let w := R.unitSlots d
    magicIds d e.2.1 q u ++ magicIds d e.2.2.1 q u ++ magicIds d e.2.2.2.1 q u ++ magicIds d e.2.2.2.2.1 q u ++
    mateIds d e.2.1 e.2.2.1 q u w ++ mateIds d e.2.2.2.1 e.2.2.2.2.1 q u w ++
    cubeIds d q u v e.2.1 e.2.2.2.1 (R.crossSlot e.2.2.2.2.2.1) (R.crossSlot e.2.2.2.2.2.2)) ++
  hadIds q R.hslot u ++ crossIds q R.hslot (R.crossSlot 1) u v ++
  (R.coupons.flatMap fun c =>
    (if c.2.2.2.1 then natIds (q := q) (u := u) (lettersOf R.dim (R.slot false) c.2.1) c.2.2.1 else []) ++
    (if c.2.2.2.2 then natIds (q := q) (u := u) (lettersOf R.dim (R.slot true) c.2.1) c.2.2.1 else [])) ++
  (R.decoders.flatMap fun D =>
    ownIds (q := q) (u := u) (lettersOf R.dim (R.slot D.2.1) D.2.2.1) D.2.2.2 ++
    if D.2.1 then oppIdsR q u v (R.crossSlot 1) D.2.2.2 (lettersOf R.dim (R.slot false) D.2.2.1)
    else oppIdsL q u v (R.crossSlot 1) D.2.2.2 (lettersOf R.dim (R.slot true) D.2.2.1))

/-- An identity that does not evaluate: a product of nothing. -/
def badId : List MTok × List MTok := ([(2, 0, 0)], [(2, 0, 0)])

/-- A slot of the shape holds the literal unit column `e_a` of length `d`. -/
def unitSlotB (k d a : ℕ) : Bool :=
  decide (k < s.mats.length) && decide (s.mats.getD k (0, 0, none) = (d, 1, some (unitLit d a)))

/-- A slot of the shape has the given sizes. -/
def slotSizeB (k r c : ℕ) : Bool := decide (k < s.mats.length) && decide (s.rows k = r) && decide (s.cols k = c)

/-- **The roles are well formed**: positive colours, the slots of the passages, crossings, `H`, coupons and
decoders are old slots of their sizes, and the unit columns of every letter dimension are literal. -/
def rolesOK : Bool :=
  let q := lay.P
  decide (0 < q) &&
  R.letters.all (fun e => slotSizeB s e.2.1 (e.1 * q) (q * e.1) && slotSizeB s e.2.2.1 (e.1 * q) (q * e.1) &&
    slotSizeB s e.2.2.2.1 (e.1 * q) (q * e.1) && slotSizeB s e.2.2.2.2.1 (e.1 * q) (q * e.1) &&
    (List.range e.1).all (fun a => unitSlotB s (R.unitSlots e.1 a) e.1 a) &&
    slotSizeB s (R.crossSlot e.2.2.2.2.2.1) (q * q) (q * q) && slotSizeB s (R.crossSlot e.2.2.2.2.2.2) (q * q) (q * q)) &&
  slotSizeB s R.hslot q q && slotSizeB s (R.crossSlot 1) (q * q) (q * q) &&
  R.coupons.all (fun c => slotSizeB s c.2.2.1 (dimsOf R.dim c.2.1).prod 1 && c.2.1.all fun a => decide (a.1 < R.letters.length)) &&
  R.decoders.all (fun D => slotSizeB s D.2.2.2 q (dimsOf R.dim D.2.2.1).prod && D.2.2.1.all fun a => decide (a.1 < R.letters.length))

/-- **The further identities required of an even certificate** (Theorem 42.1). -/
def moreOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if rolesOK s lay (rolesOf s) then roleIds s lay (rolesOf s) else [badId]

end SymPlGH.Decision.Even.Cert
