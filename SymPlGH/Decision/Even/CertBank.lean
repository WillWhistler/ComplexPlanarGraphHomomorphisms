module

public import SymPlGH.Decision.Even.CertBase
public import SymPlGH.Decision.Even.CertNF
public import SymPlGH.Decision.Even.CertEntMore
public import SymPlGH.Decision.Even.CertCpnIds
public import SymPlGH.Decision.Even.CertCpnMore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The old operations of the banks

Theorem 42.1, test 4 (for each bank pair on one shore both physical naturality squares of
the product `R` of Lemma 14.20 and `R^*ω_{12} = ω_1 ⊗ ω_2` are checked. For each letter and current
check both squares of the unitary
transport and the identity `β_{X,M}(x ⊗ ω_M) = ω_N ⊗ x` for every input basis vector `x`. Check `ω_M` transparent for
the opposite passage and that the linear dual covector of `ω_{M^∨}` is `ω_M^*` under the specified pairing. Finally
for every bank letter `N` and colour `x` the equality
`h^N_{xx} ω_N = √d_Q (1_N ⊗ (d_{N^∨})_x) coev_N` in `N` is checked, the diagonal reader test), with Section 14; here
also `R(ω_1 ⊗ ω_2) = ω_{12}`, and the inverse transports are stored.

The fifth further identity of a shape carries the number of its **bank roles** (`BankRoles`): the currents of the
banks (shore, table letter, vacuum `ω_M` on `[M]`, vacuum `ω_{M^∨}` on `[M^∨]`), the products `R : M_1 M_2 → M_{12}`
with `R^*` in a second slot, the transports `β : X M → N X` with their inverses, and the diagonal readers (a
current `N`, the decoder of `N^∨`, a `1 × 1` slot `c` with `c² = d_Q`). The identities (`bankIds`) are the
naturality squares (`natMapIds`) of every product, adjoint product, transport and inverse for both strands, the
adjoint, inverse and vacuum identities, the opposite transparency of every vacuum (`natIds` for the other strand),
the pairing `ω_{M^∨}(a) = conj ω_M(a)` (the coordinate pairing `Σ_a e_a ⊗ e_a^∨`), and the diagonal reader test
entry by entry; they are the further identities `bankOf`, with laws `BankLaws` (`bankLaws_of`,
`bankLaws_of_extra`). The further identities also require that the vacua of the normal forms of the coupons are
vacua of currents of the right banks, `ω_B` of R and `ω_A` of L (`vacBankB`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Finset

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **Entries from an identity**: two token expressions of one size with a passing identity agree entrywise. -/
theorem pairAt_entry {X Y : List MTok} {r c : ℕ} {F G : FM} (hX : Ev (fOps mat) rows cols X (r, c, F))
    (hY : Ev (fOps mat) rows cols Y (r, c, G)) (h : PairAt mat rows cols (X, Y)) :
    ∀ i < r, ∀ j < c, F i j = G i j := by
  intro i hi j hj
  have := congrFun (congrFun (pairAt_eq hX hY h) i) j
  simpa [fbox, hi, hj] using this

/-- A slot token evaluates to the matrix of the slot when the slot has the given dimensions. -/
theorem ev_slotS {k r c : ℕ} (hk : rows k = r ∧ cols k = c) : Ev (fOps mat) rows cols (slotTok k) (r, c, mat k) := by
  have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) k
  rwa [hk.1, hk.2] at this

/-- A current: `(shore, oriented table letter M, vacuum slot ω_M, index of the dual current M^∨)`. -/
abbrev BankCur := Bool × Letter × ℕ × ℕ
/-- A product: `(current 1, current 2, current 12, R slot, R^* slot)` (indices of currents). -/
abbrev BankProd := ℕ × ℕ × ℕ × ℕ × ℕ
/-- A transport: `(oriented letter X, current M, current N, β slot, β⁻¹ slot)`. -/
abbrev BankTrans := Letter × ℕ × ℕ × ℕ × ℕ
/-- A diagonal reader: `(current N, index of the decoder of N^∨)`. -/
abbrev BankReader := ℕ × ℕ
/-- **The bank roles**: currents, products, transports, diagonal readers, and the reader constants
`((c_L, c_L⁻¹), (c_R, c_R⁻¹))` of the two shores. -/
abbrev BankRoles := List BankCur × List BankProd × List BankTrans × List BankReader × ((ℕ × ℕ) × (ℕ × ℕ))

/-- `BankRoles` has a primitive-recursive encoding. -/
instance primcodableBankRoles : Primcodable BankRoles :=
  Primcodable.prod (α := List BankCur) (β := List BankProd × List BankTrans × List BankReader × ((ℕ × ℕ) × (ℕ × ℕ)))

namespace BankRoles
variable (B : BankRoles)
/-- The current entries of a bank. -/
def curs : List BankCur := B.1
/-- The product entries of a bank. -/
def prods : List BankProd := B.2.1
/-- The transport entries of a bank. -/
def trans : List BankTrans := B.2.2.1
/-- The reader entries of a bank. -/
def readers : List BankReader := B.2.2.2.1
/-- The `i`-th current entry of a bank. -/
def cur (i : ℕ) : BankCur := B.curs.getD i default
/-- The reader constant `c_s` of a shore and its inverse. -/
def cslot (sh : Bool) : ℕ := if sh then B.2.2.2.2.2.1 else B.2.2.2.2.1.1
/-- The inverse slot of a shore. -/
def cinv (sh : Bool) : ℕ := if sh then B.2.2.2.2.2.2 else B.2.2.2.2.1.2
end BankRoles

/-- The number carried by the fifth further identity of a shape. -/
def header5 (s : Shape) : ℕ :=
  match s.extra.getD 4 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The bank roles read from a shape.** -/
def bankRolesOf (s : Shape) : BankRoles := (Encodable.decode (α := BankRoles) (header5 s)).getD default

/-- The one-letter word of a current. -/
def curWord (m : BankCur) : Word := [m.2.1]
/-- The one-letter word of the dual of a current. -/
def curDualWord (m : BankCur) : Word := [(m.2.1.1, !m.2.1.2)]

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (B : BankRoles)

/-- The naturality squares of a map for both strands. -/
def nat2Ids (Y X : Word) (J : ℕ) : List (List MTok × List MTok) :=
  natMapIds lay.P (uq s lay) (lettersOf R.dim (R.slot false) Y) (lettersOf R.dim (R.slot false) X) J ++
  natMapIds lay.P (uq s lay) (lettersOf R.dim (R.slot true) Y) (lettersOf R.dim (R.slot true) X) J

/-- The identities of a current: opposite transparency of its vacuum and the pairing with the dual current. -/
def curIds (m : BankCur) : List (List MTok × List MTok) :=
  natIds (q := lay.P) (u := uq s lay) (lettersOf R.dim (R.slot (!m.1)) (curWord m)) m.2.2.1 ++
  (List.range (R.dim m.2.1.1)).map fun a =>
    (rowToks (R.unitSlots (R.dim m.2.1.1) a) (B.cur m.2.2.2).2.2.1,
      bin (slotTok m.2.2.1 ++ [(4, 0, 0)]) (slotTok (R.unitSlots (R.dim m.2.1.1) a)) 2)

/-- The identities of a product. -/
def prodIds (p : BankProd) : List (List MTok × List MTok) :=
  let m1 := B.cur p.1
  let m2 := B.cur p.2.1
  let m12 := B.cur p.2.2.1
  nat2Ids s lay R (curWord m12) (curWord m1 ++ curWord m2) p.2.2.2.1 ++
  nat2Ids s lay R (curWord m1 ++ curWord m2) (curWord m12) p.2.2.2.2 ++
  [(slotTok p.2.2.2.2, slotTok p.2.2.2.1 ++ [(4, 0, 0)]),
   (bin (slotTok p.2.2.2.2) (slotTok m12.2.2.1) 2, bin (slotTok m1.2.2.1) (slotTok m2.2.2.1) 3),
   (bin (slotTok p.2.2.2.1) (bin (slotTok m1.2.2.1) (slotTok m2.2.2.1) 3) 2, slotTok m12.2.2.1)]

/-- The identities of a transport. -/
def transIdsB (t : BankTrans) : List (List MTok × List MTok) :=
  let mM := B.cur t.2.1
  let mN := B.cur t.2.2.1
  let dX := R.dim t.1.1
  nat2Ids s lay R (curWord mN ++ [t.1]) ([t.1] ++ curWord mM) t.2.2.2.1 ++
  nat2Ids s lay R ([t.1] ++ curWord mM) (curWord mN ++ [t.1]) t.2.2.2.2 ++
  [(bin (slotTok t.2.2.2.1) (slotTok t.2.2.2.2) 2, [(1, R.dim mN.2.1.1 * dX, 0)]),
   (bin (slotTok t.2.2.2.2) (slotTok t.2.2.2.1) 2, [(1, dX * R.dim mM.2.1.1, 0)]),
   (slotTok t.2.2.2.2, slotTok t.2.2.2.1 ++ [(4, 0, 0)]),
   (bin (slotTok t.2.2.2.1) (bin [(1, dX, 0)] (slotTok mM.2.2.1) 3) 2, bin (slotTok mN.2.2.1) [(1, dX, 0)] 3)]

/-- The identities of a diagonal reader. -/
def readerIds (r : BankReader) : List (List MTok × List MTok) :=
  let m := B.cur r.1
  let D := R.decoders.getD r.2 default
  (List.range lay.P).flatMap fun x => (List.range (R.dim m.2.1.1)).map fun a =>
    (bin (slotTok (R.unitSlots (R.dim m.2.1.1) a) ++ [(4, 0, 0)])
        (bin (wbT lay.P (uq s lay) (lettersOf R.dim (R.slot m.1) (curWord m)) x x) (slotTok m.2.2.1) 2) 2,
      bin (slotTok (B.cslot m.1)) (entUV (uq s lay) (R.unitSlots (R.dim m.2.1.1)) (slotTok D.2.2.2) x a) 2)

/-- **The identities of the banks.** -/
def bankIds : List (List MTok × List MTok) :=
  B.curs.flatMap (curIds s lay R B) ++ B.prods.flatMap (prodIds s lay R B) ++ B.trans.flatMap (transIdsB s lay R B) ++
  B.readers.flatMap (readerIds s lay R B) ++
  [false, true].map fun sh => (bin (slotTok (B.cslot sh)) (slotTok (B.cinv sh)) 2, [(1, 1, 0)])

/-- A current is well formed: a table letter, a vacuum of its size, a dual current of the same shore on the dual
letter. -/
def curOK (m : BankCur) : Bool :=
  decide (m.2.1.1 < R.letters.length) && slotSizeB s m.2.2.1 (R.dim m.2.1.1) 1 && decide (m.2.2.2 < B.curs.length) &&
  decide ((B.cur m.2.2.2).1 = m.1) && decide ((B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2))

/-- **The bank roles are well formed and complete**: products for every ordered pair of currents of one shore,
transports for every oriented table letter and every current, a diagonal reader for every current. -/
def bankOK : Bool :=
  rolesOK s lay R && B.curs.all (curOK s R B) &&
  B.prods.all (fun p => decide (p.1 < B.curs.length) && decide (p.2.1 < B.curs.length) &&
    decide (p.2.2.1 < B.curs.length) && decide ((B.cur p.2.2.1).1 = (B.cur p.1).1) &&
    slotSizeB s p.2.2.2.1 (R.dim (B.cur p.2.2.1).2.1.1) (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) &&
    slotSizeB s p.2.2.2.2 (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) (R.dim (B.cur p.2.2.1).2.1.1)) &&
  (List.range B.curs.length).all (fun i => (List.range B.curs.length).all fun j =>
    !decide ((B.cur i).1 = (B.cur j).1) || B.prods.any fun p => decide (p.1 = i) && decide (p.2.1 = j)) &&
  B.trans.all (fun t => decide (t.1.1 < R.letters.length) && decide (t.2.1 < B.curs.length) &&
    decide (t.2.2.1 < B.curs.length) && decide ((B.cur t.2.2.1).1 = (B.cur t.2.1).1) &&
    slotSizeB s t.2.2.2.1 (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) &&
    slotSizeB s t.2.2.2.2 (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1)) &&
  (List.range R.letters.length).all (fun x => [false, true].all fun b => (List.range B.curs.length).all fun i =>
    B.trans.any fun t => decide (t.1 = (x, b)) && decide (t.2.1 = i)) &&
  B.readers.all (fun r => decide (r.1 < B.curs.length) && decide (r.2 < R.decoders.length) &&
    decide ((R.decoders.getD r.2 default).2.2.1 = curDualWord (B.cur r.1)) &&
    decide ((R.decoders.getD r.2 default).2.1 = (B.cur r.1).1)) &&
  (List.range B.curs.length).all (fun i => B.readers.any fun r => decide (r.1 = i)) &&
  [false, true].all (fun sh => slotSizeB s (B.cslot sh) 1 1 && slotSizeB s (B.cinv sh) 1 1)

/-- A vacuum of a normal form is the vacuum of a current of the bank of the shore `sh`. -/
def vacInBank (sh : Bool) (v : NFVac) : Bool :=
  v.elim true fun b => B.curs.any fun m => decide (m.1 = sh) && decide (m.2.1 = b.1) && decide (m.2.2.1 = b.2)

/-- **The vacua of the normal forms of the coupons are role vacua**: `ω_B` of the bank of R, `ω_A` of the bank of
L (Theorem 42.1: `B`, `A` are at most one current each on `R`, `L` respectively). -/
def vacBankB (C : CpnRoles) : Bool :=
  C.all.all fun cp => cp.2.2.all fun t => vacInBank B true t.2.1 && vacInBank B false t.2.2

/-- **The identities of the banks required of an even certificate** (Theorem 42.1, test 4). -/
def bankOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if bankOK s lay (rolesOf s) (bankRolesOf s) && vacBankB (bankRolesOf s) (cpnRolesOf s) then
    bankIds s lay (rolesOf s) (bankRolesOf s) else [badId]

variable (A : ℕ → FM)

/-- **The laws of the banks** (Theorem 42.1, test 4). -/
structure BankLaws : Prop where
  oppVac : ∀ m ∈ B.curs, IsNaturalState R.dim lay.P (passR s lay A R (!m.1)) (curWord m)
    (fun y => (evenAug s lay).mat A m.2.2.1 (flatOf (dimsOf R.dim (curWord m)) y) 0)
  dual : ∀ m ∈ B.curs, B.cur m.2.2.2 ∈ B.curs ∧ (B.cur m.2.2.2).1 = m.1 ∧ (B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2) ∧
    ∀ a < R.dim m.2.1.1, (evenAug s lay).mat A (B.cur m.2.2.2).2.2.1 a 0 = star ((evenAug s lay).mat A m.2.2.1 a 0)
  prodCover : ∀ i < B.curs.length, ∀ j < B.curs.length, (B.cur i).1 = (B.cur j).1 →
    ∃ p ∈ B.prods, p.1 = i ∧ p.2.1 = j
  prodShore : ∀ p ∈ B.prods, (B.cur p.2.2.1).1 = (B.cur p.1).1
  prodNat : ∀ p ∈ B.prods, ∀ sh,
    IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur p.1) ++ curWord (B.cur p.2.1)) (curWord (B.cur p.2.2.1))
      (fun y x => (evenAug s lay).mat A p.2.2.2.1 (flatOf (dimsOf R.dim (curWord (B.cur p.2.2.1))) y)
        (flatOf (dimsOf R.dim (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) x)) ∧
    IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur p.2.2.1)) (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))
      (fun y x => (evenAug s lay).mat A p.2.2.2.2 (flatOf (dimsOf R.dim (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) y)
        (flatOf (dimsOf R.dim (curWord (B.cur p.2.2.1))) x))
  prodAdj : ∀ p ∈ B.prods, ∀ a < R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1, ∀ b < R.dim (B.cur p.2.2.1).2.1.1,
    (evenAug s lay).mat A p.2.2.2.2 a b = star ((evenAug s lay).mat A p.2.2.2.1 b a)
  prodVac : ∀ p ∈ B.prods,
    (∀ a < R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1,
      fmul (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) (R.dim (B.cur p.2.2.1).2.1.1) 1
        ((evenAug s lay).mat A p.2.2.2.2) ((evenAug s lay).mat A (B.cur p.2.2.1).2.2.1) a 0 =
      fkron (R.dim (B.cur p.1).2.1.1) 1 (R.dim (B.cur p.2.1).2.1.1) 1 ((evenAug s lay).mat A (B.cur p.1).2.2.1)
        ((evenAug s lay).mat A (B.cur p.2.1).2.2.1) a 0) ∧
    ∀ c < R.dim (B.cur p.2.2.1).2.1.1,
      fmul (R.dim (B.cur p.2.2.1).2.1.1) (R.dim (B.cur p.1).2.1.1 * R.dim (B.cur p.2.1).2.1.1) 1
        ((evenAug s lay).mat A p.2.2.2.1)
        (fkron (R.dim (B.cur p.1).2.1.1) 1 (R.dim (B.cur p.2.1).2.1.1) 1 ((evenAug s lay).mat A (B.cur p.1).2.2.1)
          ((evenAug s lay).mat A (B.cur p.2.1).2.2.1)) c 0 = (evenAug s lay).mat A (B.cur p.2.2.1).2.2.1 c 0
  transCover : ∀ x < R.letters.length, ∀ b : Bool, ∀ i < B.curs.length, ∃ t ∈ B.trans, t.1 = (x, b) ∧ t.2.1 = i
  transShore : ∀ t ∈ B.trans, (B.cur t.2.2.1).1 = (B.cur t.2.1).1
  transNat : ∀ t ∈ B.trans, ∀ sh,
    IsNaturalMap R.dim lay.P (passR s lay A R sh) ([t.1] ++ curWord (B.cur t.2.1)) (curWord (B.cur t.2.2.1) ++ [t.1])
      (fun y x => (evenAug s lay).mat A t.2.2.2.1 (flatOf (dimsOf R.dim (curWord (B.cur t.2.2.1) ++ [t.1])) y)
        (flatOf (dimsOf R.dim ([t.1] ++ curWord (B.cur t.2.1))) x)) ∧
    IsNaturalMap R.dim lay.P (passR s lay A R sh) (curWord (B.cur t.2.2.1) ++ [t.1]) ([t.1] ++ curWord (B.cur t.2.1))
      (fun y x => (evenAug s lay).mat A t.2.2.2.2 (flatOf (dimsOf R.dim ([t.1] ++ curWord (B.cur t.2.1))) y)
        (flatOf (dimsOf R.dim (curWord (B.cur t.2.2.1) ++ [t.1])) x))
  transInv : ∀ t ∈ B.trans,
    (∀ i < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1, ∀ j < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1,
      fmul (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1)
        (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) ((evenAug s lay).mat A t.2.2.2.1) ((evenAug s lay).mat A t.2.2.2.2) i j =
      fid (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) i j) ∧
    (∀ i < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1, ∀ j < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1,
      fmul (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1)
        (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) ((evenAug s lay).mat A t.2.2.2.2) ((evenAug s lay).mat A t.2.2.2.1) i j =
      fid (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) i j)
  transAdj : ∀ t ∈ B.trans, ∀ a < R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1,
    ∀ b < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1,
      (evenAug s lay).mat A t.2.2.2.2 a b = star ((evenAug s lay).mat A t.2.2.2.1 b a)
  transVac : ∀ t ∈ B.trans, ∀ y < R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1, ∀ x < R.dim t.1.1,
    fmul (R.dim (B.cur t.2.2.1).2.1.1 * R.dim t.1.1) (R.dim t.1.1 * R.dim (B.cur t.2.1).2.1.1) (R.dim t.1.1)
      ((evenAug s lay).mat A t.2.2.2.1)
      (fkron (R.dim t.1.1) (R.dim t.1.1) (R.dim (B.cur t.2.1).2.1.1) 1 (fid (R.dim t.1.1))
        ((evenAug s lay).mat A (B.cur t.2.1).2.2.1)) y x =
    fkron (R.dim (B.cur t.2.2.1).2.1.1) 1 (R.dim t.1.1) (R.dim t.1.1) ((evenAug s lay).mat A (B.cur t.2.2.1).2.2.1)
      (fid (R.dim t.1.1)) y x
  constInv : ∀ sh, (evenAug s lay).mat A (B.cslot sh) 0 0 * (evenAug s lay).mat A (B.cinv sh) 0 0 = 1
  readerCover : ∀ i < B.curs.length, ∃ r ∈ B.readers, r.1 = i
  reader : ∀ r ∈ B.readers, (R.decoders.getD r.2 default).2.2.1 = curDualWord (B.cur r.1) ∧
    (R.decoders.getD r.2 default).2.1 = (B.cur r.1).1 ∧
    ∀ x < lay.P, ∀ a < R.dim (B.cur r.1).2.1.1,
      ∑ b ∈ range (R.dim (B.cur r.1).2.1.1),
        wordBlock lay.P (passR s lay A R (B.cur r.1).1) (curWord (B.cur r.1)) x x [a] [b] *
          (evenAug s lay).mat A (B.cur r.1).2.2.1 b 0 =
      (evenAug s lay).mat A (B.cslot (B.cur r.1).1) 0 0 *
        (evenAug s lay).mat A (R.decoders.getD r.2 default).2.2.2 x a

/-! ### Identities at the token level -/

/-- The pairing identity with a unit column forces the dual vector to be the conjugate. -/
theorem pairing_of_id {d V Vd a : ℕ} {w : ℕ → ℕ} (hw : rows (w a) = d ∧ cols (w a) = 1 ∧ mat (w a) = unitCol d a)
    (hV : rows V = d ∧ cols V = 1) (hVd : rows Vd = d ∧ cols Vd = 1) (ha : a < d)
    (h : PairAt mat rows cols (rowToks (w a) Vd, bin (slotTok V ++ [(4, 0, 0)]) (slotTok (w a)) 2)) :
    mat Vd a 0 = star (mat V a 0) := by
  have e1 := ev_rowToks (mat := mat) (rows := rows) (cols := cols) hw hVd
  have e2 := Ev.mul (Ev.adj (ev_slotS (mat := mat) (rows := rows) (cols := cols) hV))
    (ev_slotS (mat := mat) (rows := rows) (cols := cols) ⟨hw.1, hw.2.1⟩) rfl
  have := pairAt_entry e1 e2 h 0 zero_lt_one 0 zero_lt_one
  rw [row_entry ha (mat Vd) 0 zero_lt_one] at this
  rw [this]
  simp only [fOps, fmul, zero_lt_one, and_self, ↓reduceIte, fadj, hw.2.2, unitCol]
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro k _ hk; simp [hk]
  · intro h'; exact absurd (Finset.mem_range.2 ha) h'

/-- The adjoint identity forces the entries of `Y` to be the conjugates of those of `X`. -/
theorem adj_of_id {X Y r c : ℕ} (hX : rows X = r ∧ cols X = c) (hY : rows Y = c ∧ cols Y = r)
    (h : PairAt mat rows cols (slotTok Y, slotTok X ++ [(4, 0, 0)])) :
    ∀ a < c, ∀ b < r, mat Y a b = star (mat X b a) := by
  intro a ha b hb
  have := pairAt_entry (ev_slotS (mat := mat) (rows := rows) (cols := cols) hY)
    (Ev.adj (ev_slotS (mat := mat) (rows := rows) (cols := cols) hX)) h a ha b hb
  rw [this]
  simp [fOps, fadj, ha, hb]

variable {s lay R B A}

/-- With literal entries and passing roles, the unit columns of every bank letter have the letter
    dimension. -/
theorem units_of_rolesOK {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : rolesOK s lay R = true) {x : ℕ}
    (hx : x < R.letters.length) : ∀ a < R.dim x, (evenAug s lay).rows (R.unitSlots (R.dim x) a) = R.dim x ∧
      (evenAug s lay).cols (R.unitSlots (R.dim x) a) = 1 ∧
      (evenAug s lay).mat A (R.unitSlots (R.dim x) a) = unitCol (R.dim x) a := by
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, hlet⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have hd : R.dim x = (R.letters[x]).1 := by simp [EvenRoles.dim, letter_eq hx]
  intro a ha
  rw [hd] at ha ⊢
  obtain ⟨⟨⟨-, hw⟩, -⟩, -⟩ := hlet _ (List.getElem_mem hx)
  exact unitSlot_aug hl (hw a (List.mem_range.2 ha))

/-- The dimension of the word of a bank current is the dimension of its letter. -/
theorem dims_curWord (m : BankCur) : (dimsOf R.dim (curWord m)).prod = R.dim m.2.1.1 := by
  simp [curWord, dimsOf]

/-- The dimension of the dual word of a bank current is the dimension of its letter. -/
theorem dims_curDualWord (m : BankCur) : (dimsOf R.dim (curDualWord m)).prod = R.dim m.2.1.1 := by
  simp [curDualWord, dimsOf]

/-- The identities of every listed bank current are bank identities. -/
theorem mem_bank_cur {m : BankCur} (hm : m ∈ B.curs) {e : List MTok × List MTok} (he : e ∈ curIds s lay R B m) :
    e ∈ bankIds s lay R B := by
  simp only [bankIds, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_flatMap.2 ⟨m, hm, he⟩))))

/-- The identities of every listed bank product are bank identities. -/
theorem mem_bank_prod {p : BankProd} (hp : p ∈ B.prods) {e : List MTok × List MTok} (he : e ∈ prodIds s lay R B p) :
    e ∈ bankIds s lay R B := by
  simp only [bankIds, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨p, hp, he⟩))))

/-- The identities of every listed bank transition are bank identities. -/
theorem mem_bank_trans {t : BankTrans} (ht : t ∈ B.trans) {e : List MTok × List MTok}
    (he : e ∈ transIdsB s lay R B t) : e ∈ bankIds s lay R B := by
  simp only [bankIds, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨t, ht, he⟩)))

/-- The identities of every listed bank reader are bank identities. -/
theorem mem_bank_reader {r : BankReader} (hr : r ∈ B.readers) {e : List MTok × List MTok}
    (he : e ∈ readerIds s lay R B r) : e ∈ bankIds s lay R B := by
  simp only [bankIds, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨r, hr, he⟩))

/-- The inverse identity of the constant of each shore is a bank identity. -/
theorem mem_bank_const (sh : Bool) :
    (bin (slotTok (B.cslot sh)) (slotTok (B.cinv sh)) 2, ([(1, 1, 0)] : List MTok)) ∈ bankIds s lay R B := by
  simp only [bankIds, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨sh, by cases sh <;> simp, rfl⟩)

/-- **The laws of the banks from their identities.** -/
theorem bankLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : bankOK s lay R B = true)
    (h : ∀ e ∈ bankIds s lay R B, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    BankLaws s lay R B A := by
  simp only [bankOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, hcur⟩, hprod⟩, hpc⟩, htr⟩, htc⟩, hrd⟩, hrc⟩, hcs⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have curF : ∀ m ∈ B.curs, m.2.1.1 < R.letters.length ∧
      ((evenAug s lay).rows m.2.2.1 = R.dim m.2.1.1 ∧ (evenAug s lay).cols m.2.2.1 = 1) ∧
      m.2.2.2 < B.curs.length ∧ (B.cur m.2.2.2).1 = m.1 ∧ (B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2) := by
    intro m hm
    have := hcur m hm
    simp only [curOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1, slotSize_aug this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have cur_mem : ∀ i < B.curs.length, B.cur i ∈ B.curs := fun i hi => by
    simp only [BankRoles.cur]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have wordSizes : ∀ (W : Word), (∀ a ∈ W, a.1 < R.letters.length) → ∀ sh, ∀ a ∈ W,
      (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧ (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 :=
    fun W hW sh => slotSizes_of_rolesOK hR hW sh
  have cw : ∀ m ∈ B.curs, ∀ a ∈ curWord m, a.1 < R.letters.length := fun m hm a ha => by
    simp only [curWord, List.mem_singleton] at ha; subst ha; exact (curF m hm).1
  have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
        (r, c, (evenAug s lay).mat A k) := fun hk =>
    ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hk
  refine ⟨?oppVac, ?dual, ?prodCover, ?prodShore, ?prodNat, ?prodAdj, ?prodVac, ?transCover, ?transShore, ?transNat,
    ?transInv, ?transAdj, ?transVac, ?constInv, ?readerCover, ?reader⟩
  case oppVac =>
    intro m hm
    refine natural_of_ids R.dim (R.slot (!m.1)) hP hu (curWord m) (wordSizes _ (cw m hm) _)
      (by rw [dims_curWord]; exact (curF m hm).2.1) fun e he => h e (mem_bank_cur hm ?_)
    simp only [curIds, List.mem_append]; exact Or.inl he
  case dual =>
    intro m hm
    obtain ⟨hx, hω, hd, hds, hdl⟩ := curF m hm
    have md := cur_mem _ hd
    have hωd := (curF _ md).2.1
    rw [hdl] at hωd
    refine ⟨md, hds, hdl, fun a ha => pairing_of_id (units_of_rolesOK (s := s) (lay := lay) (R := R) (A := A) hl hR hx a ha)
      hω hωd ha (h _ (mem_bank_cur hm ?_))⟩
    simp only [curIds, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨a, ha, rfl⟩
  case prodCover =>
    intro i hi j hj hij
    obtain ⟨p, hp, h1, h2⟩ := (hpc i hi j hj).resolve_left (by simpa using hij)
    exact ⟨p, hp, h1, h2⟩
  case prodShore => exact fun p hp => (hprod p hp).1.1.2
  case prodNat =>
    intro p hp sh
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h12⟩, -⟩, hRs⟩, hRss⟩ := hprod p hp
    have m1 := cur_mem _ h1
    have m2 := cur_mem _ h2
    have m12 := cur_mem _ h12
    have hX : ∀ a ∈ curWord (B.cur p.1) ++ curWord (B.cur p.2.1), a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha; exacts [cw _ m1 a ha, cw _ m2 a ha]
    have nat : ∀ {Y X : Word} {J : ℕ}, (∀ a ∈ Y, a.1 < R.letters.length) → (∀ a ∈ X, a.1 < R.letters.length) →
        (evenAug s lay).rows J = (dimsOf R.dim Y).prod ∧ (evenAug s lay).cols J = (dimsOf R.dim X).prod →
        (∀ e ∈ nat2Ids s lay R Y X J, e ∈ prodIds s lay R B p) →
        IsNaturalMap R.dim lay.P (passR s lay A R sh) X Y
          (fun y x => (evenAug s lay).mat A J (flatOf (dimsOf R.dim Y) y) (flatOf (dimsOf R.dim X) x)) := by
      intro Y X J hY hX' hJ hsub
      refine naturalMap_of_ids R.dim (R.slot sh) hP hu X Y (wordSizes _ hX' _) (wordSizes _ hY _) hJ
        fun e he => h e (mem_bank_prod hp (hsub e ?_))
      simp only [nat2Ids, List.mem_append]
      cases sh
      · exact Or.inl he
      · exact Or.inr he
    refine ⟨nat (cw _ m12) hX (by simpa [curWord, dimsOf] using slotSize_aug hRs) fun e he => ?_,
      nat hX (cw _ m12) (by simpa [curWord, dimsOf] using slotSize_aug hRss) fun e he => ?_⟩
    · simp only [prodIds, List.mem_append]; exact Or.inl (Or.inl he)
    · simp only [prodIds, List.mem_append]; exact Or.inl (Or.inr he)
  case prodAdj =>
    intro p hp a ha b hb
    obtain ⟨⟨-, hRs⟩, hRss⟩ := hprod p hp
    exact adj_of_id (slotSize_aug hRs) (slotSize_aug hRss)
      (h _ (mem_bank_prod hp (by simp [prodIds]))) a ha b hb
  case prodVac =>
    intro p hp
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h12⟩, -⟩, hRs⟩, hRss⟩ := hprod p hp
    have e1 := sl (curF _ (cur_mem _ h1)).2.1
    have e2 := sl (curF _ (cur_mem _ h2)).2.1
    have e12 := sl (curF _ (cur_mem _ h12)).2.1
    have eR := sl (slotSize_aug hRs)
    have eRs := sl (slotSize_aug hRss)
    have eK := (Ev.kron e1 e2).congr (y := (_, 1, _)) rfl
    refine ⟨fun a ha => pairAt_entry (Ev.mul eRs e12 rfl) eK (h _ (mem_bank_prod hp (by simp [prodIds]))) a ha 0
      zero_lt_one, fun c hc => ?_⟩
    have := pairAt_entry ((Ev.mul eR eK rfl).congr (y := (_, 1, _)) rfl) e12
      (h _ (mem_bank_prod hp (by simp [prodIds]))) c hc 0 zero_lt_one
    simpa [fOps] using this
  case transCover =>
    intro x hx b i hi
    have : ∃ t ∈ B.trans, t.1 = (x, b) ∧ t.2.1 = i := by
      cases b
      · exact (htc x hx).1 i hi
      · exact (htc x hx).2 i hi
    obtain ⟨t, ht, h1, h2⟩ := this
    exact ⟨t, ht, h1, h2⟩
  case transShore => exact fun t ht => (htr t ht).1.1.2
  case transNat =>
    intro t ht sh
    obtain ⟨⟨⟨⟨⟨hX, hM⟩, hN⟩, -⟩, hb⟩, hbi⟩ := htr t ht
    have mM := cur_mem _ hM
    have mN := cur_mem _ hN
    have hW1 : ∀ a ∈ [t.1] ++ curWord (B.cur t.2.1), a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hX
      · exact cw _ mM a ha
    have hW2 : ∀ a ∈ curWord (B.cur t.2.2.1) ++ [t.1], a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact cw _ mN a ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hX
    have nat : ∀ {Y X : Word} {J : ℕ}, (∀ a ∈ Y, a.1 < R.letters.length) → (∀ a ∈ X, a.1 < R.letters.length) →
        (evenAug s lay).rows J = (dimsOf R.dim Y).prod ∧ (evenAug s lay).cols J = (dimsOf R.dim X).prod →
        (∀ e ∈ nat2Ids s lay R Y X J, e ∈ transIdsB s lay R B t) →
        IsNaturalMap R.dim lay.P (passR s lay A R sh) X Y
          (fun y x => (evenAug s lay).mat A J (flatOf (dimsOf R.dim Y) y) (flatOf (dimsOf R.dim X) x)) := by
      intro Y X J hY hX' hJ hsub
      refine naturalMap_of_ids R.dim (R.slot sh) hP hu X Y (wordSizes _ hX' _) (wordSizes _ hY _) hJ
        fun e he => h e (mem_bank_trans ht (hsub e ?_))
      simp only [nat2Ids, List.mem_append]
      cases sh
      · exact Or.inl he
      · exact Or.inr he
    refine ⟨nat hW2 hW1 (by simpa [curWord, dimsOf] using slotSize_aug hb) fun e he => ?_,
      nat hW1 hW2 (by simpa [curWord, dimsOf] using slotSize_aug hbi) fun e he => ?_⟩
    · simp only [transIdsB, List.mem_append]; exact Or.inl (Or.inl he)
    · simp only [transIdsB, List.mem_append]; exact Or.inl (Or.inr he)
  case transInv =>
    intro t ht
    obtain ⟨⟨-, hb⟩, hbi⟩ := htr t ht
    have eb := sl (slotSize_aug hb)
    have ebi := sl (slotSize_aug hbi)
    refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · have := pairAt_entry (Ev.mul eb ebi rfl) (ev_id _) (h _ (mem_bank_trans ht (by simp [transIdsB]))) i hi j hj
      simpa [fOps] using this
    · have := pairAt_entry (Ev.mul ebi eb rfl) (ev_id _) (h _ (mem_bank_trans ht (by simp [transIdsB]))) i hi j hj
      simpa [fOps] using this
  case transAdj =>
    intro t ht a ha b hb
    obtain ⟨⟨-, hb'⟩, hbi⟩ := htr t ht
    exact adj_of_id (slotSize_aug hb') (slotSize_aug hbi) (h _ (mem_bank_trans ht (by simp [transIdsB]))) a ha b hb
  case transVac =>
    intro t ht y hy x hx
    obtain ⟨⟨⟨⟨⟨-, hM⟩, hN⟩, -⟩, hb⟩, -⟩ := htr t ht
    have eb := sl (slotSize_aug hb)
    have eM := sl (curF _ (cur_mem _ hM)).2.1
    have eN := sl (curF _ (cur_mem _ hN)).2.1
    have e1 := Ev.mul eb (Ev.kron (ev_id (R.dim t.1.1)) eM) rfl
    have e2 := Ev.kron eN (ev_id (R.dim t.1.1))
    simp only [Nat.mul_one, Nat.one_mul] at e1 e2
    have := pairAt_entry e1 e2 (h _ (mem_bank_trans ht (by simp [transIdsB]))) y hy x hx
    simpa [fOps] using this
  case constInv =>
    intro sh
    have hc : slotSizeB s (B.cslot sh) 1 1 = true ∧ slotSizeB s (B.cinv sh) 1 1 = true := by
      cases sh; exacts [hcs.1, hcs.2]
    have := pairAt_entry (Ev.mul (sl (slotSize_aug hc.1)) (sl (slotSize_aug hc.2)) rfl) (ev_id 1)
      (h _ (mem_bank_const sh)) 0 zero_lt_one 0 zero_lt_one
    simpa [fOps, fmul11, fid] using this
  case readerCover =>
    intro i hi
    obtain ⟨r, hr, h1⟩ := hrc i hi
    exact ⟨r, hr, h1⟩
  case reader =>
    intro r hr
    obtain ⟨⟨⟨hN, hD⟩, hW⟩, hDs⟩ := hrd r hr
    have mN := cur_mem _ hN
    have hc : slotSizeB s (B.cslot (B.cur r.1).1) 1 1 = true := by
      cases (B.cur r.1).1; exacts [hcs.1.1, hcs.2.1]
    have ec := sl (slotSize_aug hc)
    refine ⟨hW, hDs, fun x hx a ha => ?_⟩
    have hDm : R.decoders.getD r.2 default ∈ R.decoders := by
      rw [List.getD_eq_getElem _ _ hD]; exact List.getElem_mem _
    obtain ⟨hDsz, -⟩ := hdec _ hDm
    have hDs' : (evenAug s lay).rows (R.decoders.getD r.2 default).2.2.2 = lay.P ∧
        (evenAug s lay).cols (R.decoders.getD r.2 default).2.2.2 = R.dim (B.cur r.1).2.1.1 := by
      have := slotSize_aug (lay := lay) hDsz; rw [hW, dims_curDualWord] at this; exact this
    have hw := units_of_rolesOK (s := s) (lay := lay) (R := R) (A := A) hl hR (curF _ mN).1
    have ew := ev_wbT hP hu (lettersOf R.dim (R.slot (B.cur r.1).1) (curWord (B.cur r.1)))
      (sizes_lettersOf R.dim (R.slot (B.cur r.1).1) (wordSizes _ (cw _ mN) _)) x x hx hx
    rw [lettersOf_dims, dims_curWord] at ew
    have eω := sl (curF _ mN).2.1
    have eL := Ev.mul (Ev.adj (sl ⟨(hw a ha).1, (hw a ha).2.1⟩)) (Ev.mul ew eω rfl) rfl
    obtain ⟨Y, eY, vY⟩ := ev_entry (hu x hx) (hw a ha) hDs' hx ha
    have hm : (bin (slotTok (R.unitSlots (R.dim (B.cur r.1).2.1.1) a) ++ [(4, 0, 0)])
        (bin (wbT lay.P (uq s lay) (lettersOf R.dim (R.slot (B.cur r.1).1) (curWord (B.cur r.1))) x x)
          (slotTok (B.cur r.1).2.2.1) 2) 2,
        bin (slotTok (B.cslot (B.cur r.1).1)) (entUV (uq s lay) (R.unitSlots (R.dim (B.cur r.1).2.1.1))
          (slotTok (R.decoders.getD r.2 default).2.2.2) x a) 2) ∈ readerIds s lay R B r :=
      List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩
    have eR := Ev.mul ec eY rfl
    have := pairAt_entry eL eR (h _ (mem_bank_reader hr hm)) 0 zero_lt_one 0 zero_lt_one
    simp only [fOps, fmul11, vY] at this
    rw [(hw a ha).2.2, row_entry ha _ 0 zero_lt_one] at this
    rw [← this]
    simp only [fmul, ha, zero_lt_one, and_self, ↓reduceIte]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    have hv : ∀ c < R.dim (B.cur r.1).2.1.1, Valid R.dim (curWord (B.cur r.1)) [c] := fun c hc =>
      List.Forall₂.cons hc List.Forall₂.nil
    have := wb_entry R.dim (R.slot (B.cur r.1).1) (mat := (evenAug s lay).mat A) (q := lay.P) (curWord (B.cur r.1))
      [a] [b] (hv a ha) (hv b hb') x x hx hx
    simp only [curWord, dimsOf, List.map_cons, List.map_nil, flatOf, List.prod_nil, mul_one, add_zero] at this
    simp only [curWord] at this ⊢
    rw [this]

/-- **The laws of the banks at a passing certificate**: at matrices of the augmented shape with its literals and
further identities, the even checks with identities containing `bankOf` give the laws of the banks. -/
theorem bankLaws_of_extra {more : MoreIds} (hbk : ∀ c cc s lay, ∀ e ∈ bankOf c cc s lay, e ∈ more c cc s lay)
    {c : SheetCode} {cc : Option CycCode} {L : List ℝ} {s : Shape} {A : ℕ → FM}
    (hv : evenValid more c cc s = true) (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    BankLaws s (layOf s) (rolesOf s) (bankRolesOf s) A ∧
      ∀ cp ∈ (cpnRolesOf s).all, ∀ t ∈ cp.2.2,
        (∀ b, t.2.1 = some b → ∃ m ∈ (bankRolesOf s).curs, m.1 = true ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) ∧
        (∀ b, t.2.2 = some b → ∃ m ∈ (bankRolesOf s).curs, m.1 = false ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2) := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_cases hok : (bankOK s (layOf s) (rolesOf s) (bankRolesOf s) && vacBankB (bankRolesOf s) (cpnRolesOf s)) = true
  · have hok' := hok
    rw [Bool.and_eq_true] at hok'
    refine ⟨bankLaws_of hl hok'.1 fun e he => hx e (hm e (hbk _ _ _ _ e ?_)), fun cp hcp t ht => ?_⟩
    · simp only [bankOf, hok, ↓reduceIte]
      exact he
    · have hv' := hok'.2
      simp only [vacBankB, List.all_eq_true, Bool.and_eq_true] at hv'
      obtain ⟨hB, hA⟩ := hv' cp hcp t ht
      have conv : ∀ (sh : Bool) (v : NFVac), vacInBank (bankRolesOf s) sh v = true → ∀ b, v = some b →
          ∃ m ∈ (bankRolesOf s).curs, m.1 = sh ∧ m.2.1 = b.1 ∧ m.2.2.1 = b.2 := by
        intro sh v hv b hb
        subst hb
        simp only [vacInBank, Option.elim, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨m, hm', ⟨h1, h2⟩, h3⟩ := hv
        exact ⟨m, hm', h1, h2, h3⟩
      exact ⟨conv true _ hB, conv false _ hA⟩
  · exfalso
    have hb : badId ∈ s.extra := hm badId (hbk _ _ _ _ _ (by simp [bankOf, hok]))
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
