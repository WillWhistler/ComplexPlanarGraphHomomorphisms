module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireNames
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Executable shared socket numbers for the checkerboard

Signed sockets use the compact negative-edge rank on their own
shore. Each original black dart uses two consecutive left numbers,
after the left signed sockets. No address depends on an enumeration
chosen by a finiteness proof.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Complexity.Structured

/-- A socket address: a side and a number. -/
abbrev CheckerboardSocketAddress := Bool × ℕ
/-- The bit encoding of pairs of `boolBitEncoding` and `natBitEncoding`. -/
abbrev checkerboardSocketAddressBits := prodBitEncoding boolBitEncoding natBitEncoding

abbrev N_blackFaceNativeSocketNumbering := natBitEncoding
abbrev B_blackFaceNativeSocketNumbering := boolBitEncoding
abbrev Row_blackFaceNativeSocketNumbering := listBitEncoding N_blackFaceNativeSocketNumbering
abbrev BlackFaceNativeSocketNumbering.Address := checkerboardSocketAddressBits
open BlackFaceNativeSocketNumbering
abbrev BlackFaceNativeSocketNumbering.Addresses := listBitEncoding Address
abbrev Pair_blackFaceNativeSocketNumbering := prodBitEncoding Address Address

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

/-- Read the natural number on the actual native wire's shore. -/
def checkerboardNativeSharedAddress (w : CheckerboardNativeWire input success) : CheckerboardSocketAddress :=
  ((checkerboardNativeWireNumber input success) w).elim (fun a => (false,a.val)) (fun a => (true,a.val))

/-- The shared native address of a signed negative edge in direction `dir` is `!dir` together with
    the rank of the edge. -/
@[simp] theorem checkerboardNativeSharedAddress_signed (e : PublicNegativeEdge input success) (dir : Bool) :
    checkerboardNativeSharedAddress input success (.inl (e,dir)) =
      (!dir,(publicNegativeEdgeRank input success e).val) := by
  cases dir <;> rfl

/-- The two merged left addresses at one old black dart. -/
def checkerboardBlackSocketAddress (negativeCount dart : ℕ) (rail : Fin 2) : CheckerboardSocketAddress :=
  (false,negativeCount + (rail.val + 2*(dart/2)))

/-- A black rail socket has the black socket address of its dart and rail. -/
@[simp] theorem checkerboardNativeSharedAddress_black (d : PublicBlackDart input) (rail : Fin 2) :
    checkerboardNativeSharedAddress input success (.inr (d,rail)) =
      checkerboardBlackSocketAddress (publicNegativeRoster input).length d.val.val rail := rfl

/-- Keep the original edge or dart as well as the two native socket
numbers in their logical order. -/
abbrev CheckerboardSocketPair := ℕ × (CheckerboardSocketAddress × CheckerboardSocketAddress)
/-- The bit encoding of pairs of `N` and `Pair`. -/
abbrev checkerboardSocketPairBits := prodBitEncoding N_blackFaceNativeSocketNumbering Pair_blackFaceNativeSocketNumbering

def signedAtRankProgram : Program (ℕ × ℕ) CheckerboardSocketPair (prodBitEncoding N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering)
    checkerboardSocketPairBits :=
  let entry := prodBitEncoding N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering
  let rank := projectFirst N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering
  (projectSecond N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering).fanout (((constant entry B_blackFaceNativeSocketNumbering true).fanout rank).fanout ((constant entry B_blackFaceNativeSocketNumbering false).fanout rank))

/-- The signed coupons have logical input on the right and output
on the left, at the two distinct sockets of the same rank. -/
def checkerboardSignedSocketRowsProgram :
    Program (List ℕ) (List CheckerboardSocketPair) Row_blackFaceNativeSocketNumbering (listBitEncoding checkerboardSocketPairBits) :=
  (mapFramedList signedAtRankProgram).comp (enumerateFramedList N_blackFaceNativeSocketNumbering)

/-- The signed socket rows program sends the `i`-th negative edge `e` to `(e, ((true, i), (false,
    i)))`. -/
@[simp] theorem checkerboardSignedSocketRowsProgram_run (negative : List ℕ) :
    checkerboardSignedSocketRowsProgram.run negative =
      negative.mapIdx (fun i e => (e,((true,i),(false,i)))) := by
  simp only [checkerboardSignedSocketRowsProgram,Program.comp_run, mapFramedList_run,
    enumerateFramedList_run,List.mapIdx_eq_ofFn,List.map_ofFn]
  rfl

/-- The logical row and column sockets at one literal black visit. -/
def checkerboardBlackSocketPair (negativeCount dart : ℕ) : CheckerboardSocketPair :=
  (dart,(checkerboardBlackSocketAddress negativeCount dart 0,checkerboardBlackSocketAddress negativeCount dart 1))

def BlackFaceNativeSocketNumbering.twice : Program ℕ ℕ N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering :=
  add.comp ((Program.identity N_blackFaceNativeSocketNumbering).fanout (Program.identity N_blackFaceNativeSocketNumbering))

private theorem twice_run (n : ℕ) : twice.run n = 2*n := by
  simp [twice,Nat.two_mul]

/-- The black visit's address is shared by the site and its
corresponding face coupon, computed from the original dart. -/
def checkerboardBlackSocketPairProgram : Program (ℕ × ℕ) CheckerboardSocketPair (prodBitEncoding N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering)
    checkerboardSocketPairBits :=
  let entry := prodBitEncoding N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering
  let dart := projectSecond N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering
  let twiceEdge := twice.comp (divTwo.comp dart)
  let first := add.comp ((projectFirst N_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering).fanout twiceEdge)
  let second := add.comp (first.fanout (constant entry N_blackFaceNativeSocketNumbering 1))
  let left := constant entry B_blackFaceNativeSocketNumbering false
  dart.fanout ((left.fanout first).fanout (left.fanout second))

/-- The socket pair program computes the shared socket numbers of a black dart. -/
@[simp] theorem checkerboardBlackSocketPairProgram_run (negativeCount dart : ℕ) :
    checkerboardBlackSocketPairProgram.run (negativeCount,dart) = checkerboardBlackSocketPair negativeCount dart := by
  simp only [checkerboardBlackSocketPairProgram,checkerboardBlackSocketPair,checkerboardBlackSocketAddress,
    Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,twice_run,constant_run,add_run,divTwo_run]
  apply congrArg (Prod.mk dart)
  apply Prod.ext <;> apply congrArg (Prod.mk false)
  · change negativeCount + 2*(dart/2) = negativeCount + (0+2*(dart/2))
    rw [Nat.zero_add]
  · change negativeCount + 2*(dart/2)+1 = negativeCount + (1+2*(dart/2))
    omega

abbrev FlagInput := prodBitEncoding Row_blackFaceNativeSocketNumbering exteriorSiteFlagBits

/-- One original arm supplies one socket. One original leaf supplies
the two distinct matrix sockets at the same old dart. -/
def checkerboardSiteFlagSockets (negative : List ℕ) (flag : ExteriorSiteFlag) : List CheckerboardSocketAddress :=
  if flag.2.1 then
    [(checkerboardBlackSocketPair negative.length flag.2.2).2.1,(checkerboardBlackSocketPair negative.length flag.2.2).2.2]
  else
    [(!decide (flag.2.2 % 2 = 1),negative.idxOf (flag.2.2/2))]

/-- The polynomial-time program sending `(negative,flag)` to `checkerboardSiteFlagSockets negative
    flag`. -/
def checkerboardSiteFlagSocketsProgram :
    Program (List ℕ × ExteriorSiteFlag) (List CheckerboardSocketAddress) FlagInput Addresses :=
  let negative := projectFirst Row_blackFaceNativeSocketNumbering exteriorSiteFlagBits
  let flag := projectSecond Row_blackFaceNativeSocketNumbering exteriorSiteFlagBits
  let tag := (projectSecond N_blackFaceNativeSocketNumbering (prodBitEncoding B_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering)).comp flag
  let dart := (projectSecond B_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering).comp tag
  let leaf := (projectFirst B_blackFaceNativeSocketNumbering N_blackFaceNativeSocketNumbering).comp tag
  let black := checkerboardBlackSocketPairProgram.comp (((lengthFramedList N_blackFaceNativeSocketNumbering).comp negative).fanout dart)
  let blackSockets := (listFixedPrograms Pair_blackFaceNativeSocketNumbering Address [projectFirst Address Address,projectSecond Address Address]).comp
    ((projectSecond N_blackFaceNativeSocketNumbering Pair_blackFaceNativeSocketNumbering).comp black)
  let negated := (ofFiniteDomain B_blackFaceNativeSocketNumbering B_blackFaceNativeSocketNumbering Bool.not).comp (parity.comp dart)
  let rank := (firstIndexFramedList N_blackFaceNativeSocketNumbering).comp ((divTwo.comp dart).fanout negative)
  let signed := (singletonFramedList Address).comp (negated.fanout rank)
  (selectByBool Addresses).comp (leaf.fanout (blackSockets.fanout signed))

/-- The site flag sockets program computes `checkerboardSiteFlagSockets negative flag`. -/
@[simp] theorem checkerboardSiteFlagSocketsProgram_run (negative : List ℕ) (flag : ExteriorSiteFlag) :
    checkerboardSiteFlagSocketsProgram.run (negative,flag) = checkerboardSiteFlagSockets negative flag := by
  simp only [checkerboardSiteFlagSocketsProgram,checkerboardSiteFlagSockets,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,lengthFramedList_run,checkerboardBlackSocketPairProgram_run,parity_run,
    singletonFramedList_run,listFixedPrograms_run,List.map_cons,List.map_nil,firstIndexFramedList_run,selectByBool_run,divTwo_run]
  rfl

/-- A signed site flag addresses the same socket as the signed
operator at this old edge and endpoint. -/
theorem checkerboardSiteFlagSockets_arm (e : PublicNegativeEdge input success) (dir : Bool) :
    checkerboardSiteFlagSockets (publicNegativeRoster input)
      (checkerboardArmAt input (publicBlockEdgeDart input e.val dir)) =
        [checkerboardNativeSharedAddress input success (.inl (e,dir))] := by
  have edge : (publicBlockEdgeDart input e.val dir).val / 2 = e.val.val :=
    congrArg Fin.val (publicBlockFaceEdge_edgeDart input e.val dir)
  simp only [checkerboardSiteFlagSockets,checkerboardArmAt,Bool.false_eq_true,ite_false,
    checkerboardNativeSharedAddress_signed,publicNegativeEdgeRank_val,edge]
  cases dir <;> simp

/-- The site and the face carry the same two addresses for the
same black visit, including repeated visits to one original vertex. -/
theorem checkerboardSiteFlagSockets_leaf (d : PublicBlackDart input) :
    checkerboardSiteFlagSockets (publicNegativeRoster input) (checkerboardLeafAt input d.val) =
      [checkerboardNativeSharedAddress input success (.inr (d,0)),
        checkerboardNativeSharedAddress input success (.inr (d,1))] := rfl

end SymPlGH.Record
