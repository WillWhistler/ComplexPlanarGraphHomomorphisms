module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu
public import SymPlGH.Problem.Native.NativeRailRosterProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Literal local numbering of a checkerboard site circuit

The open fine-colour input, signed arms and ordered face
rails have separate addresses. Every split consumes the old
work pair, and gives one pair to its head and another to the
next split. At the last head the remaining work pair goes
straight to the head. Local private ranges are allocated by
the same native roster writer as the outer checkerboard.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

abbrev N_nativeCheckerboardSiteLayout := natBitEncoding
abbrev U_nativeCheckerboardSiteLayout := unaryNatBitEncoding
private abbrev W := listBitEncoding N_nativeCheckerboardSiteLayout
abbrev NativeCheckerboardSiteLayout.Socket := templateSocketBits
open NativeCheckerboardSiteLayout
abbrev NativeCheckerboardSiteLayout.Sockets := listBitEncoding Socket
abbrev NativeCheckerboardSiteLayout.At := prodBitEncoding N_nativeCheckerboardSiteLayout N_nativeCheckerboardSiteLayout
abbrev Counts_nativeCheckerboardSiteLayout := prodBitEncoding U_nativeCheckerboardSiteLayout U_nativeCheckerboardSiteLayout

def NativeCheckerboardSiteLayout.tailStart (side : Bool) (n : ℕ) : ℕ :=
  1+(n+1)+(if side then 0 else (n+1)+(n+1))

def workTail (side : Bool) (n i j : ℕ) : TemplateSocket :=
  (side,tailStart side n + (i+i) + j)

def headFeed (side : Bool) (n i j : ℕ) : TemplateSocket :=
  (side,tailStart side n + ((n+1)+(n+1)) + (i+i) + j)

def faceRail (side : Bool) (n i j : ℕ) : TemplateSocket :=
  (false,(if side then 0 else 1+(n+1)) + (i+i) + j)

/-- The initial work pair is emitted by the unique root. -/
def checkerboardLocalRootAddresses (side : Bool) (n : ℕ) : List TemplateSocket :=
  [(side,0),workTail side n 0 0,workTail side n 0 1]

/-- Work inputs in physical reverse order, then the head feed and tail. -/
def checkerboardLocalSplitAddresses (side : Bool) (n i : ℕ) : List TemplateSocket :=
  [workTail side n i 1,workTail side n i 0,headFeed side n i 0,headFeed side n i 1,
    workTail side n (i+1) 0,workTail side n (i+1) 1]

/-- At the last head use the last work pair. Its outputs always
have the same three original roles. -/
def checkerboardLocalHeadAddresses (side last : Bool) (n i : ℕ) : List TemplateSocket :=
  let input := if last then workTail side n i else headFeed side n i
  [input 1,input 0,(side,i+1),faceRail side n i 0,faceRail side n i 1]

/-- The reserved shared prefixes include the old fine-colour
input, and the same-shore two-port work and feed intervals. -/
def checkerboardLocalSiteCounts (side : Bool) (n : ℕ) : ℕ × ℕ :=
  let m := n+1
  let site := tailStart side n+(m+m)+(n+n)
  if side then (m+m,site) else (site,0)

def NativeCheckerboardSiteLayout.stageCount : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout := projectFirst N_nativeCheckerboardSiteLayout N_nativeCheckerboardSiteLayout
def stageIndex : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout := projectSecond N_nativeCheckerboardSiteLayout N_nativeCheckerboardSiteLayout

def addOne_nativeCheckerboardSiteLayout : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout :=
  add.comp (stageCount.fanout (constant At N_nativeCheckerboardSiteLayout 1))

def tailStartProgram (side : Bool) : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout :=
  let m := addOne_nativeCheckerboardSiteLayout
  let matrix := if side then constant At N_nativeCheckerboardSiteLayout 0 else add.comp (m.fanout m)
  let rootAndArms := add.comp ((constant At N_nativeCheckerboardSiteLayout 1).fanout m)
  add.comp (rootAndArms.fanout matrix)

private theorem tailStartProgram_run (side : Bool) (n i : ℕ) :
    (tailStartProgram side).run (n,i) = tailStart side n := by
  cases side <;> simp [tailStartProgram,addOne_nativeCheckerboardSiteLayout,stageCount,tailStart]

def withSocket (side : Bool) (number : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout) :
    Program (ℕ × ℕ) TemplateSocket At Socket :=
  (constant At boolBitEncoding side).fanout number

def pairSocket (side : Bool) (base : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout)
    (index : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout) (rail : ℕ) : Program (ℕ × ℕ) TemplateSocket At Socket :=
  let block := add.comp (index.fanout index)
  let off := add.comp (base.fanout block)
  withSocket side (add.comp (off.fanout (constant At N_nativeCheckerboardSiteLayout rail)))

private theorem pairSocket_run (side : Bool) (base index : Program (ℕ × ℕ) ℕ At N_nativeCheckerboardSiteLayout)
    (rail n i : ℕ) :
    (pairSocket side base index rail).run (n,i) =
      (side,base.run (n,i)+(index.run (n,i)+index.run (n,i))+rail) := by
  simp [pairSocket,withSocket]

def workSocket (side : Bool) := pairSocket side (tailStartProgram side)

def feedSocket (side : Bool) (rail : ℕ) : Program (ℕ × ℕ) TemplateSocket At Socket :=
  let m := addOne_nativeCheckerboardSiteLayout
  let first := add.comp ((tailStartProgram side).fanout (add.comp (m.fanout m)))
  pairSocket side first stageIndex rail

def leafSocket (side : Bool) (rail : ℕ) : Program (ℕ × ℕ) TemplateSocket At Socket :=
  let base := if side then constant At N_nativeCheckerboardSiteLayout 0 else add.comp ((constant At N_nativeCheckerboardSiteLayout 1).fanout addOne_nativeCheckerboardSiteLayout)
  pairSocket false base stageIndex rail

def rootSocketsProgram (side : Bool) : Program (ℕ × ℕ) (List TemplateSocket) At Sockets :=
  let zero := constant At N_nativeCheckerboardSiteLayout 0
  listFixedPrograms At Socket [withSocket side zero,workSocket side zero 0,workSocket side zero 1]

private theorem rootSocketsProgram_run (side : Bool) (n i : ℕ) :
    (rootSocketsProgram side).run (n,i) = checkerboardLocalRootAddresses side n := by
  simp [rootSocketsProgram,checkerboardLocalRootAddresses,workSocket,pairSocket_run,withSocket,
    workTail,tailStartProgram_run]

def splitSocketsProgram (side : Bool) : Program (ℕ × ℕ) (List TemplateSocket) At Sockets :=
  let next := add.comp (stageIndex.fanout (constant At N_nativeCheckerboardSiteLayout 1))
  listFixedPrograms At Socket
    [workSocket side stageIndex 1,workSocket side stageIndex 0,feedSocket side 0,feedSocket side 1,
      workSocket side next 0,workSocket side next 1]

private theorem splitSocketsProgram_run (side : Bool) (n i : ℕ) :
    (splitSocketsProgram side).run (n,i) = checkerboardLocalSplitAddresses side n i := by
  simp [splitSocketsProgram,checkerboardLocalSplitAddresses,workSocket,feedSocket,pairSocket_run,
    workTail,headFeed,stageIndex,tailStartProgram_run,addOne_nativeCheckerboardSiteLayout,stageCount]

def headSocketsProgram (side last : Bool) : Program (ℕ × ℕ) (List TemplateSocket) At Sockets :=
  let source := if last then workSocket side stageIndex else feedSocket side
  let arm := withSocket side (add.comp (stageIndex.fanout (constant At N_nativeCheckerboardSiteLayout 1)))
  listFixedPrograms At Socket [source 1,source 0,arm,leafSocket side 0,leafSocket side 1]

private theorem headSocketsProgram_run (side last : Bool) (n i : ℕ) :
    (headSocketsProgram side last).run (n,i) = checkerboardLocalHeadAddresses side last n i := by
  cases side <;> cases last <;>
    simp [headSocketsProgram,checkerboardLocalHeadAddresses,workSocket,feedSocket,
      leafSocket,pairSocket_run,withSocket,workTail,headFeed,faceRail,stageIndex,
      tailStartProgram_run,addOne_nativeCheckerboardSiteLayout,stageCount]

def localSiteCountsProgram (side : Bool) : Program ℕ (ℕ × ℕ) U_nativeCheckerboardSiteLayout Counts_nativeCheckerboardSiteLayout :=
  let n := Program.identity U_nativeCheckerboardSiteLayout
  let m := successorUnary
  let rails := addUnary.comp (m.fanout m)
  let copies := addUnary.comp (n.fanout n)
  let rootArms := successorUnary.comp m
  let outputs := addUnary.comp (rootArms.fanout (if side then constant U_nativeCheckerboardSiteLayout U_nativeCheckerboardSiteLayout 0 else rails))
  let allSite := addUnary.comp ((addUnary.comp (outputs.fanout rails)).fanout copies)
  if side then rails.fanout allSite else allSite.fanout (constant U_nativeCheckerboardSiteLayout U_nativeCheckerboardSiteLayout 0)

private theorem localSiteCountsProgram_run (side : Bool) (n : ℕ) :
    (localSiteCountsProgram side).run n = checkerboardLocalSiteCounts side n := by
  cases side <;>
    simp [localSiteCountsProgram,checkerboardLocalSiteCounts,tailStart,Nat.add_comm]

variable {l r : ℕ} (P : Presentation l r)

abbrev Local_nativeCheckerboardSiteLayout := localCouponBits P
abbrev E_nativeCheckerboardSiteLayout := templateOccurrenceBits P
abbrev Many := listBitEncoding (E_nativeCheckerboardSiteLayout P)

/-- The coupon's own physical numbering and the named shared
addresses occur in the same order. -/
def checkerboardSiteCouponAt (coupon : LocalCoupon P) (addresses : List TemplateSocket) : TemplateOccurrence P :=
  (coupon.1,(coupon.2,(List.range addresses.length,addresses)))

def placeCouponProgram : Program (LocalCoupon P × List TemplateSocket) (TemplateOccurrence P)
    (prodBitEncoding (Local_nativeCheckerboardSiteLayout P) Sockets) (E_nativeCheckerboardSiteLayout P) :=
  let coupon := projectFirst (Local_nativeCheckerboardSiteLayout P) Sockets
  let shared := projectSecond (Local_nativeCheckerboardSiteLayout P) Sockets
  let input := (projectFirst (fieldedInputBits P) Sockets).comp coupon
  let ports := (projectSecond (fieldedInputBits P) Sockets).comp coupon
  let order := unaryRange.comp ((framedListLengthUnary Socket).comp shared)
  input.fanout (ports.fanout (order.fanout shared))

private theorem placeCouponProgram_run (coupon : LocalCoupon P) (addresses : List TemplateSocket) :
    (placeCouponProgram P).run (coupon,addresses) = checkerboardSiteCouponAt P coupon addresses := by
  simp [placeCouponProgram,checkerboardSiteCouponAt]

abbrev Step_nativeCheckerboardSiteLayout := prodBitEncoding (Local_nativeCheckerboardSiteLayout P) (Local_nativeCheckerboardSiteLayout P)

def placeStepProgram (side : Bool) :
    Program (ℕ × (ℕ × (LocalCoupon P × LocalCoupon P))) (List (TemplateOccurrence P))
      (prodBitEncoding N_nativeCheckerboardSiteLayout (prodBitEncoding N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P))) (Many P) :=
  let indexed := projectSecond N_nativeCheckerboardSiteLayout (prodBitEncoding N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P))
  let context := (projectFirst N_nativeCheckerboardSiteLayout (prodBitEncoding N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P))).fanout
    ((projectFirst N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P)).comp indexed)
  let pieces := (projectSecond N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P)).comp indexed
  let split := (placeCouponProgram P).comp
    (((projectFirst (Local_nativeCheckerboardSiteLayout P) (Local_nativeCheckerboardSiteLayout P)).comp pieces).fanout ((splitSocketsProgram side).comp context))
  let head := (placeCouponProgram P).comp
    (((projectSecond (Local_nativeCheckerboardSiteLayout P) (Local_nativeCheckerboardSiteLayout P)).comp pieces).fanout ((headSocketsProgram side false).comp context))
  listFixedPrograms (prodBitEncoding N_nativeCheckerboardSiteLayout (prodBitEncoding N_nativeCheckerboardSiteLayout (Step_nativeCheckerboardSiteLayout P))) (E_nativeCheckerboardSiteLayout P) [split,head]

private theorem placeStepProgram_run (side : Bool) (n i : ℕ) (pieces : LocalCoupon P × LocalCoupon P) :
    (placeStepProgram P side).run (n,(i,pieces)) =
      [checkerboardSiteCouponAt P pieces.1 (checkerboardLocalSplitAddresses side n i),
        checkerboardSiteCouponAt P pieces.2 (checkerboardLocalHeadAddresses side false n i)] := by
  simp [placeStepProgram,placeCouponProgram_run,splitSocketsProgram_run,headSocketsProgram_run]

/-- Place the selected root, successive split/head pairs and the
last head in one deterministic original-palette roster. -/
def checkerboardLocalSiteRoster (side : Bool) (n : ℕ) (parts : SiteCouponSchedule P) : List (TemplateOccurrence P) :=
  checkerboardSiteCouponAt P parts.1 (checkerboardLocalRootAddresses side n) ::
    ((parts.2.1.mapIdx (fun i pieces =>
      [checkerboardSiteCouponAt P pieces.1 (checkerboardLocalSplitAddresses side n i),
        checkerboardSiteCouponAt P pieces.2 (checkerboardLocalHeadAddresses side false n i)])).flatten ++
      [checkerboardSiteCouponAt P parts.2.2 (checkerboardLocalHeadAddresses side true n n)])

abbrev NativeCheckerboardSiteLayout.Parts := siteCouponScheduleBits P
abbrev StepWord := listBitEncoding (Step_nativeCheckerboardSiteLayout P)
abbrev Back := prodBitEncoding (StepWord P) (Local_nativeCheckerboardSiteLayout P)

def localSiteRosterProgram (side : Bool) :
    Program (ℕ × SiteCouponSchedule P) (List (TemplateOccurrence P))
      (prodBitEncoding N_nativeCheckerboardSiteLayout (Parts P)) (Many P) :=
  let n := projectFirst N_nativeCheckerboardSiteLayout (Parts P)
  let parts := projectSecond N_nativeCheckerboardSiteLayout (Parts P)
  let root := (projectFirst (Local_nativeCheckerboardSiteLayout P) (Back P)).comp parts
  let back := (projectSecond (Local_nativeCheckerboardSiteLayout P) (Back P)).comp parts
  let steps := (projectFirst (StepWord P) (Local_nativeCheckerboardSiteLayout P)).comp back
  let last := (projectSecond (StepWord P) (Local_nativeCheckerboardSiteLayout P)).comp back
  let start := (placeCouponProgram P).comp
    (root.fanout ((rootSocketsProgram side).comp (n.fanout (constant (prodBitEncoding N_nativeCheckerboardSiteLayout (Parts P)) N_nativeCheckerboardSiteLayout 0))))
  let middle := (flattenFramedList (E_nativeCheckerboardSiteLayout P)).comp
    ((retainedWordRow (placeStepProgram P side)).comp (n.fanout ((enumerateFramedList (Step_nativeCheckerboardSiteLayout P)).comp steps)))
  let finish := (placeCouponProgram P).comp
    (last.fanout ((headSocketsProgram side true).comp (n.fanout n)))
  let append := appendFramedList (E_nativeCheckerboardSiteLayout P)
  let singleton := singletonFramedList (E_nativeCheckerboardSiteLayout P)
  append.comp ((singleton.comp start).fanout (append.comp (middle.fanout (singleton.comp finish))))

private theorem localSiteRosterProgram_run (side : Bool) (n : ℕ) (parts : SiteCouponSchedule P) :
    (localSiteRosterProgram P side).run (n,parts) = checkerboardLocalSiteRoster P side n parts := by
  simp only [localSiteRosterProgram,checkerboardLocalSiteRoster,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,appendFramedList_run,singletonFramedList_run,
    flattenFramedList_run,placeCouponProgram_run,rootSocketsProgram_run,headSocketsProgram_run,
    retainedWordRow_run,enumerateFramedList_run,List.singleton_append]
  congr 2
  rw [List.mapIdx_eq_ofFn,List.map_ofFn,List.mapIdx_eq_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact placeStepProgram_run P side n i.val (parts.2.1.get i)

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {P} {R : ResiduePalette P} {side : Bool} {grade leaf : R.PortCurrent}
    (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- Print the open site's original edge occurrences and literal
mark rows from its paid number of preceding splits. -/
def checkerboardLocalSiteLayoutProgram :
    Program ℕ NativeRailPlacement U_nativeCheckerboardSiteLayout nativeRailPlacementBits :=
  let roster := (localSiteRosterProgram P side).comp
    (unaryToBinary.fanout D.siteCouponScheduleProgram)
  (templateRosterProgram P).comp ((localSiteCountsProgram side).fanout roster)

/-- The local site layout program at size `n` returns the template roster layout of the local site
    roster for the coupon schedule at `n`. -/
theorem checkerboardLocalSiteLayoutProgram_run (n : ℕ) :
    (checkerboardLocalSiteLayoutProgram D).run n =
      templateRosterLayout P (checkerboardLocalSiteCounts side n)
        (checkerboardLocalSiteRoster P side n (D.siteCouponSchedule n)) := by
  simp only [checkerboardLocalSiteLayoutProgram,Program.comp_run,Program.fanout_run,
    localSiteCountsProgram_run,localSiteRosterProgram_run,siteCouponScheduleProgram_run,
    unaryToBinary_run,templateRosterProgram_run]

end SymPlGH.Record
