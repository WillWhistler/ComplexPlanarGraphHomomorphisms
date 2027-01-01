module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRoster
public import SymPlGH.Problem.BlackFace.BlackFaceOriginalMarkedSite
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Read the literal site circuit plan from the seeded graph

Each signed arm pays for a head and each remaining work pair
pays for a split. The plan retains both shore bands and the
original mark rows. An empty arm word selects the isolated point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open scoped Classical

abbrev N_blackFaceNativeSitePlans := natBitEncoding
abbrev U_blackFaceNativeSitePlans := unaryNatBitEncoding
abbrev W_blackFaceNativeSitePlans := listBitEncoding N_blackFaceNativeSitePlans
abbrev B_blackFaceNativeSitePlans := boolBitEncoding
abbrev BlackFaceNativeSitePlans.Sockets := listBitEncoding checkerboardSocketAddressBits
open BlackFaceNativeSitePlans
abbrev Flag_blackFaceNativeSitePlans := prodBitEncoding exteriorSiteFlagBits Sockets
abbrev Rows_blackFaceNativeSitePlans := listBitEncoding Flag_blackFaceNativeSitePlans
abbrev BlackFaceNativeSitePlans.Control := checkerboardSiteSocketControlBits

def isSignedArm : Program (ExteriorSiteFlag × List CheckerboardSocketAddress) Bool Flag_blackFaceNativeSitePlans B_blackFaceNativeSitePlans :=
  let flag := projectFirst exteriorSiteFlagBits Sockets
  let role := (projectFirst B_blackFaceNativeSitePlans N_blackFaceNativeSitePlans).comp ((projectSecond N_blackFaceNativeSitePlans (prodBitEncoding B_blackFaceNativeSitePlans N_blackFaceNativeSitePlans)).comp flag)
  (ofFiniteDomain B_blackFaceNativeSitePlans B_blackFaceNativeSitePlans Bool.not).comp role

private theorem isSignedArm_run (flag : ExteriorSiteFlag × List CheckerboardSocketAddress) :
    isSignedArm.run flag = !flag.1.2.1 := by
  simp [isSignedArm]

/-- Use unary count frames supplied by the actual old arm rows. -/
def checkerboardSiteArmCountProgram : Program CheckerboardSiteSocketControl ℕ Control U_blackFaceNativeSitePlans :=
  ((framedListLengthUnary Flag_blackFaceNativeSitePlans).comp (filterFramedList isSignedArm)).comp (projectFirst Rows_blackFaceNativeSitePlans W_blackFaceNativeSitePlans)

/-- Running `checkerboardSiteArmCountProgram` on `raw` returns `(raw.1.filter fun flag =>
    !flag.1.2.1).length`. -/
theorem checkerboardSiteArmCountProgram_run (raw : CheckerboardSiteSocketControl) :
    checkerboardSiteArmCountProgram.run raw = (raw.1.filter fun flag => !flag.1.2.1).length := by
  simp only [checkerboardSiteArmCountProgram,Program.comp_run,projectFirst_run,
    framedListLengthUnary_run,filterFramedList_run]
  have reads : isSignedArm.run = fun p => !p.1.2.1 := funext isSignedArm_run
  rw [reads]

/-- The arm count program reads the number of arms from a site control row. -/
theorem checkerboardSiteArmCountProgram_control (negative : List ℕ) (row : CheckerboardSiteControl) :
    checkerboardSiteArmCountProgram.run (checkerboardSiteSocketControl negative row) =
      (checkerboardArmWord row.1).length := by
  rw [checkerboardSiteArmCountProgram_run]
  unfold checkerboardSiteSocketControl checkerboardArmWord
  rw [List.filter_map]
  rw [List.length_map]
  rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side target : Bool} {grade leaf : R.PortCurrent}
    (D : CheckerboardSiteCouponMenu R side target grade leaf)

private abbrev Schedule := siteCouponScheduleBits P
private abbrev Optional := optionBitEncoding (Schedule (P := P))

variable {left_grade right_grade : R.PortCurrent}
    (leftMenu : CheckerboardSiteCouponMenu R false target left_grade leaf)
    (rightMenu : CheckerboardSiteCouponMenu R true target right_grade leaf)

private abbrev SiteRows := listBitEncoding Control
private abbrev Signed := listBitEncoding checkerboardSocketPairBits
private abbrev Faces := prodBitEncoding Signed (listBitEncoding Signed)
private abbrev Suffix := prodBitEncoding Signed Faces

variable (source : SeededCheckerboardInput P)

private abbrev input := source.source.graph

end SymPlGH.Record
