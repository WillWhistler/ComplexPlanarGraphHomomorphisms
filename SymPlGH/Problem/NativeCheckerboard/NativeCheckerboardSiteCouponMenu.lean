module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSite
public import SymPlGH.Problem.Native.NativeRailTemplateExact
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Finite local graph menu for the checkerboard site circuit

The work current depends on the remaining arm count modulo a
fixed period. Each residue supplies the actual split and root of
that current. Retagging a current keeps the native graph and all
physical marks and ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side target : Bool} {grade leaf : R.PortCurrent}

private theorem tailCurrent_period_multiple (period : ℕ) (neutral : period • grade = 0)
    (n k : ℕ) : checkerboardTailCurrent grade (n+k*period) = checkerboardTailCurrent grade n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,checkerboardTailCurrent_period grade _ period neutral,ih]

theorem tailCurrent_mod_add (period : ℕ) (neutral : period • grade = 0) (n room : ℕ) :
    checkerboardTailCurrent grade (n+room) = checkerboardTailCurrent grade (n%period+room) := by
  have count : n+room = n%period+room+(n/period)*period := by
    have exactSum := Nat.mod_add_div n period
    rw [Nat.mul_comm period] at exactSum
    omega
  rw [count,tailCurrent_period_multiple period neutral]

theorem workCurrent_mod (period : ℕ) (neutral : period • grade = 0) (n : ℕ) :
    checkerboardWorkCurrent grade n = checkerboardWorkCurrent grade (n%period) :=
  congrFun (tailCurrent_mod_add period neutral n 0) 0

/-- The single original colour input and its two-port work state. -/
abbrev CheckerboardSiteRoot (side : Bool) (grade : R.PortCurrent) (n : ℕ) :=
  MarkedRectangularOperator R (fun _ : Fin 1 => side) (checkerboardTailShore side)
    (fun _ => checkerboardWorkCurrent grade n) (checkerboardTailCurrent grade n)

/-- Actual roots and splits over one period, and the fixed last
head consuming the lowest-charge work pair. -/
structure CheckerboardSiteCouponMenu (R : ResiduePalette P) (side target : Bool)
    (grade leaf : R.PortCurrent) where
  period : ℕ
  positive : 0 < period
  neutral : period • grade = 0
  root : (k : Fin period) → CheckerboardSiteRoot (R := R) side grade k.val
  split : (k : Fin period) → CheckerboardSiteSplit (R := R) side grade k.val
  head : CheckerboardSiteHead (R := R) side target grade leaf

namespace CheckerboardSiteCouponMenu

variable (D : CheckerboardSiteCouponMenu R side target grade leaf)

def residue (n : ℕ) : Fin D.period := ⟨n%D.period,Nat.mod_lt n D.positive⟩

def recastCurrents {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p p' : Fin a → R.PortCurrent} {q q' : Fin b → R.PortCurrent}
    (A : MarkedRectangularOperator R u v p q) (pin : p = p') (out : q = q') :
    MarkedRectangularOperator R u v p' q' :=
  pin ▸ out ▸ A

@[simp] theorem recastCurrents_gadget {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p p' : Fin a → R.PortCurrent} {q q' : Fin b → R.PortCurrent}
    (A : MarkedRectangularOperator R u v p q) (pin : p = p') (out : q = q') :
    (recastCurrents A pin out).gadget = A.gadget := by
  subst p'
  subst q'
  rfl

/-- Read the exact fixed root at the requested remaining current. -/
def rootAt (n : ℕ) : CheckerboardSiteRoot (R := R) side grade n :=
  recastCurrents (D.root (D.residue n))
    (funext fun _ => (workCurrent_mod D.period D.neutral n).symm)
    (tailCurrent_mod_add D.period D.neutral n 0).symm

/-- Read the exact fixed split at the requested remaining current.
Its terminal head and carried tail have the required respective grades. -/
def splitAt (n : ℕ) : CheckerboardSiteSplit (R := R) side grade n :=
  recastCurrents (D.split (D.residue n))
    (tailCurrent_mod_add D.period D.neutral n 1).symm
    (congrArg (Fin.append (checkerboardTailCurrent grade 0))
      (tailCurrent_mod_add D.period D.neutral n 0).symm)

/-- The root coupon at `n` has the gadget of the root at its residue. -/
@[simp] theorem rootAt_gadget (n : ℕ) :
    (D.rootAt n).gadget = (D.root (D.residue n)).gadget := by
  unfold rootAt
  exact recastCurrents_gadget _ _ _

/-- The split coupon at size `n` is the split gadget at the residue of `n`. -/
@[simp] theorem splitAt_gadget (n : ℕ) :
    (D.splitAt n).gadget = (D.split (D.residue n)).gadget := by
  unfold splitAt
  exact recastCurrents_gadget _ _ _

/-- Numbered local graph with its physical contour, before joining
it to the rest of the site. -/
abbrev LocalCoupon (P : Presentation l r) := FieldedInput P × List TemplateSocket

/-- The bit encoding of local coupons. -/
abbrev localCouponBits (P : Presentation l r) :=
  prodBitEncoding (fieldedInputBits P) (listBitEncoding templateSocketBits)

/-- The local coupon of a boundary gadget. -/
def readCoupon {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word) : LocalCoupon P :=
  (G.input,List.ofFn (localSocketNumber ∘ G.ports))

abbrev N_nativeCheckerboardSiteCouponMenu := natBitEncoding
abbrev U_nativeCheckerboardSiteCouponMenu := unaryNatBitEncoding
abbrev NativeCheckerboardSiteCouponMenu.Local := localCouponBits P
open NativeCheckerboardSiteCouponMenu

def residueNumberProgram : Program ℕ ℕ N_nativeCheckerboardSiteCouponMenu N_nativeCheckerboardSiteCouponMenu :=
  (projectSecond N_nativeCheckerboardSiteCouponMenu N_nativeCheckerboardSiteCouponMenu).comp
    (naturalDivMod.comp ((Program.identity N_nativeCheckerboardSiteCouponMenu).fanout (constant N_nativeCheckerboardSiteCouponMenu N_nativeCheckerboardSiteCouponMenu D.period)))

@[simp] theorem residueNumberProgram_run (n : ℕ) :
    D.residueNumberProgram.run n = n%D.period := by
  simp [residueNumberProgram]

def menuProgram (fallback : LocalCoupon P) (pieces : Fin D.period → LocalCoupon P) :
    Program ℕ (LocalCoupon P) N_nativeCheckerboardSiteCouponMenu Local :=
  (selectFramedListGetD Local fallback).comp
    (D.residueNumberProgram.fanout (constant N_nativeCheckerboardSiteCouponMenu (listBitEncoding Local) (List.ofFn pieces)))

private theorem menuProgram_run (fallback : LocalCoupon P) (pieces : Fin D.period → LocalCoupon P)
    (n : ℕ) : (D.menuProgram fallback pieces).run n = pieces (D.residue n) := by
  simp only [menuProgram,Program.comp_run,Program.fanout_run,D.residueNumberProgram_run,constant_run,
    selectFramedListGetD_run,List.getElem?_ofFn,dite_eq_left (Nat.mod_lt n D.positive),Option.getD_some]
  rfl

/-- The polynomial-time program sending `n` to `readCoupon (D.rootAt n).gadget`. -/
def rootAtProgram : Program ℕ (LocalCoupon P) N_nativeCheckerboardSiteCouponMenu Local :=
  D.menuProgram (readCoupon D.head.gadget) (fun i => readCoupon (D.root i).gadget)

/-- The polynomial-time program sending `n` to `readCoupon (D.splitAt n).gadget`. -/
def splitAtProgram : Program ℕ (LocalCoupon P) N_nativeCheckerboardSiteCouponMenu Local :=
  D.menuProgram (readCoupon D.head.gadget) (fun i => readCoupon (D.split i).gadget)

/-- The root program at size `n` reads the root coupon gadget at `n`. -/
@[simp] theorem rootAtProgram_run (n : ℕ) :
    D.rootAtProgram.run n = readCoupon (D.rootAt n).gadget := by
  rw [rootAt_gadget]
  exact D.menuProgram_run _ _ n

/-- Running `D.splitAtProgram` on `n` returns `readCoupon (D.splitAt n).gadget`. -/
@[simp] theorem splitAtProgram_run (n : ℕ) :
    D.splitAtProgram.run n = readCoupon (D.splitAt n).gadget := by
  rw [splitAt_gadget]
  exact D.menuProgram_run _ _ n

/-- Root, successive split-and-head pairs from the largest
remaining current to the smallest, and the last head. -/
abbrev SiteCouponSchedule (P : Presentation l r) :=
  LocalCoupon P × (List (LocalCoupon P × LocalCoupon P) × LocalCoupon P)

abbrev NativeCheckerboardSiteCouponMenu.Step := prodBitEncoding (Local (P := P)) (Local (P := P))
abbrev NativeCheckerboardSiteCouponMenu.Steps := listBitEncoding (Step (P := P))

/-- The bit encoding of site coupon schedules. -/
abbrev siteCouponScheduleBits (P : Presentation l r) :=
  prodBitEncoding (Local (P := P)) (prodBitEncoding (Steps (P := P)) (Local (P := P)))

/-- The coupon schedule of a site. -/
def siteCouponSchedule (n : ℕ) : SiteCouponSchedule P :=
  (readCoupon (D.rootAt n).gadget,
    ((List.range n).reverse.map (fun k => (readCoupon (D.splitAt k).gadget,readCoupon D.head.gadget)),
      readCoupon D.head.gadget))

/-- The unary number of remaining arms supplies all split/head
copies, even though each piece comes from a fixed finite menu. -/
def siteCouponScheduleProgram : Program ℕ (SiteCouponSchedule P) U_nativeCheckerboardSiteCouponMenu (siteCouponScheduleBits P) :=
  let root := D.rootAtProgram.comp unaryToBinary
  let splitHead := D.splitAtProgram.fanout (constant N_nativeCheckerboardSiteCouponMenu Local (readCoupon D.head.gadget))
  let order := (reverseFramedList N_nativeCheckerboardSiteCouponMenu).comp unaryRange
  let steps := (mapFramedList splitHead).comp order
  root.fanout (steps.fanout (constant U_nativeCheckerboardSiteCouponMenu Local (readCoupon D.head.gadget)))

/-- The site coupon schedule program computes the site coupon schedule. -/
theorem siteCouponScheduleProgram_run (n : ℕ) :
    D.siteCouponScheduleProgram.run n = D.siteCouponSchedule n := by
  simp only [siteCouponScheduleProgram,siteCouponSchedule,Program.comp_run,Program.fanout_run,
    unaryToBinary_run,mapFramedList_run,reverseFramedList_run,unaryRange_run,rootAtProgram_run,constant_run]
  apply congrArg (fun words => (readCoupon (D.rootAt n).gadget,(words,readCoupon D.head.gadget)))
  apply List.map_congr_left
  intro k _
  simp only [Program.fanout_run,D.splitAtProgram_run,constant_run]

end CheckerboardSiteCouponMenu
end SymPlGH.TwoSorted.MarkedRectangularOperator
