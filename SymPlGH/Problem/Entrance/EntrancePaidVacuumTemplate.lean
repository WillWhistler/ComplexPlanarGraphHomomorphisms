module

public import SymPlGH.Problem.CompletedEntranceVacuumAttachment
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import PlanarHom.Complexity

/-!
# Emit the actual paid source and both original port names

The bank number fixes the graph and its original field payment.
The only variable data added to the two output vertices are the
shared addresses of the matching completed-coupon inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

abbrev Scale (P : Presentation l r) : BitEncoding P.field.K :=
  (PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis).toFinEncoding
abbrev N_entrancePaidVacuumTemplate := natBitEncoding
abbrev EntrancePaidVacuumTemplate.Names := listBitEncoding templateSocketBits
open EntrancePaidVacuumTemplate
abbrev EntrancePaidVacuumTemplate.Receipt (P : Presentation l r) := prodBitEncoding (localCouponBits P) (Scale P)
abbrev EntrancePaidVacuumTemplate.Ready (P : Presentation l r) := prodBitEncoding (templateOccurrenceBits P) (Scale P)

/-- Keep the whole original graph and its exact scalar in the
same fixed bank entry. -/
def paidVacuumReceipt (x : D.Label) : LocalCoupon P × P.field.K :=
  let paid := D.paidPacketVacuum x
  (readCoupon paid.placed.gadget,paid.scale)

def receiptAt (number : ℕ) : Option (LocalCoupon P × P.field.K) :=
  if known : number < Nat.card D.Label then
    some (D.paidVacuumReceipt ((ActualCurrentBank.numbering D.finiteHost).symm ⟨number,known⟩))
  else none

/-- Each paid source, including its fixed field factor, is a
literal constant in the bank table. -/
def paidVacuumReceiptProgram : Program ℕ (Option (LocalCoupon P × P.field.K)) N_entrancePaidVacuumTemplate (optionBitEncoding (Receipt P)) :=
  fixedFiniteValueTableProgram N_entrancePaidVacuumTemplate (optionBitEncoding (Receipt P)) (List.range (Nat.card D.Label)) D.receiptAt none

/-- The paid vacuum receipt program returns the receipt at each bank number. -/
theorem paidVacuumReceiptProgram_at (x : D.Label) :
    D.paidVacuumReceiptProgram.run (ActualCurrentBank.numbering D.finiteHost x).val = some (D.paidVacuumReceipt x) := by
  let n := ActualCurrentBank.numbering D.finiteHost x
  have known := n.isLt
  have lookup : D.paidVacuumReceiptProgram.run n.val = D.receiptAt n.val :=
    fixedFiniteValueTableProgram_mem N_entrancePaidVacuumTemplate (optionBitEncoding (Receipt P)) (List.range (Nat.card D.Label)) D.receiptAt
      none n.val (List.mem_range.mpr known)
  refine lookup.trans ?_
  rw [receiptAt,dite_eq_left known]
  exact congrArg (some ∘ D.paidVacuumReceipt) ((ActualCurrentBank.numbering D.finiteHost).symm_apply_apply x)

def placeReceipt : Program ((LocalCoupon P × P.field.K) × List TemplateSocket)
    (TemplateOccurrence P × P.field.K) (prodBitEncoding (Receipt P) Names) (Ready P) := by
  let rc := projectFirst (Receipt P) Names
  let localGraph := (projectFirst (localCouponBits P) (Scale P)).comp rc
  let field := (projectSecond (localCouponBits P) (Scale P)).comp rc
  let graph := (projectFirst (fieldedInputBits P) Names).comp localGraph
  let physical := (projectSecond (fieldedInputBits P) Names).comp localGraph
  let shared := projectSecond (Receipt P) Names
  let positions := constant (prodBitEncoding (Receipt P) Names) (listBitEncoding N_entrancePaidVacuumTemplate) [0,1]
  exact (graph.fanout (physical.fanout (positions.fanout shared))).fanout field

private theorem placeReceipt_run (c : LocalCoupon P × P.field.K) (ports : List TemplateSocket) :
    (placeReceipt (P := P)).run (c,ports) = ((c.1.1,c.1.2,[0,1],ports),c.2) := by
  simp only [placeReceipt,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,constant_run]

/-- Install the bank's two given shared names without changing
any of its actual local graph, contour or field payment. -/
def paidVacuumTemplateProgram : Program (ℕ × List TemplateSocket)
    (Option ((LocalCoupon P × P.field.K) × (TemplateOccurrence P × P.field.K))) (prodBitEncoding N_entrancePaidVacuumTemplate Names)
    (optionBitEncoding (prodBitEncoding (Receipt P) (Ready P))) :=
  (mapOptionWithRetained (placeReceipt (P := P)) (D.paidVacuumReceipt D.identityBankLabel)).comp
    ((D.paidVacuumReceiptProgram.comp (projectFirst N_entrancePaidVacuumTemplate Names)).fanout (projectSecond N_entrancePaidVacuumTemplate Names))

/-- The emitted source is the one with the same name and
oriented ports as the selected paid chart. -/
theorem paidVacuumTemplateProgram_at (x : D.Label) (shared : Fin 2 → TemplateSocket) :
    let paid := D.paidPacketVacuum x
    D.paidVacuumTemplateProgram.run ((ActualCurrentBank.numbering D.finiteHost x).val,List.ofFn shared) =
      some (D.paidVacuumReceipt x,
        ((paid.placed.gadget.input,List.ofFn (localSocketNumber ∘ D.paidVacuumPorts x),[0,1],List.ofFn shared),
          (paid.scale : P.field.K))) := by
  intro paid
  simp only [paidVacuumTemplateProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    paidVacuumReceiptProgram_at,mapOptionWithRetained_run,Option.map_some,placeReceipt_run]
  rfl

end SymPlGH.TwoSorted.NativeBankShoreData
