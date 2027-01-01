module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroTrackCharge
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring

/-!
# Commit the ordered contacts for the affected physical tracks
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev CheckerboardMacroTrackOrders.Layout := checkerboardMacroPlacementBits
open CheckerboardMacroTrackOrders
abbrev CheckerboardMacroTrackOrders.Order := checkerboardMacroTrackOrderBits
abbrev CheckerboardMacroTrackOrders.Orders := listBitEncoding Order

/-- Charge each amended contact row once for each written track order. -/
def checkerboardMacroTrackOrdersCharge (written : List CheckerboardMacroTrackOrder) : ℕ :=
  (written.map checkerboardMacroTrackOrderCharge).sum

private theorem trackOrders_size (old : CheckerboardMacroPlacement) (written : List CheckerboardMacroTrackOrder) :
    Layout.size (stateAfter checkerboardMacroTrackRenumberProgram.run old written) ≤
      Layout.size old + checkerboardMacroTrackOrdersCharge written := by
  induction written generalizing old with
  | nil => simp [checkerboardMacroTrackOrdersCharge]
  | cons order written ih =>
    change Layout.size (stateAfter checkerboardMacroTrackRenumberProgram.run
      (checkerboardMacroTrackRenumberProgram.run (old,order)) written) ≤ _
    calc
      _ ≤ Layout.size (checkerboardMacroTrackRenumberProgram.run (old,order)) +
          checkerboardMacroTrackOrdersCharge written := ih _
      _ ≤ (Layout.size old + checkerboardMacroTrackOrderCharge order) +
          checkerboardMacroTrackOrdersCharge written :=
        Nat.add_le_add_right (checkerboardMacroTrackRenumberProgram_size old order) _
      _ = _ := by
        simp only [checkerboardMacroTrackOrdersCharge,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem orderCharge_bound (order : CheckerboardMacroTrackOrder) (bound : ℕ)
    (fits : Order.size order ≤ bound) :
    checkerboardMacroTrackOrderCharge order ≤ 32*(bound+1)^2 := by
  have changed : order.2.length ≤ bound+1 := by
    have sub := length_le_listBitEncodingSize natBitEncoding order.2
    have data := fits
    change (prodBitEncoding (sumBitEncoding natBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding)).size order ≤ bound at data
    rcases order with ⟨track,sites⟩
    rw [prodBitEncoding_size] at data
    dsimp only at data sub ⊢
    omega
  change 4*(8*(Order.size order+1))*order.2.length ≤ _
  calc
    _ ≤ 4*(8*(bound+1))*(bound+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 8 (Nat.add_le_add_right fits 1))) changed
    _ = _ := by ring


/-- The encoded size of a contact-order list bounds its total layout charge. -/
theorem checkerboardMacroTrackOrdersCharge_le_of_size
    (written : List CheckerboardMacroTrackOrder) (bound : ℕ) (fits : Orders.size written ≤ bound) :
    checkerboardMacroTrackOrdersCharge written ≤ 32*(bound+1)^3 := by
  have each (q : ℕ) (used : q ∈ written.map checkerboardMacroTrackOrderCharge) : q ≤ 32*(bound+1)^2 := by
    obtain ⟨order,found,rfl⟩ := List.mem_map.mp used
    exact orderCharge_bound order bound
      ((bitEncoding_size_le_listBitEncoding_size_of_mem Order written order found).trans fits)
  calc
    _ ≤ written.length*(32*(bound+1)^2) := by
      simpa [checkerboardMacroTrackOrdersCharge,nsmul_eq_mul] using
        List.sum_le_length_nsmul (written.map checkerboardMacroTrackOrderCharge) (32*(bound+1)^2) each
    _ ≤ (bound+1)*(32*(bound+1)^2) :=
      Nat.mul_le_mul_right _ ((length_le_listBitEncodingSize Order written).trans (fits.trans (Nat.le_succ _)))
    _ = _ := by ring

theorem trackOrders_intermediate :
    IntermediateStateSizeBound Layout Order checkerboardMacroTrackRenumberProgram.run (monomialMajorant 33 3) := by
  intro old written consumed suffix known
  let n := (inputEncoding Layout Order).size (old,written)
  have inSize : n = 2*Layout.size old+1+Orders.size written :=
    prodBitEncoding_size Layout Orders (old,written)
  have supplied : Orders.size written ≤ n := by omega
  have oldSize : Layout.size old ≤ n := by omega
  have prefix_fits : Orders.size consumed ≤ n := by
    apply (listBitEncoding_size_le_of_sublist Order _).trans supplied
    exact (show consumed <+: written from ⟨suffix,known.symm⟩).sublist
  have spent := checkerboardMacroTrackOrdersCharge_le_of_size consumed n prefix_fits
  have atLeast : n+1 ≤ (n+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := n+1) (by omega) (show 1 ≤ 3 by decide)
  rw [monomialMajorant_eval]
  change Layout.size (stateAfter checkerboardMacroTrackRenumberProgram.run old consumed) ≤ 33*(n+1)^3
  calc
    _ ≤ Layout.size old + checkerboardMacroTrackOrdersCharge consumed := trackOrders_size old consumed
    _ ≤ (n+1)^3 + 32*(n+1)^3 :=
      Nat.add_le_add (oldSize.trans ((Nat.le_succ n).trans atLeast)) spent
    _ = _ := by ring

/-- Apply the written contact order for each track to the same issued
layout. Site names and directed sockets remain fixed. -/
def checkerboardMacroTrackOrdersProgram :
    Program (CheckerboardMacroPlacement × List CheckerboardMacroTrackOrder) CheckerboardMacroPlacement
      (inputEncoding Layout Order) Layout :=
  threadedListFold Layout Order checkerboardMacroTrackRenumberProgram 33 3 trackOrders_intermediate

end SymPlGH.Record
