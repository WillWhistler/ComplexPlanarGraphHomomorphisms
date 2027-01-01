module

public import SymPlGH.Paper.Section15KernelAllPairs
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemClosed

/-!
# The cap tests at every record frame with the kernel tested at all pairs of cuts

The programs of the cap tests on the record legs (`CapTestPhysPrograms`) at every record frame of the
codes of the verification component, with the second test of Lemma 15.23 decided by one test at each
pair of cuts `e, e' ≤ h` (`EntryRouteClassInputs.nonempty_kernelInputs_allPairs`): the first test
is the disjunction over all cuts `e ≤ h` of the liveness at `e`, decided through the slot move
carrying `e` to the cut of the base point (`exists_liveProgram`), and the second test is the
disjunction over all pairs of cuts below the root (`EntryRouteClassInputs.capTestPhysPrograms_allPairs`). At every record frame the cell
premises give the inputs of the route at the class corners, the root a scalar of their whole lifts,
and the tests at every class corner with pairing programs correct below it
(`RNatCell.BentCellPremises.capClassCornerTestsAll`); hence the cap tests (`rnatCapTests_allPairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

namespace EntryRouteClassInputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteClassInputs I hatoms)

include A in
/-- **The programs of the cap tests on the record legs with the kernel at all pairs of cuts**: the
prefix test at the root is the disjunction of the tests at all cuts below the root, each carried by a
slot move to the cut of the base point, and the kernel test is the disjunction of the tests at all
pairs of cuts below the root. -/
theorem capTestPhysPrograms_allPairs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hRS : I.datum.RootScalarAt I.laws) (hroot : (WireCell.lifts A.C).Scalar I.datum.root)
    (hT : A.CapClassCornerTestsAll hs hb) (hp : (I.datum.adjoinWire A.W).PivotalBends')
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hQ : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse I.datum.IsLetterCap c) :
    CapTestPhysPrograms I C CL := by
  have hself := star_root_of_laws I.laws
  have hr : ∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ I.d :=
    readerCount_le_of_code (R := I.datum.adjoinWire A.W) I.code
  obtain ⟨Bg⟩ := nonempty_bigClasses A hs hb hT
  let F := Bg.toFrameInputs hs hb hRS hroot
  have htr : ∀ e : F.Wh.Atom, (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
      ∃ (g : (I.datum.adjoinWire A.W).Perms) (b : F.atoms), e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ b.1.1.1 :=
    fun e _ => exists_slot_translate_below A Bg hs hb hRS hroot e
  obtain ⟨lv, hlv⟩ := exists_liveProgram F hs hb hp hr htr
  -- the cuts below the root, and the test at each of them
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow (W := WireCell.lifts A.C) hroot (star_root_of_laws (adjoinWire_laws I.laws A.hW))
    (adjoinWire_laws I.laws A.hW).root_idem
  let M := Fintype.card S
  let progs : ℕ → Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB :=
    fun j => if h : j < M then lv ((Fintype.equivFin S).symm ⟨j, h⟩).1.1 else constant _ BB false
  have hpt₀ : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire A.W).signature [] w)
      (c : Expr (I.datum.adjoinWire A.W).signature w []), WembDom A.W I.laws I.datum.IsLetterCap t c →
      ∀ (ℓ : Expr.Labels (I.datum.adjoinWire A.W).Perms (I.datum.adjoinWire A.W).readerCount
        (Expr.comp (Bend.readAll t) c)) (n : ℕ),
        n ≤ (I.datum.adjoinWire A.W).capCount c → (I.datum.adjoinWire A.W).topLabel _ ℓ = 1 →
        (I.datum.adjoinWire A.W).lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 → ∀ i : S,
          ((dispatchProgram progs (List.range M)).run ((n, ((Expr.comp (Bend.readAll t) c).tokens,
              Expr.encode I.code hr _ ℓ)), (Fintype.equivFin S i).val) = true ↔
            ∃ s, (I.datum.adjoinWire A.W).spineNZ (adjoinWire_laws I.laws A.hW) (Expr.comp (Bend.readAll t) c) ℓ
              ((I.datum.adjoinWire A.W).cutStart i.1.1.1 s) (n + 1)) := by
    intro w t c hd ℓ n hn htop hl i
    rw [dispatchProgram_run progs _ _ (List.range M) (List.mem_range.mpr (Fintype.equivFin S i).isLt)]
    have hp' : progs (Fintype.equivFin S i).val = lv i.1.1 := by
      show (if h : (Fintype.equivFin S i).val < M then lv ((Fintype.equivFin S).symm
        ⟨(Fintype.equivFin S i).val, h⟩).1.1 else constant _ BB false) = lv i.1.1
      rw [dite_eq_left (Fintype.equivFin S i).isLt, Fin.eta, Equiv.symm_apply_apply]
    rw [hp']
    exact hlv i.1.1 i.1.2 t c hd ℓ n hn htop hl
  obtain ⟨pt, hpt⟩ := exists_prefixProgram_of_wemb A.W I.laws A.hW I.datum.IsLetterCap I.code hr
    (Fintype.equivFin S) (fun i => i.1.1.1) _ hpt₀
  have hsum : ∑ i : S, i.1.1.1 = I.datum.root :=
    (Finset.sum_coe_sort S fun a => a.1.1).trans hS.symm
  have hle : ∀ i : S, I.datum.prod I.datum.root i.1.1.1 = i.1.1.1 := fun i => by
    rw [prod_comm_of_central I.laws.root_central]
    exact i.1.2
  obtain ⟨rp, hrp⟩ := exists_rootPrefixProgram I hRS hself I.laws.root_central I.laws.root_idem I.laws.root_idem
    (RecordDatum.root_ne_zero I.laws) (Fintype.equivFin S) (fun i => i.1.1.1) hsum hle pt hpt
  obtain ⟨K⟩ := nonempty_kernelInputs_allPairs A hs hb hRS hroot hT hp
  obtain ⟨kp, hkp⟩ := exists_kernelProgram_of_wemb K.W I.laws K.hWl I.datum.IsLetterCap I.code K.hr K.kp K.hkp
  exact capTestPhysPrograms_of I C CL hcaps hQ hRS hself rp hrp kp hkp

end EntryRouteClassInputs

set_option maxHeartbeats 1000000 in
/-- **The cap tests at every record frame with the kernel tested at all pairs of cuts below the
root** (Lemma 15.23): from the cell premises with the member laws at every record frame
(`rnatBentCellsMem`), the inputs of the route at the class corners, the root a scalar of their whole
lifts, and the tests at every class corner with pairing programs correct below it. -/
theorem rnatCapTests_allPairs : RNatCapTests := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  exact EntryRouteClassInputs.capTestPhysPrograms_allPairs
    (B.capClassInputs rd hδ hF.available hF.support (hatoms := hF.atoms) hMb hV hT hcr hcl hcov hcovr hor hS hP hw)
    (X.fusedBend_snakeSys E.srt E.rs E.readerL) (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) hF.rootScalar
    (WireCell.lifts_scalar_of_available B.hC (B.availableCuts_root rd hδ hF.available hF.support hw) rfl
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws.root_central)
    (B.capClassCornerTestsAll rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP hw)
    (adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys E.srt E.rs E.readerL)
      (X.fusedBendWire_capsSys E.srt E.rs E.readerL false).1 (X.fusedBendWire_capsSys E.srt E.rs E.readerL false).2)
    _ CL (X.rnatCompilation_naturalSys E.srt E.rs E.readerL E.readerLaws)
    (X.rnatCompilation_letterCapsSys E.srt E.rs E.readerL E.readerLaws)

end SymPlGH.Paper.SupportTest
