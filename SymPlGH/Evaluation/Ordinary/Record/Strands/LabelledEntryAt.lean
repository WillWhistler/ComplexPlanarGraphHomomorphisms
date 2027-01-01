module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassProgram

/-!
# The labelled table and the labelled entry at an exterior label

One exterior fibre label is fixed and labels are propagated through the planar dual graph, with sums over the
exterior labels (Lemmas 17.26 and 17.27). The table of a labelled configuration reads the exterior label only as the
start of the fold of the labels over the wires to the left of the atom. Given the enumerated exterior label as an
argument, the table is a program (`tabLabProgramAt`), and so is the strand value of a template of labelled atoms at
an exterior label (`refValueProgramLAt`) and its sum over all exterior labels (`refValueSumProgramL`). For the
compiled expression the table at the label `eJ x` is the labelled table at the exterior label `x`
(`tabOfProgramAt_tabLabc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement

namespace Strand

/-! ## The table at an exterior label -/

section Table

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {m R D nC nA nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G)
  (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)

/-- Bits of the input of a table at an enumerated exterior label. -/
abbrev cellLAtBits (R nA D nC nJ : ℕ) : BitEncoding (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) :=
  prodBitEncoding (finBitEncoding nJ) (cellLBits R nA D nC)

/-- **The table of a labelled configuration from a finite cell, at an exterior label given as an argument.** -/
def tabLabProgramAt :
    Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
      (prodBitEncoding (finBitEncoding m) zBits) := by
  let I := cellLAtBits R nA D nC nJ
  let j := projectFirst (finBitEncoding nJ) (cellLBits R nA D nC)
  let rest₀ := projectSecond (finBitEncoding nJ) (cellLBits R nA D nC)
  let κ := (projectFirst (finBitEncoding R) (prodBitEncoding (finBitEncoding nA) (configLBits D nC))).comp rest₀
  let rest := (projectSecond (finBitEncoding R) (prodBitEncoding (finBitEncoding nA) (configLBits D nC))).comp rest₀
  let k := (projectFirst _ _).comp rest
  let τL := (projectSecond _ _).comp rest
  let τ := (projectFirst _ _).comp τL
  let lefts := (projectFirst _ _).comp ((projectSecond _ _).comp τL)
  let ins := (projectSecond _ _).comp ((projectSecond _ _).comp τL)
  let lab := (Ribbon.wiresLabelProgram eJ tagTr codeTr).comp (j.fanout lefts)
  let get : ℕ → Program _ (LabVal D nC) I (labValBits D nC) := fun i =>
    (selectFramedListGetD (labValBits D nC) Ribbon.labDflt).comp ((constant I natBitEncoding i).fanout ins)
  let cell := ofFiniteDomain (Ribbon.cellFBits R nA D nC nJ) (prodBitEncoding (finBitEncoding m) zBits)
    fun p => cellF p.1 p.2.1 p.2.2.1 (eJ.symm p.2.2.2.1) p.2.2.2.2.1 p.2.2.2.2.2
  exact cell.comp (κ.fanout (k.fanout (τ.fanout (lab.fanout ((get 0).fanout (get 1))))))

/-- The labelled table program at a label computes the labelled table. -/
theorem tabLabProgramAt_run (x : J₀) (κ : Fin R) (k : Fin nA) (τ : ConfigL D nC) :
    (tabLabProgramAt eJ tagTr codeTr cellF).run (eJ x, κ, k, τ) = Ribbon.tabLab tagTr codeTr x cellF κ k τ := by
  obtain ⟨τ₃, lefts, ins⟩ := τ
  simp only [tabLabProgramAt, Program.comp_run, Program.fanout_run, constant_run, ofFiniteDomain_run,
    projectFirst_run, projectSecond_run, Ribbon.wiresLabelProgram_run, Equiv.symm_apply_apply, Ribbon.tabLab]
  simp [selectFramedListGetD, List.getD_eq_getElem?_getD]

end Table

/-! ## The entry at an exterior label -/

section Entry

variable {m R D nA nC nJ : ℕ} [NeZero D]
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))

/-- The table of a program at an enumerated exterior label, as a function. -/
def tabOfProgramAt (j : Fin nJ) : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2 := fun κ k τ => tabP.run (j, κ, k, τ)

/-- **The client of the instantiation of labelled entries at an exterior label.** -/
def instantiateRefClientLAt :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × RefEntryL m R nA nC) (MoveCode m)
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (refEntryLBits m R nA nC))
      (moveCodeBits m) := by
  let jz := projectFirst (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (refEntryLBits m R nA nC)
  let j := (projectFirst (finBitEncoding nJ) (tuplesBits D)).comp jz
  let z := (projectSecond (finBitEncoding nJ) (tuplesBits D)).comp jz
  let e := projectSecond (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (refEntryLBits m R nA nC)
  let code := (projectFirst _ _).comp e
  let flags := (projectSecond _ _).comp e
  let isTab := (projectFirst _ _).comp flags
  let atom := (projectFirst _ _).comp ((projectSecond _ _).comp flags)
  let kind := (projectSecond _ _).comp ((projectSecond _ _).comp flags)
  let akind := (projectFirst _ _).comp atom
  let arefs := (projectSecond _ _).comp atom
  let cfg := refConfigLProgram.comp (z.fanout arefs)
  let cell := tabP.comp (j.fanout (kind.fanout (akind.fanout cfg)))
  let kindC := (projectFirst _ _).comp code
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let tabbed : Program _ (MoveCode m) _ (moveCodeBits m) :=
    kindC.fanout (slotC.fanout (((projectFirst _ _).comp cell).fanout ((projectSecond _ _).comp cell)))
  exact (selectByBool (moveCodeBits m)).comp (isTab.fanout (tabbed.fanout code))

/-- The instantiation client at a label instantiates an entry. -/
theorem instantiateRefClientLAt_run (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (e : RefEntryL m R nA nC) :
    (instantiateRefClientLAt tabP).run ((j, z), e) = instantiateRefL (tabOfProgramAt tabP j) z e := by
  obtain ⟨⟨k, i, a, sh⟩, b, ⟨ak, rs⟩, κ⟩ := e
  cases b <;> simp [instantiateRefClientLAt, instantiateRefL, tabOfProgramAt, refConfigLProgram_run]

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

/-- **The strand value of a template of labelled atoms at two tuples and an enumerated exterior label.** -/
def refValueProgramLAt :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) × List (RefEntryL m R nA nC)) L.K
      (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (listBitEncoding (refEntryLBits m R nA nC)))
      L.toValueCodecPresentation.bitEncoding :=
  (strandValueProgram L par T).comp (retainedWordRow (instantiateRefClientLAt tabP))

set_option backward.isDefEq.respectTransparency false in
/-- The value program at a label computes the value of the instantiated template. -/
theorem refValueProgramLAt_run (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (refValueProgramLAt tabP L par T).run ((j, z), P) =
      (strandValueProgram L par T).run (P.map (instantiateRefL (tabOfProgramAt tabP j) z)) := by
  simp [refValueProgramLAt, instantiateRefClientLAt_run]

/-- **The strand value of a template of labelled atoms at two tuples, summed over the exterior labels.** -/
def refValueSumProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) L.K
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC)))
      L.toValueCodecPresentation.bitEncoding := by
  let I := prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC))
  let labels := constant I (listBitEncoding (finBitEncoding nJ)) (List.finRange nJ)
  let ctx := projectFirst I (finBitEncoding nJ)
  let client : Program (((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) × Fin nJ) L.K
      (prodBitEncoding I (finBitEncoding nJ)) L.toValueCodecPresentation.bitEncoding :=
    (refValueProgramLAt tabP L par T).comp
      (((projectSecond I (finBitEncoding nJ)).fanout ((projectFirst _ _).comp ctx)).fanout
        ((projectSecond _ _).comp ctx))
  exact L.toValueCodecPresentation.fieldListSum.comp ((retainedWordRow client).comp
    ((Program.identity I).fanout labels))

set_option backward.isDefEq.respectTransparency false in
/-- The value sum program sums the values over the labels. -/
theorem refValueSumProgramL_run (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (refValueSumProgramL tabP L par T).run (z, P) =
      ∑ j : Fin nJ, (strandValueProgram L par T).run (P.map (instantiateRefL (tabOfProgramAt tabP j) z)) := by
  rw [Fin.sum_univ_def]
  simp [refValueSumProgramL, refValueProgramLAt_run]

end Entry

end Strand

namespace Ribbon

open Strand

/-! ## The labelled table of the compiled expression at an exterior label -/

section Table

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)

/-- **The labelled table of the compiled expression at an exterior label given as an argument, as a program.** -/
def tabLabcProgramAt :
    Program (Fin nJ × (Fin (closedSlots N T * posBound ρ roleOf (d := d)) × Fin (withReaders T.signature).coupons ×
        ConfigL d (1 + 2 * N))) (Fin (lettersOfL 2 (closedSlots N T) d nJ) × ZMod 2)
      (Strand.cellLAtBits (closedSlots N T * posBound ρ roleOf (d := d)) (withReaders T.signature).coupons d (1 + 2 * N)
        nJ)
      (prodBitEncoding (finBitEncoding (lettersOfL 2 (closedSlots N T) d nJ)) zBits) :=
  Strand.tabLabProgramAt eJ (tagSteps tagTr) (codeTrOf lineR)
    (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)

/-- **At the enumerated label of `x`, the table program is the labelled table at the exterior label `x`.** -/
theorem tabOfProgramAt_tabLabc (x : J₀) :
    Strand.tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (eJ x) =
      tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc := by
  funext κ k τ
  exact Strand.tabLabProgramAt_run eJ (tagSteps tagTr) (codeTrOf lineR) _ x κ k τ

end Table

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
