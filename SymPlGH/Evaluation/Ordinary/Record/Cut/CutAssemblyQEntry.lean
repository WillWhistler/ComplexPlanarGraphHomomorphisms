module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQAvg
public import SymPlGH.Evaluation.Ordinary.Record.Q.QAvgEntry

/-!
# The complete entry of a type Q record at the template of the last test

Theorem 17.23 (only the final averaging sums the exterior label) and Lemma 17.27 (for each of the
constantly many exterior choices the region labels are propagated, and the indicated average is taken).

The template of the last test of the prefix witness of a type Q record is the Q template of the decorated closed
expression of all the groups (`qTestLast_eq`). When it reads that expression at every exterior label, the sum of its
Q values over the labels is the sum of the closed values of the blocks (`qValueSumL_lastTest`, from `qReads_testLast`
and `lvalB_prefix_forget`). From the group codes, the program `qLastTestProgram` prints this template
(`qLastTestProgram_run`), and the averaged entry of its Q values computes every record that is the average of the closed
values (`qAvgEntry_lastTest_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

section Entry

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q → Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

end Entry

section Program

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] (hN : 0 < N) {M : ℕ} [NeZero M]
  (roleCode : CompiledRole N W ≃ Fin M) (collect : List (LineLetter N) → Option (List W))
  (code : NonemptyConnectedPublicGraphInput → SymPlGH.Geometry.PlaneTreeCode)
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (s nb : Fin T.letters → ℕ) {m R : ℕ}
  (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- **The template of the last test of every input as a program**: the Q template of the codes of the last test of
the coded layers of the group codes. -/
def qLastTestProgram : Program NonemptyConnectedPublicGraphInput
    (QTemplateL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    nonemptyConnectedPublicGraphBits (qTmplBits m R N T) :=
  ((qTmplProgram ρ s nb qT).comp ((qLastTestCodesProgram (nL := T.letters)).comp (compiledLayerCodesProgram ρ roleCode s))).comp
    groupsP

include hgroups in
/-- The last-test program computes the type Q template at the codes of the last test. -/
theorem qLastTestProgram_run (G : NonemptyConnectedPublicGraphInput) :
    (qLastTestProgram ρ roleCode groupsP s nb qT).run G =
      qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
        (compiledGroupsOf hN ρ.words collect (code G)).length)) := by
  have hP := compiledLayerCodesProgram_take ρ roleCode s (compiledGroupsOf hN ρ.words collect (code G))
    (compiledGroupsOf hN ρ.words collect (code G)).length
  rw [List.take_length] at hP
  simp only [qLastTestProgram, Program.comp_run, hgroups, hP, qLastTestCodesProgram_run, qTmplProgram_run]

end Program

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
