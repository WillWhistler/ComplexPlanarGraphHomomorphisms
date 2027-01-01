module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach

/-!
# The reading atoms cover a whole piece

An algebra of central elements passing the letters of a set (`RecordDatum.LetterAlgebra`) is a
commutative star algebra of central multiplications, so its unit is the sum of its atoms, the
minimal nonzero self-adjoint idempotents of the algebra
(`exists_letterAtomComponents`). Cutting a map by this sum on the left changes
nothing, so a nonzero cut of a map, on either side, is already nonzero after a left cut by one of
the atoms (`exists_letterAtom_rcut_ne_zero`,
`exists_letterAtom_ocut_ne_zero`).

At a cell of the bend datum the atoms are those of the scalars of the whole lifts passing the
embedded letters, and the maps are the projections `Θ` of the slot pieces. For a central `k` with
`Θk ≠ 0` some atom `c₀` has `(c₀Θ)k ≠ 0`, and for a central `h` with `hΘ ≠ 0` some atom `c₀` has
`h(c₀Θ) ≠ 0` (`BentCellPremises.exists_atom_rcut_ne_zero`,
`BentCellPremises.exists_atom_ocut_ne_zero`). So the transports through the pieces cut by the
atoms reach every whole piece.

Paper: Lemma 15.17(d); Section 15.12, Step 9.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-- **The unit of a letter algebra is the sum of its atoms**: the algebra has components, orthogonal
self-adjoint idempotents summing to the unit, and each of them is an atom of the algebra. -/
theorem exists_letterAtomComponents (P : R.LetterAlgebra laws ls) :
    ∃ S : R.VerComponents, ∀ u, P.IsAtom (S.supp u) := by
  classical
  have hA : P.letterCentralAlgebra ≤ centralMul laws := LetterAlgebra.letterCentralAlgebra_le
  obtain ⟨S⟩ := exists_algebraComponents laws hA LetterAlgebra.adj_mem_letterCentralAlgebra
  refine ⟨S.toVerComponents, fun u => ?_⟩
  have hc_l : P.mem (S.supp u) := LetterAlgebra.leftMul_mem_letterCentralAlgebra.1 (S.mem u)
  refine ⟨hc_l, S.star_eq u, S.idem u, S.ne_zero u, fun z hz _ hzz hcz => ?_⟩
  have hLzz : R.leftMul z * R.leftMul z = R.leftMul z := by rw [leftMul_mul_leftMul laws, hzz]
  rcases S.mul_idem_eq_zero_or hA u (LetterAlgebra.leftMul_mem_letterCentralAlgebra.2 hz) hLzz with e | e
  · left
    rw [← hcz]
    exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e, leftMul_zero])
  · right
    rw [← hcz]
    exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e])

/-- **A map is the sum of its left cuts by the components of the unit.** -/
theorem eq_sum_ocut_letterAtoms (laws : R.Laws) (S : R.VerComponents) {u v : List (Fin R.letters)}
    (f : R.OMap u v) : f = ∑ a, ocut R (S.supp a) f := by
  rw [← ocut_finsum_left, S.sum_eq, ocut_unit laws]

/-- **A nonzero right cut of a map is nonzero after the left cut by some atom**: for `k` with
`fk ≠ 0` some atom `c` of the algebra has `(cf)k ≠ 0`. -/
theorem exists_letterAtom_rcut_ne_zero (P : R.LetterAlgebra laws ls) {u v : List (Fin R.letters)}
    (k : R.Reg → L.K) (f : R.OMap u v) (h0 : rcut laws k f ≠ 0) :
    ∃ c, P.IsAtom c ∧ rcut laws k (ocut R c f) ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_letterAtomComponents P
  rw [eq_sum_ocut_letterAtoms laws S f, rcut_finsum_right] at h0
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact ⟨S.supp a, hS a, ha⟩

/-- **A nonzero left cut of a map is nonzero after the left cut by some atom**: for `h` with
`hf ≠ 0` some atom `c` of the algebra has `h(cf) ≠ 0`. -/
theorem exists_letterAtom_ocut_ne_zero (P : R.LetterAlgebra laws ls) {u v : List (Fin R.letters)}
    (h : R.Reg → L.K) (f : R.OMap u v) (h0 : ocut R h f ≠ 0) :
    ∃ c, P.IsAtom c ∧ ocut R h (ocut R c f) ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_letterAtomComponents P
  rw [eq_sum_ocut_letterAtoms laws S f, ocut_finsum_right] at h0
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact ⟨S.supp a, hS a, ha⟩

section Bent

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open RecordDatum.WholeLifts
open RNatCell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWireSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWire_lawsSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

/-- **The reading atoms cover a slot piece on the right**: at a cell of the bend datum, for a
central `k` with `Θk ≠ 0` at the projection `Θ` of a slot piece, some atom `c₀` of the scalars passing
the embedded letters has `(c₀Θ)k ≠ 0`. -/
theorem BentCellPremises.exists_atom_rcut_ne_zero (B : BentCellPremises cell Np R' X E)
    {k : (Rb).Reg → (Ib).L.K} (_hk : (Rb).IsCentral k) (p : Fin (Ib).datum.slotMatePieces)
    (h0 : rcut (lawsb) k (rdW p) ≠ 0) :
    ∃ c₀, ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀ ∧ rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0 :=
  exists_letterAtom_rcut_ne_zero ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)) k (rdW p) h0

/-- **The reading atoms cover a slot piece on the left**: at a cell of the bend datum, for a central
`h` with `hΘ ≠ 0` at the projection `Θ` of a slot piece, some atom `c₀` of the scalars passing the
embedded letters has `h(c₀Θ) ≠ 0`. -/
theorem BentCellPremises.exists_atom_ocut_ne_zero (B : BentCellPremises cell Np R' X E)
    {h : (Rb).Reg → (Ib).L.K} (_hh : (Rb).IsCentral h) (p : Fin (Ib).datum.slotMatePieces)
    (h0 : ocut (Rb) h (rdW p) ≠ 0) :
    ∃ c₀, ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀ ∧ ocut (Rb) h (ocut (Rb) c₀ (rdW p)) ≠ 0 :=
  exists_letterAtom_ocut_ne_zero ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)) h (rdW p) h0

end Bent

end SymPlGH.Paper.Section15
