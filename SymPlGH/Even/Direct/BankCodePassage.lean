module

public import SymPlGH.Problem.Native.NativeBasedCurrentOpposite
public import SymPlGH.Problem.Native.NativeRestrictedMatrixProbe
public import SymPlGH.Problem.Native.NativeOwnerBankChart
public import SymPlGH.Even.Direct.CodeLetterPassage

/-!
# Code passages through the currents of a bank

Section 14: for every code through a current `M` the
passage is the restriction of the mixed cable of the physical passages of the code through the
two rails of `M` (Section 14). At a bank current (Section 14) the cable is the matrix
cable of one probe placement of the code through the strand of the bank, and the restriction is
actual (Section 14): the saturated current survives the cable.

* `NativeBankShoreData.exists_restrictedCodeProbe`: for every current `x` of a bank and every code
  with an actual passage through the strand of the bank (`NativeProbePlacement`), the restriction
  of the matrix cable to the carried atom chart of `x` is an actual restricted probe.
* `CodeLetterRead.ofRestricted`: a restricted probe is a code passage through its host letter
  (`CodeLetterRead`), with the zero currents of the bank packet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D] [Nonempty D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (B : NativeBankShoreData C)
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "host" => neutralChannelWord side

/-- **A code passes every bank current** (Section 13): the matrix cable of an actual
probe placement of the code through the strand of the bank restricts to the carried atom chart of
the current, as an actual restricted probe. -/
theorem exists_restrictedCodeProbe (x : B.Label) (V : NativeProbePlacement R colour embed side probe J) :
    ∃ s : P.field.K, NativeRestrictedProbe R embed host probe
      (C.physicalCarriedAtomChart x.selected.representative B.root) J s
      (restrictProbePassage (C.carriedAtomProbeChart x.selected.representative B.root) V.matrixPassage) := by
  let M := x.selected
  let W := M.representative
  let control := B.control
  have complete := control.complete
  have finite := B.finiteHost
  have e (i j) := embed.injective ((control.edge i j).trans (control.compatible _).symm)
  have lft (m i) := embed.injective ((control.left m i).trans (control.compatible _).symm)
  have rgt (m i) := embed.injective ((control.right m i).trans (control.compatible _).symm)
  obtain ⟨L, lRead⟩ := V.exists_nativeMatrixProbe complete control.wire control.wireScale control.readWire
  have lLive := V.matrixPlacementScale_ne_zero control.wireScale.ne_zero
  have image := V.matrixProbe_image_saturated C complete finite
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption W) L _ lLive lRead control.mirror control.conjugate control.compatible e lft rgt
  have chart := (C.carriedCurrent_fullRank B.root W M.iso M.coiso).2
  have vIso := C.carriedAtomProbeChart_isometry W M.iso M.coiso B.root
  exact ⟨_, V.restricted_matrix_probe _ (C.carriedAtomProbeChart W B.root) vIso chart image L M.projector _ _
    lLive M.projectorScale.ne_zero lRead M.projectorRead⟩

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
  {host : Fin n → Bool} {probe : Fin b → Bool}
  {K : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- Appending two zero port-current families gives zero. -/
theorem fin_append_zero (m k : ℕ) :
    Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin k → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- **A restricted probe is a code passage through its host letter** (for Lemma 14.24): the passage is
a magic array by its COPY naturality, unitarity and unit flip
(`checkerboardBlockProjections_of_copyNatural`), and the placement of the restricted probe is the
placed crossing, with the zero currents of both words. -/
def CodeLetterRead.ofRestricted {s : P.field.K} {M : Matrix (Y × D) (D × Y) ℂ}
    (A : NativeRestrictedProbe R embed host probe K J s M) :
    CodeLetterRead R embed host 0 K probe 0 J where
  operator := M
  blocks := checkerboardBlockProjections_of_copyNatural M A.iso A.coiso A.copyNatural A.probeUnit
  placed := A.placement.choose.castWordsAndCurrents rfl rfl (fin_append_zero b n).symm (fin_append_zero n b).symm
  scale := Units.mk0 s A.scaleLive
  read := by
    rw [table_castWordsAndCurrents]
    exact A.placement.choose_spec

end SymPlGH.Record.Direct
