module

public import SymPlGH.Even.Support.CodeFrame
public import SymPlGH.Problem.Native.NativeOwnCodeFactor
public import SymPlGH.Problem.Native.NativeExchangeBraid

/-!
# A regular bank factor as a placed code

Theorem 42.2, Sections 13 and 14.

A regular bank factor (`NativeRegularBankFactor`: a code seed placed on its chart, with a placed self exchange and the
seed laws) whose seed has the unit reading is a placed code (`factorCode`). The laws not stored in the factor come from
its placed self exchange: the seed exchange read on pairs is the placed exchange (`factor_exchangePassage`), whose
blocks are orthogonal resolutions (`NativeProbeExchange.block_resolutions`), whose unit law is the unit flip of the seed
(`factor_flip`), and whose self half-braid is the five-rail test of the own code (`native_own_code_probe_half_braid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {U C : Type} [Fintype C] [DecidableEq C]

/-- The seed exchange of a regular factor, read on pairs of code points, is its placed self exchange. -/
theorem factor_exchangePassage (F : NativeRegularBankFactor D side colour U C) :
    F.seed.exchangePassage = F.exchange.exchange := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change F.seed.exchange _ _ = _
  rw [← F.exchangeRead]
  rfl

/-- **The unit flip of the seed of a regular factor**, from the unit law of its placed self exchange. -/
theorem factor_flip (F : NativeRegularBankFactor D side colour U C) : SatisfiesCopyUnitFlip F.seed.exchange := by
  intro c
  funext y
  rw [Matrix.mulVec, dotProduct]
  have h := F.exchange.units.first (y 0) (y 1) c
  have e : (∑ x : Fin 2 → C, F.seed.exchange y x * (if x 1 = c then 1 else 0)) =
      ∑ a : C, F.exchange.exchange (y 0, y 1) (a, c) := by
    rw [← (twoCodeIndex C).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [← F.exchangeRead]
      change F.exchange.exchange (y 0, y 1) (a, c) * (if c = c then 1 else 0) = _
      simp
    · intro b _ hb
      change F.seed.exchange y ((twoCodeIndex C).symm (a, b)) * (if b = c then 1 else 0) = 0
      simp [hb]
    · simp
  rw [e, h]

variable [Nonempty C]

/-- **A regular factor is a placed code** (Sections 13, 14 and 10(a)): its placement and seed laws, the unit
flip, the block resolutions and the self half-braid of its placed exchange, and the mirror of a control of its probe
side; `|C| = slots + 2` points. -/
def factorCode (F : NativeRegularBankFactor D side colour U C)
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (u : U) (unitRead : CodeDiagramWord.UnitRead F.seed)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (slots : ℕ) (full : Fintype.card C = slots + 2) : PlacedCode D.residuePalette where
  side := F.shore
  width := F.width
  C := C
  S := F.seed
  A := F.placement
  square := F.square
  braid := F.braid
  self := F.adjoint
  fix := F.fixed
  copy := F.copyRead
  unitRead := unitRead
  natural := F.natural
  flip := factor_flip F
  passMagic := by rw [factor_exchangePassage]; exact F.exchange.block_resolutions.1
  passBraid := by
    rw [factor_exchangePassage]
    exact D.native_own_code_probe_half_braid control (F.probes u) F.exchange (finite _ _)
  mirror := control.mirror
  conj := control.conjugate
  edge x y := D.presentation.field.complexEmbedding.injective
    ((control.edge x y).trans (control.compatible _).symm)
  left k x := D.presentation.field.complexEmbedding.injective
    ((control.left k x).trans (control.compatible _).symm)
  right k x := D.presentation.field.complexEmbedding.injective
    ((control.right k x).trans (control.compatible _).symm)
  compatible := control.compatible
  slots := slots
  full := full

end SymPlGH.Even.Support
