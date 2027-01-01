module

public import SymPlGH.Paper.Section14WireSystemBaseVectors
public import SymPlGH.Paper.Section14StepsOtherPassage

/-!
# The base vectors of the wire system of Lemma 14.13

For the wire system of the datum (`SystemInputs.system`, with the class wires, the strings of the weights and the
displacement wires of Step 4 as wire types), the displacement wires of the left side are the wire types of the
displacement wires `𝕄_i` of Step 4, with the passage of the right colour formed with the exponents `1, 1`, and those
of the right side the wire types of the `𝕄'_j`; the base vector of each is `X_0`, the first vector of its basis
(`systemBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsSystemHolds
  SymPlGH.Paper.StepsSquareRange

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl} {WL WR : Type} [Fintype WL]
  [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ}

/-- **The base vectors of the system**: the displacement wires of Step 4 of each side, with their base vectors
`X_0`. -/
def systemBase (I : SystemInputs (blockMatrix D) Q jL jR) : BaseVectors I.system where
  KL := Fin I.kL
  KR := Fin I.kR
  dispL i := Sum.inr (Sum.inr (Sum.inl i))
  dispR j := Sum.inr (Sum.inr (Sum.inr j))
  baseL _ := StepsBaseVector.e₀
  baseR _ := StepsBaseVector.e₀

/-- **(B1) at the system**: the base vector of a displacement wire of the left side is transparent to the right
colour, and that of the right side to the left colour. -/
theorem systemBase_B1 (I : SystemInputs (blockMatrix D) Q jL jR) :
    (∀ i yh y, (I.system.type ((systemBase I).dispL i)).R yh y *ᵥ (systemBase I).baseL i =
      if yh = y then (systemBase I).baseL i else 0) ∧
    (∀ j z x, (I.system.type ((systemBase I).dispR j)).L z x *ᵥ (systemBase I).baseR j =
      if z = x then (systemBase I).baseR j else 0) := by
  have := I.hne
  have hm : (StepsRuns.pw (blockMatrix D)ᵀ (-1)).IsHadamard := by
    rw [StepsRuns.pw_transpose]; exact (I.hadW _ ⟨-1, by norm_num⟩).transpose
  exact ⟨fun i yh y => StepsOtherPassage.transparent_of_mem (I.DL i) I.h1 I.h1 (I.memDL i) yh y,
    fun j z x => StepsOtherPassage.transparent_of_mem (I.DR j) hm hm (I.memDR j) z x⟩

/-- **(B3) at the system**: every base vector is a box. -/
theorem systemBase_B3 [Nonempty (Fin q)] {I : SystemInputs (blockMatrix D) Q jL jR} (F : FrameInputs D I) :
    (∀ i, IsBox (framing F) F.lc (.lst [((systemBase I).dispL i, false)]) ((systemBase I).baseL i)) ∧
    (∀ j, IsBox (framing F) F.lc (.lst [((systemBase I).dispR j, false)]) ((systemBase I).baseR j)) :=
  ⟨fun i => Or.inr (baseVector_realisableC F.lc (I.DL i) (F.projDL i)),
    fun j => Or.inr (baseVector_realisableC F.lcR (I.DR j) (F.projDR j))⟩

end SymPlGH.Paper.StepsSystemBV
