module

public import SymPlGH.Evaluation.Odd.Record.LetterCapInput
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLabelParts
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNatural
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixProgram

/-!
# The images of the shaped inputs with natural letter caps at the wire datum

Lemmas 15.17, 15.18 and 15.24.

The domain of the phase data at `R⁺ = R.adjoinWire W` is the set of images of the shaped inputs of `R` with natural
letter caps (`wembLetterDom`). Their words are words of embedded letters, and their cap systems are natural systems
of letter caps of `R⁺` (`capsUse_wembLetterDom`, `capsNatural_wembLetterDom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters) (laws : R.Laws)

/-- **The images of the shaped inputs with natural letter caps** (Lemmas 15.17 and 15.18). -/
def wembLetterDom : ShapedInput (R.adjoinWire W) → Prop :=
  fun y => ∃ x, R.LetterCapInput laws x ∧ wembInput W x = y

/-- The embedded input of a shaped input in the letter domain is in the embedded letter domain. -/
theorem wembLetterDom_wembInput {x : ShapedInput R} (hx : R.LetterCapInput laws x) :
    wembLetterDom W laws (wembInput W x) :=
  ⟨x, hx, rfl⟩

variable {W laws}

/-- **The letters of an input of the domain are embedded letters.** -/
theorem mem_range_wemb_of_wembLetterDom {y : ShapedInput (R.adjoinWire W)} (hy : wembLetterDom W laws y) :
    ∀ b ∈ y.word, b ∈ Set.range wemb := by
  obtain ⟨x, -, rfl⟩ := hy
  intro b hb
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
  exact ⟨a, rfl⟩

/-- **The caps of an input of the domain are letter caps of `R⁺`.** -/
theorem capsUse_wembLetterDom {y : ShapedInput (R.adjoinWire W)} (hy : wembLetterDom W laws y) :
    (R.adjoinWire W).CapsUse (R.adjoinWire W).IsLetterCap y.caps := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact capsUse_wembExpr W (fun _ hk => isLetterCap_wembCoupon W hk) hx.1

/-- **The caps of an input of the domain are natural.** -/
theorem capsNatural_wembLetterDom (hW : W.Laws) {y : ShapedInput (R.adjoinWire W)} (hy : wembLetterDom W laws y) :
    (R.adjoinWire W).CapsNatural (adjoinWire_laws laws hW) y.caps := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact capsNatural_wembExpr W laws hW x.isCaps (R.capsNatural_of_capsUse laws hx.2)

end SymPlGH.Evaluation.Odd.Record
