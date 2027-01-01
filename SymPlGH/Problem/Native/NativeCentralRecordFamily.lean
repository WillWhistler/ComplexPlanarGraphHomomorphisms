module

public import SymPlGH.Core.Native.NativeCentreFrameProduct
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets
public import SymPlGH.Problem.Placed.PlacedReaderRecordFamily
public import SymPlGH.Problem.TypedRecordClosure

/-!
# Native records at typed centre outputs

A test retains one fine output bundle for each pair of a reference
algebra and a chosen character. The fixed linear read of that
boundary applies the output restrictions and reads the original
anchors. A product merges equal pairs before their restriction;
distinct pairs keep separate coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH SymPlGH.NativeOwner SymPlGH.Problem.CaiChen
open scoped Classical Matrix BigOperators

variable {l r d : ℕ} {P : Presentation l r} {LabelSort Key : Type}
variable (R : ResiduePalette P) (period : ℕ) (dimension : Key → ℕ)

local notation "K" => P.field.K
local notation "Labels[" n "]" => (Fin n → Fin d)
local notation "Profile[" n "]" => (Fin n → Option LabelSort)

/-- The read is fixed by the typed input profile and retained output
pairs. Its source is the entire original boundary tensor. -/
structure NativeCentralRecordFrame where
  width : ∀ n, Profile[n] → Finset Key → ℕ
  word : ∀ n (profile : Profile[n]) (outputs : Finset Key), Fin (width n profile outputs) → Bool
  read : ∀ n (profile : Profile[n]) (outputs : Finset Key),
    ((Fin (width n profile outputs) → Fin l ⊕ Fin r) → K) →ₗ[K]
      (Labels[n] → CentrePins dimension outputs → K)
  admitted : ∀ n (profile : Profile[n]) (outputs : Finset Key), CyclicBoundaryGadget R period (word n profile outputs) → Prop

namespace NativeCentralRecordFrame

variable {R period dimension}
variable (F : NativeCentralRecordFrame (d := d) (LabelSort := LabelSort) R period dimension)
variable (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
variable (character : ∀ i, Fin (dimension i))

/-- An actual test on the indicated fine words, including its full
cyclic tags. -/
abbrev Test {n : ℕ} (profile : Profile[n]) (outputs : Finset Key) :=
  {G : CyclicBoundaryGadget R period (F.word n profile outputs) // F.admitted n profile outputs G}

/-- Read the original anchors and the retained centre coordinates. -/
def opened {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : F.Test profile outputs) :
    Labels[n] → CentrePins dimension outputs → K :=
  F.read n profile outputs (G.val.toLocal leftDivides rightDivides).tensor

/-- The entry read applies the fixed character at each retained
output, after the linear opening on its fine boundary. -/
def entryLinear (n : ℕ) (profile : Profile[n]) (outputs : Finset Key) :
    ((Fin (F.width n profile outputs) → Fin l ⊕ Fin r) → K) →ₗ[K] (Labels[n] → K) :=
  LinearMap.pi fun a : Labels[n] =>
    (centreCharacter dimension character outputs).comp ((LinearMap.proj a).comp (F.read n profile outputs))

/-- The entry of a test. -/
def entry {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : F.Test profile outputs) :
    Labels[n] → K :=
  F.entryLinear character n profile outputs (G.val.toLocal leftDivides rightDivides).tensor

/-- The entry of a native central record test at labels `a` is the centre character of its outputs
    at the opened record. -/
@[simp] theorem entry_apply {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : F.Test profile outputs)
    (a : Labels[n]) :
    F.entry leftDivides rightDivides character G a =
      centreCharacter dimension character outputs (F.opened leftDivides rightDivides G a) := rfl

variable [DecidableEq Key] (sortOf : Fin d → LabelSort)

local notation "Open" => F.opened leftDivides rightDivides
local notation "Entry" => F.entry leftDivides rightDivides character

/-- The original COPY, exchanges and counits give placed tests on
the prescribed boundaries. The factors normalize the whole
opened column. The merge identity uses the split centres of the
retained output pairs. -/
structure Operations where
  supported : ∀ {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : F.Test profile outputs)
    (a : Labels[n]), ¬ MatchesRecordSorts sortOf profile a → Open G a = 0
  one (n : ℕ) : ∃ (G : F.Test (fun _ : Fin n => none) ∅) (s : Kˣ),
    ∀ a, (s : K) • Open G a = 1
  product {n : ℕ} {profile : Profile[n]} {left right : Finset Key}
    (G : F.Test profile left) (H : F.Test profile right) :
    ∃ (J : F.Test profile (left ∪ right)) (s : Kˣ), ∀ a,
      (s : K) • Open J a = (centreFrameMerge dimension left right) *ᵥ
        fun pins => Open G a pins.1 * Open H a pins.2
  pullback {n m : ℕ} {source : Profile[n]} {target : Profile[m]} {outputs : Finset Key}
    (index : Fin n → Fin m) : RespectsRecordSorts source target index → ∀ G : F.Test source outputs,
      ∃ (H : F.Test target outputs) (s : Kˣ), ∀ a,
        (s : K) • Open H a = if MatchesRecordSorts sortOf target a then Open G (a ∘ index) else 0
  sumLast {n : ℕ} {profile : Profile[n+1]} {outputs : Finset Key} (G : F.Test profile outputs) :
    ∃ (H : F.Test (profile ∘ Fin.castSucc) outputs) (s : Kˣ), ∀ a,
      (s : K) • Open H a = ∑ c : Fin d, Open G (Fin.snoc a c)

/-- A numerical record reads one actual test up to one scalar
which is independent of the labels. -/
def functions {n : ℕ} (profile : Profile[n]) : Set (Labels[n] → K) :=
  {f | ∃ outputs : Finset Key, ∃ G : F.Test profile outputs, ∃ s : K, f = s • Entry G}

variable (ops : F.Operations leftDivides rightDivides sortOf)

end NativeCentralRecordFrame
end SymPlGH.TwoSorted
