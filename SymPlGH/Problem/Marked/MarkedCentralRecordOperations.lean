module

public import SymPlGH.Problem.Marked.MarkedCentralRecordCharts

/-!
# Native closure by sewing the original marked charts

COPY duplicates the complete typed anchor state. The two record
operators are placed side by side and their full output frame
bundles are merged. Input routing and suffix closure preserve the
same exact centre column and its field normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCentralRecordCharts

open SymPlGH.Record SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators Matrix

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} [DecidableEq Key] {dimension : Key → ℕ}
variable (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension)
variable (sortOf : Fin d → LabelSort)

local notation "K" => P.field.K
local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "Labels[" n "]" => (Fin n → Fin d)
local notation "State" => C.anchorState sortOf
local notation "Central" => C.CarriesCentre sortOf
local notation "Open" => C.opened sortOf

/-- The original marked routes on each typed chart. These
identities are field equations for the placed routing maps;
the full test operations are obtained by sewing. -/
structure Routes where
  unit : ∃ (G : C.Placed (fun _ : Fin 0 => none) ∅) (s : Kˣ), Central G ∧
    ∀ labels, Open G labels = (s : K) • 1
  copy : ∀ n (profile : Profile[n]),
    ∃ (F : MarkedRectangularOperator R (C.inputWord n profile)
      (Fin.append (C.inputWord n profile) (C.inputWord n profile))
      (C.inputCurrent n profile) (Fin.append (C.inputCurrent n profile) (C.inputCurrent n profile))) (s : Kˣ),
      ∀ labels, F.act (State profile labels) = (s : K) • appendState (State profile labels) (State profile labels)
  merge : ∀ left right : Finset Key,
    ∃ (F : MarkedRectangularOperator R (Fin.append (C.outputWord left) (C.outputWord right))
        (C.outputWord (left ∪ right)) (Fin.append (C.outputCurrent left) (C.outputCurrent right))
        (C.outputCurrent (left ∪ right))) (s : Kˣ),
      ∀ x ∈ C.central left, ∀ y ∈ C.central right,
        F.act (appendState x y) ∈ C.central (left ∪ right) ∧
        C.openCentre (left ∪ right) (F.act (appendState x y)) = (s : K) • ((centreFrameMerge dimension left right) *ᵥ
          fun pins => C.openCentre left x pins.1 * C.openCentre right y pins.2)
  pullback : ∀ {n m : ℕ} {profile : Profile[n]} {target : Profile[m]} (index : Fin n → Fin m),
    RespectsRecordSorts profile target index →
      ∃ (F : MarkedRectangularOperator R (C.inputWord m target) (C.inputWord n profile)
        (C.inputCurrent m target) (C.inputCurrent n profile)) (s : Kˣ),
        ∀ labels, MatchesRecordSorts sortOf target labels →
          F.act (State target labels) = (s : K) • State profile (labels ∘ index)
  sumLast : ∀ n (profile : Profile[n+1]),
    ∃ (F : MarkedRectangularOperator R (C.inputWord n (profile ∘ Fin.castSucc)) (C.inputWord (n+1) profile)
      (C.inputCurrent n (profile ∘ Fin.castSucc)) (C.inputCurrent (n+1) profile)) (s : Kˣ),
      ∀ labels, F.act (State (profile ∘ Fin.castSucc) labels) =
        (s : K) • ∑ c : Fin d, State profile (Fin.snoc labels c)

omit [DecidableEq Key] in
private theorem normalize {V : Type} [AddCommGroup V] [Module K V] (s : Kˣ) (v : V) :
    ((s⁻¹ : Kˣ) : K) • ((s : K) • v) = v := by
  rw [smul_smul,Units.val_inv_eq_inv_val,inv_mul_cancel₀ s.ne_zero,one_smul]

variable (routes : C.Routes sortOf)

-- Each route is composed with an actual marked operator at the
-- same input and output currents.

variable {period : ℕ} (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
variable (units : UnitTags (R := R) (period := period))

local notation "Frame" => C.nativeFrame sortOf leftDivides rightDivides

end SymPlGH.TwoSorted.MarkedCentralRecordCharts
