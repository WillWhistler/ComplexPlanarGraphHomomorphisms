module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftFrob
public import SymPlGH.Paper.Section15StepsLiftsStringLiftContract

/-!
# Section 15.11, Lemma 15.43(iv): the module identities through every padded string

* `strLiftLaws`: **`StrLiftLaws` holds for every string `T`** at an idempotent Hermitian place whose cap has
  `ev ev^* = c > 0`;
* `strLiftLaws_of_isPlace`: at a place of the distinguished classes, with `c = |S| |T| / q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "lcap" => legCap (shoreKindCharts M) sort pc

/-- **The module identities of the insertion and the contraction through `T⁺`** hold at an idempotent
Hermitian place. -/
theorem strLiftLaws (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (h : lcap * lcapᴴ = (c : ℂ) • 1)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    StrLiftLaws M sort pc c T :=
  { ins_cut := strIns_cut hp T
    con_cut := strCon_cut hp T hET
    ins_frob := strIns_frob hc hp hQi hPi hQh hPh hEh h T hET
    con_frob := strCon_frob hc hp hQi hPi hQh hPh hEh h T hET
    ins_coassoc := strIns_coassoc hp hQi hPi T hET
    con_assoc := strCon_assoc hp hQi hPi hQh hEh T hET
    lam_coiso := strLam_coiso hc hp hQi hPi h T hET
    rho_coiso := strRho_coiso hc hp hQi hPi h hEh T hET
    lam_adj := strLam_adj_form hp hQi hPi T hET
    rho_adj := strRho_adj_form hp hQi hPi hEh T hET
    con_contract := strCon_contract hc hp hQi hPi hPh T hET
    ins_contract := strIns_contract hc hp hQi hPi hQh hEh T hET }

/-- **`StrLiftLaws` at a place of the distinguished classes**, with `c = |S| |T| / q`, for every string. -/
theorem strLiftLaws_of_isPlace (hpc : IsPlace M sort pc) (T : List Bool) :
    StrLiftLaws M sort pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) T := by
  obtain ⟨hp, -, hQh, hQi, hPh, hPi⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨hg, hc⟩ := legCap_gram_of_isPlace hpc
  exact strLiftLaws hc hp hQi hPi hQh hPh (returning_herm_of hpc (padded [])) hg T (returning_herm_of hpc (padded T))

end Shores

end SymPlGH.Paper.Section15Steps
