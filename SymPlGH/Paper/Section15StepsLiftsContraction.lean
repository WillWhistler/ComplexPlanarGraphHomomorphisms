module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39

/-!
# Section 15.11, Lemma 15.42 (8a): the contraction at the place, the statement

For nonempty strings `S`, `S'` of legs and a place `p_c`, the map `ε_{S,S'}` from `(S Vᵛ)^c ⊗ (V S')^c` to `(S S')^c`
concatenates the two strings and applies the cap of the leg to the two letters `Vᵛ V` in the middle, cut to the
place on the inputs and the output.

* `capConcatTo K sort pc S S' U h`: the map `ε_{S,S'}`, onto the string `U = S S'`, for the wires `K` of Part D;
* `CapConcatPasses K sort pc c`: `ε_{S,S'}` commutes with the passages `c` for all nonempty `S`, `S'` (8a);
* `junctionConcat_eq`, `hostLeft_eq`, `hostRight_eq`: the junction of two padded strings and the two actions of the
  host are instances of `ε`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem append_cap_junction (S S' : List Bool) :
    (S ++ [false]) ++ (true :: S') = S ++ (false :: true :: S') := by
  simp

/-- **The contraction at the place** `ε_{S,S'} : (S Vᵛ)^c ⊗ (V S')^c → (S S')^c` (Lemma 15.42): the two strings
concatenated, the cap of the leg on the two letters `Vᵛ V` in the middle, cut to the place on the inputs and on the
output; onto the string `U = S S'`. -/
def capConcatTo (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (G × strType q U) ((G × strType q (S ++ [false])) × (G × strType q (true :: S'))) ℂ :=
  returning K sort pc U * capJunction M sort S S' U h *
    strConcatTo K sort (S ++ [false]) (true :: S') (S ++ (false :: true :: S')) (append_cap_junction S S') *
    (returning K sort pc (S ++ [false]) ⊗ₖ returning K sort pc (true :: S'))

/-- **(8a) for a family of passages**: for all nonempty strings `S`, `S'`, the contraction `ε_{S,S'}` commutes with the
passages, `c_{S S'} (1 ⊗ ε) = (ε ⊗ 1) c_{S Vᵛ, V S'}`. -/
def CapConcatPasses {Dw : Type} [Fintype Dw] [DecidableEq Dw]
    (c : ∀ T : List Bool, Matrix ((G × strType q T) × Dw) (Dw × (G × strType q T)) ℂ) : Prop :=
  ∀ (S S' U : List Bool) (h : S ++ S' = U), S ≠ [] → S' ≠ [] →
    PassesHostMap (c (S ++ [false])) (c (true :: S')) (c U) (capConcatTo M K sort pc S S' U h)

theorem junctionConcat_eq (T T' : List Bool) :
    junctionConcat M sort pc T T' =
      capConcatTo M (shoreKindCharts M) sort pc (true :: T) (T' ++ [false]) (padded (T ++ T'))
        (padded_junction_eq T T') := rfl

theorem hostLeft_eq (T : List Bool) :
    hostLeft M sort pc T = capConcatTo M (shoreKindCharts M) sort pc [true] (T ++ [false]) (padded T) rfl := rfl

theorem hostRight_eq (T : List Bool) :
    hostRight M sort pc T = capConcatTo M (shoreKindCharts M) sort pc (true :: T) [false] (padded T)
      (by simp [padded]) := rfl


variable {d : FineCodeData M.X charts.right charts.left}
  (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

/-- **The junction field of `FinePasses39`** from (8a) for the passages of both sides. -/
theorem junction_of_capConcat
    (h : ∀ b : Bool, CapConcatPasses M (shoreKindCharts M) sort pc (fun T => finePassOf (FPc T) b))
    (b : Bool) (T T' : List Bool) :
    PassesHostMap (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) T' b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) (T ++ T') b) (junctionConcat M sort pc T T') :=
  h b (true :: T) (T' ++ [false]) (padded (T ++ T')) (padded_junction_eq T T') (List.cons_ne_nil _ _) (by simp)

/-- **The left action of the host passes** (Lemma 15.43(i)), from (8a). -/
theorem hostLeft_of_capConcat
    (h : ∀ b : Bool, CapConcatPasses M (shoreKindCharts M) sort pc (fun T => finePassOf (FPc T) b))
    (b : Bool) (T : List Bool) :
    PassesHostMap (paddedFinePass M d sort pc (fun T => FPc (padded T)) [] b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b) (hostLeft M sort pc T) :=
  h b [true] (T ++ [false]) (padded T) rfl (List.cons_ne_nil _ _) (by simp)

/-- **The right action of the host passes** (Lemma 15.43(i)), from (8a). -/
theorem hostRight_of_capConcat
    (h : ∀ b : Bool, CapConcatPasses M (shoreKindCharts M) sort pc (fun T => finePassOf (FPc T) b))
    (b : Bool) (T : List Bool) :
    PassesHostMap (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) [] b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b) (hostRight M sort pc T) :=
  h b (true :: T) [false] (padded T) (by simp [padded]) (List.cons_ne_nil _ _) (by simp)

end SymPlGH.Paper.Section15Steps
