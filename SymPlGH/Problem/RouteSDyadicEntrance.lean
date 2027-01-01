module

public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Problem.Flat.FlatCorePaidCyclicFrame
public import SymPlGH.Problem.Flat.FlatCorePaidDyadicFrame
public import SymPlGH.Problem.Cyclic.CyclicTagOnePower

/-!
# The paid cyclic entrance at a two-primary core
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "PublicBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
local notation "PublicValue" => value D.originalPresentation.symmetricBlockPresentation
private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

/-- A nonzero actual unmarked outlet with a vertex of odd degree. -/
def HasUnmarkedOddLeaf {P : Presentation q q} (palette : ResiduePalette P) : Prop :=
  ∃ side : Bool, ∃ degree : ℕ, Odd degree ∧
    ∃ G : ResidueBoundaryGadget palette (fun _ : Fin 1 => side),
      G.UnmarkedTerminals ∧ boundaryVertexDegree G.input.graph.val (G.ports 0) = degree ∧ G.tensor ≠ 0

/-- A nonzero original word compatible with tag one on one shore. -/
def HasLocalTagOneWord {P : Presentation q q} (palette : ResiduePalette P) : Prop :=
  (∃ word : List (Fin P.leftFields.length), (word.map palette.left_grade).sum ≡ 1 [MOD palette.leftOrder] ∧
    gradedProductTable P.leftFields word ≠ 0) ∨
  (∃ word : List (Fin P.rightFields.length), (word.map palette.right_grade).sum ≡ 1 [MOD palette.rightOrder] ∧
    gradedProductTable P.rightFields word ≠ 0)

/-- The local tag-one resource is a fixed word of actual marks. -/
theorem hasLocalTagOneWord_of_liveOdd {P : Presentation q q} (palette : ResiduePalette P) {exponent : ℕ}
    (positive : 0 < exponent) (leftDivides : palette.leftOrder ∣ 2 ^ exponent)
    (rightDivides : palette.rightOrder ∣ 2 ^ exponent) (live : HasLocalLiveOddPlacement palette) :
    HasLocalTagOneWord palette := by
  have onShore (fields : List (Fin q → P.field.K)) (grade : Fin fields.length → ℕ) (order : ℕ)
      (divides : order ∣ 2 ^ exponent) (degree : ℕ) (odd : Odd degree) (word : List (Fin fields.length))
      (legal : (word.map grade).sum ≡ degree [MOD order]) (value : gradedProductTable fields word ≠ 0) :
      ∃ tags : List (Fin fields.length), (tags.map grade).sum ≡ 1 [MOD order] ∧ gradedProductTable fields tags ≠ 0 := by
    obtain ⟨power, _, _, _, allowed, read⟩ := exists_tagOnePowerWord_of_oddDegree fields grade word positive divides odd
        legal
    refine ⟨(List.replicate power word).flatten,allowed,?_⟩
    intro zero
    apply value
    funext x
    by_contra nonzero
    have killed := congrFun (read.symm.trans zero) x
    exact (pow_ne_zero power nonzero) (by simpa only [Pi.pow_apply,Pi.zero_apply] using killed)
  rcases live with ⟨degree,odd,word,legal,value⟩ | ⟨degree,odd,word,legal,value⟩
  · exact Or.inl (onShore P.leftFields palette.left_grade palette.leftOrder leftDivides degree odd word legal value)
  · exact Or.inr (onShore P.rightFields palette.right_grade palette.rightOrder rightDivides degree odd word legal value)

/-- At a dyadic framed Hadamard block, the local language either has
an actual odd outlet and a tag-one word, or satisfies the even laws. -/
theorem dyadicLocal_odd_or_even {P : Presentation q q} {R : ResiduePalette P}
    (frame : FramedProductData P R) (positive : 0 < q) (s : ℕ)
    (framePeriodic : ∀ i j, frame.presentation.block i j ^ (2 ^ s : ℕ) = 1)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      P.field.complexEmbedding (frame.presentation.block i j)).IsHadamard)
    (leftDivides : frame.leftFramedOrder ∣ 2 ^ s)
    (rightDivides : frame.rightFramedOrder ∣ 2 ^ s) :
    let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
    (HasLocalTagOneWord palette ∧ HasUnmarkedOddLeaf palette) ∨
      FramedCyclicPresentation.IsEvenDatum frame (2 ^ s) := by
  let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
  have leftRead : palette.leftOrder = frame.leftFramedOrder := Nat.gcd_eq_left leftDivides
  have rightRead : palette.rightOrder = frame.rightFramedOrder := Nat.gcd_eq_left rightDivides
  by_cases live : HasLocalLiveOddPlacement palette
  · have enlarge := Nat.pow_dvd_pow 2 (Nat.le_succ s)
    exact Or.inl ⟨hasLocalTagOneWord_of_liveOdd palette (Nat.succ_pos s)
      ((leftRead ▸ leftDivides).trans enlarge) ((rightRead ▸ rightDivides).trans enlarge) live,
      HasLocalLiveOddPlacement.exists_nonzero_leaf palette positive s framePeriodic hadamard live⟩
  · obtain ⟨leftEven, rightEven, leftOddZero, rightOddZero⟩ :=
      even_orders_and_oddWords_zero_of_noLiveOdd palette positive live
    obtain ⟨a,_,leftPower⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp leftDivides
    obtain ⟨b,_,rightPower⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp rightDivides
    exact Or.inr ⟨⟨s,rfl⟩,⟨a,leftRead.trans leftPower⟩,⟨b,rightRead.trans rightPower⟩,
      leftEven,rightEven,leftOddZero,rightOddZero⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
