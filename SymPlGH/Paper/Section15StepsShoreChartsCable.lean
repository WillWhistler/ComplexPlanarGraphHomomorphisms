module

public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable

/-!
# Section 15.11: the list wire read on the cable of the outer code words is the list wire of the shores

The constructions of the steps (7a)–(7e) read the list wire on the concatenated words of the outer codes,
by the chart of the frame cable (`frameCableChart`); the wires of Part D read it by the charts of the coarse
label wires on single terminals (`KindCharts.listChart`). The two readings are the same wire read on a
boundary (`cableListChart_eq`), so every member at the one is a member at the other.

* `len_frameCable_letters`, `flat_frameCable_letters`, `frameCableChart_letters`: the cable of one-letter
  words: its length, its letters and its chart.
* `cableListChart`, `cableListChart_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Record.Direct (frameCableWord frameCableChart frameCableChart_isometry oneSlotEquiv)
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Letters

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The cable of `N + 1` one-letter words has `N + 1` letters.** -/
theorem len_frameCable_letters : ∀ {N : ℕ} (a : Fin (N + 1) → Letter R),
    len (frameCableWord (fun i => (.letter (a i) : Word (Letter R)))) = N + 1
  | 0, _ => rfl
  | N + 1, a => by
    show 1 + len (frameCableWord (fun i : Fin (N + 1) => (.letter (a i.succ) : Word (Letter R)))) = N + 2
    rw [len_frameCable_letters]
    omega

theorem append_one_val_zero {α : Type} {L : ℕ} (x : Fin 1 → α) (y : Fin L → α) (k : Fin (1 + L)) (hk : k.val = 0) :
    Fin.append x y k = x 0 := by
  have : k = Fin.castAdd L 0 := Fin.ext (by simp [hk])
  subst this
  exact Fin.append_left _ _ _

theorem append_one_val_succ {α : Type} {L : ℕ} (x : Fin 1 → α) (y : Fin L → α) (k : Fin (1 + L)) (j : Fin L)
    (hk : k.val = j.val + 1) : Fin.append x y k = y j := by
  have : k = Fin.natAdd 1 j := Fin.ext (by simp [hk, Nat.add_comm])
  subst this
  exact Fin.append_right _ _ _

/-- **The letters of the cable of one-letter words.** -/
theorem flat_frameCable_letters : ∀ {N : ℕ} (a : Fin (N + 1) → Letter R) (i : Fin (N + 1)),
    flat (frameCableWord (fun i => (.letter (a i) : Word (Letter R))))
      (Fin.cast (len_frameCable_letters a).symm i) = a i
  | 0, a, i => by
    rw [Fin.fin_one_eq_zero i]; rfl
  | N + 1, a, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact append_one_val_zero _ _ _ (by simp)
    · refine (append_one_val_succ _ _ _ (Fin.cast (len_frameCable_letters (fun i : Fin (N + 1) => a i.succ)).symm j)
        (by simp)).trans ?_
      exact flat_frameCable_letters (fun i : Fin (N + 1) => a i.succ) j

/-- **The chart of the cable of one-letter words** is the product of the charts of the letters. -/
theorem frameCableChart_letters : ∀ {N : ℕ} {C : Fin (N + 1) → Type} (a : Fin (N + 1) → Letter R)
    (χ : ∀ i, Matrix (Fin 1 → Fin q ⊕ Fin q) (C i) ℂ) (w : Fin (len (frameCableWord
      (fun i => (.letter (a i) : Word (Letter R))))) → Fin q ⊕ Fin q) (z : ∀ i, C i),
    frameCableChart (fun i => (.letter (a i) : Word (Letter R))) χ w z =
      ∏ i, χ i (fun _ => w (Fin.cast (len_frameCable_letters a).symm i)) (z i)
  | 0, C, a, χ, w, z => by
    show χ 0 w (z 0) = _
    rw [Fin.prod_univ_one]
    congr 1
    funext k
    rw [Fin.fin_one_eq_zero k]
    exact congrArg w (Fin.ext rfl)
  | N + 1, C, a, χ, w, z => by
    show χ 0 (fun i => w (Fin.castAdd _ i)) (z 0) *
        frameCableChart (fun i : Fin (N + 1) => (.letter (a i.succ) : Word (Letter R))) (fun i => χ i.succ)
          (fun j => w (Fin.natAdd 1 j)) (fun i => z i.succ) = _
    rw [frameCableChart_letters (fun i : Fin (N + 1) => a i.succ) (fun i => χ i.succ)]
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg₂ (fun s t : ℂ => s * t) ?_ (Finset.prod_congr rfl fun j _ => ?_)
    · congr 1
      funext k
      rw [Fin.fin_one_eq_zero k]
      exact congrArg w (Fin.ext rfl)
    · congr 1
      funext k
      exact congrArg w (Fin.ext (by simp [Nat.add_comm]))

end Letters

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) in
/-- **The list wire read on the cable of the outer code words** (the reading of (7a)–(7e)). -/
def cableListChart {N : ℕ} (sort : Fin (N + 1) → Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (CodeFamily.Tup (shoreFamily M) sort) where
  k := len (frameCableWord (fun i => outerCodeWord D period (sort i)))
  side := shores (frameCableWord (fun i => outerCodeWord D period (sort i)))
  current := currents (frameCableWord (fun i => outerCodeWord D period (sort i)))
  chart := frameCableChart (fun i => outerCodeWord D period (sort i)) (fun i => outerCodeChart charts (sort i))
  iso := frameCableChart_isometry _ _ (fun i => outerCodeChart_iso charts (sort i))

/-- **The two readings of the list wire are the same wire.** -/
theorem cableListChart_eq (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin (N + 1) → Bool) :
    cableListChart M sort = (shoreKindCharts M).listChart sort := by
  have hlen := len_frameCable_letters
    (fun i : Fin (N + 1) => ((sort i, 0) : Letter (FramedCyclicPresentation.localPalette D period)))
  have hflat := flat_frameCable_letters
    (fun i : Fin (N + 1) => ((sort i, 0) : Letter (FramedCyclicPresentation.localPalette D period)))
  refine WordChart.Recast.eq ⟨hlen.symm, ?_, ?_, ?_⟩
  · funext i
    exact congrArg Prod.fst (hflat i)
  · funext i
    exact congrArg Prod.snd (hflat i)
  · ext w z
    simp only [Matrix.submatrix_apply, id]
    show frameCableChart (fun i => (.letter ((sort i, 0) : Letter (FramedCyclicPresentation.localPalette D period)) :
      Word (Letter (FramedCyclicPresentation.localPalette D period)))) (fun i => outerCodeChart charts (sort i))
        (w ∘ Fin.cast hlen) z = ∏ i, (shoreKindCharts M).kindChart (sort i) (fun _ => w i) (z i)
    refine (frameCableChart_letters (C := fun i => (shoreFamily M).X (sort i))
      (fun i : Fin (N + 1) => ((sort i, 0) : Letter (FramedCyclicPresentation.localPalette D period)))
      (fun i => outerCodeChart charts (sort i)) (w ∘ Fin.cast hlen) z).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [outerCodeChart_eq_kindChart (M := M)]
    congr 1

/-- **The leg `V` (`true`) and its dual (`false`) are the left letters of the grades `1` and `period - 1`**, read
by their pin charts. -/
theorem legWord_eq_pin (M : pair.ShoreMatrices C finite charts) (b : Bool) :
    (shoreKindCharts M).legWord b =
      ⟨len (leftWord D period (if b then 1 else period - 1)), shores (leftWord D period (if b then 1 else period - 1)),
        currents (leftWord D period (if b then 1 else period - 1)),
        wordPinChart (leftWord D period (if b then 1 else period - 1)), wordPinChart_iso _⟩ := by
  cases b <;> rfl

/-- **The fine wire of rows is read by the pin of its shore and the fine incidence of its classes.** -/
theorem fineWordL_eq (M : pair.ShoreMatrices C finite charts)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    (shoreFineWires M d).wordL =
      ⟨1, fun _ => false, 0, physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.right,
        by rw [← d.chartL]; exact d.F.isometry false⟩ := by
  have hs : d.F.shore false = false := by rw [d.shore]; rfl
  have hc := d.chartL
  unfold shoreFineWires
  simp only [hs]
  congr 1

/-- **The fine wire of columns is read by the pin of its shore and the fine incidence of its classes.** -/
theorem fineWordR_eq (M : pair.ShoreMatrices C finite charts)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    (shoreFineWires M d).wordR =
      ⟨1, fun _ => true, 0, physicalPinChart (controlEmbedding q q) * fineIncidence charts.left,
        by rw [← d.chartR]; exact d.F.isometry true⟩ := by
  have hs : d.F.shore true = true := by rw [d.shore]; rfl
  have hc := d.chartR
  unfold shoreFineWires
  simp only [hs]
  congr 1

end Shores

end SymPlGH.Paper.Section15Steps
