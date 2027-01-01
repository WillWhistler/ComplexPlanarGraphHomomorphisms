module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjection
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsShoreChartsCable
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreBase
public import SymPlGH.Evaluation.Odd.Fine.PalettePairWords
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Paper.Section15BundlesAmbientWords
public import SymPlGH.Paper.Section15BundlesPlacement

/-!
# The palette frame data of the shores, and realisability in its bank (Lemma 15.72(iii))

At the matrices of the shores, the outer codes on one pin of their shore at their class charts and the two leg
letters `V` (`true`) and `Vᵛ` (`false`) on their pins are palette frame data of the local palette
(`shorePaletteFrameData`). The leg letters are the left letters of the grades `1` and `period - 1`
(`shoreLetterWord_eq`), and the passages of the outer codes through them are members (`shorePaletteFrameData_slotPasses`,
Theorem 15.11).

A member of the bank of these frame data between a word in the leg letters and itself is realisable on the strings of
wires with lists adjoined, read through the coordinates of the string of legs of the word
(`shorePaletteFrameData_mem_realisable`), and conversely (`shorePaletteFrameData_bank_iff_realisable`): the list wire
read on the cable of the outer code words is the list wire of the shores (`cableListChart_eq`), and a word in the leg
letters is its string of legs up to the realisable relabellings of the legs (`legLetterChart_toString`,
`legString_toLetter`).

Paper: Lemma 15.72(iii), Lemma 15.17, Theorem 15.11, Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Record.Direct (emptyChart frameCableWord frameCableChart)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-! ### The frame data -/

/-- **The word of a leg letter**: one pin of the left shore at the current of the leg. -/
abbrev shoreLetterWord (b : Bool) : Word (Letter LP) :=
  .letter ((shoreKindCharts M).legSide b, (shoreKindCharts M).legCurrent b)

/-- **The leg letters are the left letters of the grades `1` (`V`) and `period - 1` (`Vᵛ`).** -/
theorem shoreLetterWord_eq (b : Bool) :
    shoreLetterWord M b = leftWord D period (if b then 1 else period - 1) := by
  cases b <;> rfl

/-- **The palette frame data of the shores**: the outer codes on one pin of their shore at their class charts, and the
leg letters on the pins of the left shore at their pin charts. -/
def shorePaletteFrameData : Fine.PaletteFrameData LP (shoreFamily M) (fun _ : Bool => Fin q) where
  codeWord := outerCodeWord D period
  codeChart := outerCodeChart S.charts
  codeIso := outerCodeChart_iso S.charts
  codeWire := outerCode_wire xfer S.charts
  letterWord := shoreLetterWord M
  letterChart b := (shoreKindCharts M).legChart b
  letterIso b := (shoreKindCharts M).legIso b
  letterWire b := legWord_wire (M := M) C positive b
  emptyWire := local_emptyWire xfer S.charts roots C conj keep

/-- **The passages of the outer codes through the leg letters are members** (Theorem 15.11): the charged passages of
the left letters of the grades `period - 1` and `1`. -/
theorem shorePaletteFrameData_slotPasses :
    (shorePaletteFrameData M xfer roots conj keep positive).SlotPassesBank (bundleLetterCarrier M) := by
  intro b s
  cases b
  · exact ChargedBase.pass_mem xfer ⟨false, period - 1, M.Lv, leftLv_eq M⟩ s
  · exact ChargedBase.pass_mem xfer ⟨false, 1, M.L1, leftL1_eq M⟩ s

/-! ### Words in the leg letters as wires -/

/-- **A word in the leg letters as a wire**: its letters side by side, the empty word the empty wire. -/
def legLetterChart : (w : Word Bool) → WordChart LP (Fine.wordTy (fun _ : Bool => Fin q) w)
  | .empty => emptyWord
  | .letter b => (shoreKindCharts M).legWord b
  | .tensor u v => (legLetterChart u).tensor (legLetterChart v)

/-- **The palette chart of a word in the leg letters, as a wire.** -/
def shorePalChart (w : Word Bool) : WordChart LP (Fine.wordTy (fun _ : Bool => Fin q) w) where
  k := (shorePaletteFrameData M xfer roots conj keep positive).palLen w
  side := (shorePaletteFrameData M xfer roots conj keep positive).palShores w
  current := (shorePaletteFrameData M xfer roots conj keep positive).palCurrents w
  chart := (shorePaletteFrameData M xfer roots conj keep positive).palChart w
  iso := (shorePaletteFrameData M xfer roots conj keep positive).pal_iso w

/-- **The palette chart of a word in the leg letters is the wire of the word.** -/
theorem shorePalChart_eq : ∀ w : Word Bool,
    shorePalChart M xfer roots conj keep positive w = legLetterChart M w
  | .empty => WordChart.Recast.eq ⟨rfl, funext fun i => i.elim0, funext fun i => i.elim0, by ext w x; rfl⟩
  | .letter b => rfl
  | .tensor u v => by
    have e : shorePalChart M xfer roots conj keep positive (.tensor u v) =
        (shorePalChart M xfer roots conj keep positive u).tensor (shorePalChart M xfer roots conj keep positive v) :=
      rfl
    rw [e, shorePalChart_eq u, shorePalChart_eq v]
    rfl

/-- **The bank of the frame data is the realisability of the list wire beside the words.** -/
theorem shorePaletteFrameData_bank_iff {n : ℕ} (s : Fin (n + 2) → Bool) (u v : Word Bool)
    (E : Matrix ((shoreFamily M).Tup s × Fine.wordTy (fun _ : Bool => Fin q) v)
      ((shoreFamily M).Tup s × Fine.wordTy (fun _ : Bool => Fin q) u) ℂ) :
    E ∈ (shorePaletteFrameData M xfer roots conj keep positive).bank s u v ↔
      (((shoreKindCharts M).listChart s).tensor (legLetterChart M u)).Realisable
        (((shoreKindCharts M).listChart s).tensor (legLetterChart M v)) E := by
  rw [← shorePalChart_eq M xfer roots conj keep positive u, ← shorePalChart_eq M xfer roots conj keep positive v,
    ← cableListChart_eq M s]
  exact Iff.rfl

include positive in
/-- **A word in the leg letters is its string of legs**, by the realisable relabelling of the coordinates. -/
theorem legLetterChart_toString : ∀ w : Word Bool,
    (legLetterChart M w).Realisable ((shoreKindCharts M).legString (wordLegs w))
      (coordRelabel (wordLegsEquiv q w).symm)
  | .empty => (legString_wire (M := M) C positive []).of_eq
      ((coordRelabel_congr fun _ => rfl).trans coordRelabel_refl).symm
  | .letter b => (leg_singleString_realisable M positive b).of_eq (coordRelabel_congr fun _ => rfl)
  | .tensor u v => by
    have h1 := (legLetterChart_toString u).tensor (legLetterChart_toString v)
    have h2 := legString_join_realisable M positive (wordLegs u) (wordLegs v)
    refine (h1.comp h2).of_eq ?_
    rw [coordRelabel_kron, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

include positive in
/-- **The string of legs of a word in the leg letters is the word**, by the realisable relabelling of the
coordinates. -/
theorem legString_toLetter : ∀ w : Word Bool,
    ((shoreKindCharts M).legString (wordLegs w)).Realisable (legLetterChart M w)
      (coordRelabel (wordLegsEquiv q w))
  | .empty => (legString_wire (M := M) C positive []).of_eq
      ((coordRelabel_congr fun _ => rfl).trans coordRelabel_refl).symm
  | .letter b => (singleString_leg_realisable M positive b).of_eq (coordRelabel_congr fun _ => rfl)
  | .tensor u v => by
    have h1 := legString_split_realisable M positive (wordLegs u) (wordLegs v)
    have h2 := (legString_toLetter u).tensor (legString_toLetter v)
    refine (h1.comp h2).of_eq ?_
    rw [coordRelabel_kron, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-! ### Realisability in the bank of the frame data -/

/-- **A member of the bank of the frame data at a word in the leg letters is realisable** on the strings of wires with
lists adjoined, read through the coordinates of the string of legs of the word. -/
theorem shorePaletteFrameData_mem_realisable {n : ℕ} (s : Fin (n + 2) → Bool) (w : Word Bool)
    (E : Matrix ((shoreFamily M).Tup s × strType q (wordLegs w)) ((shoreFamily M).Tup s × strType q (wordLegs w)) ℂ)
    (hE : E.submatrix (Prod.map id (wordLegsEquiv q w)) (Prod.map id (wordLegsEquiv q w)) ∈
      (shorePaletteFrameData M xfer roots conj keep positive).bank s w w) :
    (shoreKindCharts M).Realisable s (wordLegs w) (wordLegs w) E := by
  have h := (shorePaletteFrameData_bank_iff M xfer roots conj keep positive s w w _).1 hE
  have wL := kindList_one_realisable M xfer s
  have toS := wL.tensor (legLetterChart_toString M positive w)
  have toL := wL.tensor (legString_toLetter M positive w)
  refine ((toL.comp h).comp toS).of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel, ← Matrix.mul_assoc, coordRelabel_mul_mul_coordRelabel]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp

/-- **Membership in the bank of the frame data at a word in the leg letters is realisability** on the strings of
wires with lists adjoined, read through the coordinates of the string of legs of the word. -/
theorem shorePaletteFrameData_bank_iff_realisable {n : ℕ} (s : Fin (n + 2) → Bool) (w : Word Bool)
    (E : Matrix ((shoreFamily M).Tup s × strType q (wordLegs w)) ((shoreFamily M).Tup s × strType q (wordLegs w)) ℂ) :
    E.submatrix (Prod.map id (wordLegsEquiv q w)) (Prod.map id (wordLegsEquiv q w)) ∈
      (shorePaletteFrameData M xfer roots conj keep positive).bank s w w ↔
      (shoreKindCharts M).Realisable s (wordLegs w) (wordLegs w) E := by
  refine ⟨shorePaletteFrameData_mem_realisable M xfer roots conj keep positive s w E, fun hE => ?_⟩
  refine (shorePaletteFrameData_bank_iff M xfer roots conj keep positive s w w _).2 ?_
  have wL := kindList_one_realisable M xfer s
  have toS := wL.tensor (legLetterChart_toString M positive w)
  have toL := wL.tensor (legString_toLetter M positive w)
  refine ((toS.comp hE).comp toL).of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel, ← Matrix.mul_assoc, coordRelabel_mul_mul_coordRelabel]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp

/-! ### The ambient words of the bundles beside the cell words -/

/-- **The outer code of a shore as a wire** on its pin, at its class chart. -/
def outerCodeWire (s : Bool) : WordChart LP ((shoreFamily M).X s) where
  k := len (outerCodeWord D period s)
  side := shores (outerCodeWord D period s)
  current := currents (outerCodeWord D period s)
  chart := outerCodeChart S.charts s
  iso := outerCodeChart_iso S.charts s

/-- The matrix of a bijection is the relabelling along its inverse. -/
theorem ofEquiv_eq_coordRelabel {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : X ≃ Y) :
    ofEquiv e = coordRelabel e.symm := by
  ext y x
  rw [ofEquiv_apply, coordRelabel_apply]
  exact if_congr ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩ rfl rfl

include xfer in
/-- **The list wire of one slot of each sort is the pair of the outer codes**, by the relabelling of the tuples as
pairs of points. -/
theorem listPair_realisable :
    ((shoreKindCharts M).listChart bundleSort).Realisable ((outerCodeWire M false).tensor (outerCodeWire M true))
      (coordRelabel (pairTupEquiv' (shoreFamily M)).symm) := by
  have h := kindList_one_realisable M xfer bundleSort
  have k := (LP).currentCodeMapBank_recastCuts h rfl rfl
    (u' := ((shoreKindCharts M).listChart bundleSort).side)
    (v' := ((outerCodeWire M false).tensor (outerCodeWire M true)).side)
    (p' := ((shoreKindCharts M).listChart bundleSort).current)
    (q' := ((outerCodeWire M false).tensor (outerCodeWire M true)).current)
    (by funext i; rfl) (by funext i; fin_cases i <;> rfl) (by funext i; rfl) (by funext i; fin_cases i <;> rfl)
    (Equiv.refl _) (pairTupEquiv' (shoreFamily M)).symm
    (A' := ((shoreKindCharts M).listChart bundleSort).chart)
    (B' := ((outerCodeWire M false).tensor (outerCodeWire M true)).chart) (by ext w x; rfl) (by
      ext w ⟨x₀, x₁⟩
      change ∏ i : Fin 2, (shoreKindCharts M).kindChart (bundleSort i) (fun _ => (w ∘ Fin.cast rfl) i)
          (((pairTupEquiv' (shoreFamily M)).symm (x₀, x₁)) i) =
        outerCodeChart S.charts false (fun i => w (Fin.castAdd 1 i)) x₀ *
          outerCodeChart S.charts true (fun j => w (Fin.natAdd 1 j)) x₁
      rw [Fin.prod_univ_two]
      refine congrArg₂ (· * ·) ?_ ?_
      · change outerCodeChart S.charts false (fun _ => w (Fin.castAdd 1 (0 : Fin 1))) x₀ = _
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]
      · change outerCodeChart S.charts true (fun _ => w (Fin.natAdd 1 (0 : Fin 1))) x₁ = _
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i])
  exact k

include positive in
/-- **A string of legs is the word of its legs**, by the relabelling of the coordinates. -/
theorem legString_toLegWord : ∀ T : List Bool,
    ((shoreKindCharts M).legString T).Realisable (legLetterChart M (legWord T)) (coordRelabel (legWordEquiv q T))
  | [] => (legString_wire (M := M) C positive []).of_eq
      ((coordRelabel_congr fun _ => rfl).trans coordRelabel_refl).symm
  | b :: T => ((legWord_wire (M := M) C positive b).tensor (legString_toLegWord T)).of_eq (by
      rw [one_kron_coordRelabel]
      exact coordRelabel_congr fun _ => rfl)

include xfer positive in
/-- **The list wire of a pair beside a string of legs is the pair of the outer codes beside the word of the legs.** -/
theorem bundleCell_realisable (T : List Bool) :
    (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString T)).Realisable
      (((outerCodeWire M false).tensor (outerCodeWire M true)).tensor (legLetterChart M (legWord T)))
      (ofEquiv ((pairTupEquiv' (shoreFamily M)).prodCongr (legWordEquiv q T).symm)) :=
  ((listPair_realisable M xfer).tensor (legString_toLegWord M positive T)).of_eq (by
    rw [ofEquiv_eq_coordRelabel, coordRelabel_kron]
    exact coordRelabel_congr fun _ => rfl)

/-- **The opening of the ambient word of a bundle as its pair of points beside its cell word is a member**, between
the ambient chart of the bundle and the class charts of the outer codes beside the palette chart of the cell word. -/
theorem shorePalette_hNewAt (n : ℕ) :
    ofEquiv ((pairTupEquiv' (shoreFamily M)).prodCongr (legWordEquiv q (realPow n)).symm) ∈ (LP).currentCodeMapBank
      (shores (bundleAmb M n))
      (shores (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWord (legWord (realPow n)))))
      (currents (bundleAmb M n))
      (currents (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWord (legWord (realPow n)))))
      (bundleAmbChart M n)
      (orderedProductChart (orderedProductChart ((shorePaletteFrameData M xfer roots conj keep positive).codeChart false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeChart true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWordChart (legWord (realPow n)))) := by
  set Dd := shorePaletteFrameData M xfer roots conj keep positive
  have h := bundleCell_realisable M xfer positive (realPow n)
  rw [← shorePalChart_eq M xfer roots conj keep positive (legWord (realPow n))] at h
  have hA := bundleAmb_fits M n
  have hs : Fin.append (Fin.append (shores (outerCodeWord D period false)) (shores (outerCodeWord D period true)))
      (Dd.palShores (legWord (realPow n))) ∘
        Fin.cast (congrArg (len (.tensor (outerCodeWord D period false) (outerCodeWord D period true)) + ·)
          (Dd.len_palWord (legWord (realPow n)))) =
      shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (legWord (realPow n)))) := by
    rw [shores_tensor, shores_tensor, ← Dd.shores_palWord (legWord (realPow n))]
    exact Fine.append_comp_castRight _ _ _
  have hc : Fin.append (Fin.append (currents (outerCodeWord D period false)) (currents (outerCodeWord D period true)))
      (Dd.palCurrents (legWord (realPow n))) ∘
        Fin.cast (congrArg (len (.tensor (outerCodeWord D period false) (outerCodeWord D period true)) + ·)
          (Dd.len_palWord (legWord (realPow n)))) =
      currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (legWord (realPow n)))) := by
    rw [currents_tensor, currents_tensor, ← Dd.currents_palWord (legWord (realPow n))]
    exact Fine.append_comp_castRight _ _ _
  have k := (LP).currentCodeMapBank_recastCuts h hA.len_eq
    (congrArg (len (.tensor (outerCodeWord D period false) (outerCodeWord D period true)) + ·)
      (Dd.len_palWord (legWord (realPow n))))
    hA.shores_eq hs hA.currents_eq hc (Equiv.refl _) (Equiv.refl _) rfl
    (Fine.orderedProductChart_castRight (Dd.len_palWord (legWord (realPow n))).symm _ _)
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at k
  exact k

section Bundles

variable (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **The opening of the ambient word of a bundle as its pair of points beside its cell word is a member** (the last
chart change of Lemma 15.72(iii)): `ofEquiv` of the coordinates of the bundle opened as its pair of points beside its
cell word, between the ambient chart of the bundle and the class charts of the outer codes beside the palette chart
of its cell word. -/
theorem shorePalette_hNew {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (t : ι) :
    ofEquiv (bundleCellEquiv M xfer roots conj keep positive d W t) ∈ (LP).currentCodeMapBank
      (shores (bundleAmb M (wordLen (W t).B.X.word)))
      (shores (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWord
          (bundleCellWord M xfer roots conj keep positive d W t))))
      (currents (bundleAmb M (wordLen (W t).B.X.word)))
      (currents (.tensor (.tensor ((shorePaletteFrameData M xfer roots conj keep positive).codeWord false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeWord true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWord
          (bundleCellWord M xfer roots conj keep positive d W t))))
      (bundleAmbChart M (wordLen (W t).B.X.word))
      (orderedProductChart (orderedProductChart ((shorePaletteFrameData M xfer roots conj keep positive).codeChart false)
        ((shorePaletteFrameData M xfer roots conj keep positive).codeChart true))
        ((shorePaletteFrameData M xfer roots conj keep positive).palWordChart
          (bundleCellWord M xfer roots conj keep positive d W t))) :=
  shorePalette_hNewAt M xfer roots conj keep positive (wordLen (W t).B.X.word)

/-- **The old codes of the placement of the bundles are the outer codes of the frame data**: the identity of each
outer code is a member between its chart in the placement by ranges and its class chart. -/
theorem shorePalette_hOld (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (hper : 2 < period) (s : Bool) :
    (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ) ∈ (LP).currentCodeMapBank
      (shores (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj
        keep).amb (Sum.inl s)))
      (shores ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s))
      (currents (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj
        keep).amb (Sum.inl s)))
      (currents ((shorePaletteFrameData M xfer roots conj keep positive).codeWord s))
      (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj
        keep).codeChart (Sum.inl s))
      ((shorePaletteFrameData M xfer roots conj keep positive).codeChart s) := by
  rw [(bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_codeChart_inl xfer roots C conj
    keep s]
  exact outerCode_wire xfer S.charts s

end Bundles

end SymPlGH.Paper.Section15Steps
