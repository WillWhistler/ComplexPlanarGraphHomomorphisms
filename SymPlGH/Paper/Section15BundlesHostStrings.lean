module

public import SymPlGH.Paper.Section15BundlesStringMapsNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalRegroup
public import SymPlGH.Evaluation.Odd.Fine.PairMember
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Paper.Section15HostAmbient
public import SymPlGH.Evaluation.Odd.Record.OldPassPairOpened
public import SymPlGH.Paper.Section15StepsBundlesCoarseCarrier
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsLiftsEmpty
public import SymPlGH.Evaluation.Odd.Fine.PlacedColumns
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses

/-!
# Section 15.11: the transports of the host maps of the cell as maps of strings of legs (Lemmas 15.16, 15.17, 15.43)

At the cell of a support pair (`RNatCell`), the last two slots of the outer opening carry the place of
`𝒪 = 𝒞_L ⊗ 𝒞_R` (`cell_lastTwo`: their sorts are `bundleSort = (false, true)`), and the base word of a word over the
alphabet of the cell is a string of legs: its letters `W` and `Wᵛ` are `V = W_1` and `Vᵛ = W_(N−1)`, the legs `true`
and `false` (`cellLegs l = l.map not`).

* `cellStringEquiv`: the coordinates `Tup bundleSort × strType q (cellLegs (rword U))` of the reading at the cell;
* `cellHost_stringMap g`: **the reading at the cell of a map of words over the alphabet of the cell**, as a map between
  strings of legs with the list `𝒪` adjoined;
* `cellHost_decompressed`: **the decompressed transport** `(ι ⊗ 1) F(g) (ι^* ⊗ 1)` of an actual map is the regular
  projection of the old word after the identity of the slots before the last two beside `cellHost_stringMap g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Opened matrices and reindexing -/

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {X Z A B : Type} [Fintype X] [DecidableEq X] [Fintype Z]
  [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A reindexed map beside the identity. -/
theorem submatrix_kron_one (f : Matrix A B ℂ) (e : X ≃ A) (e' : Z ≃ B) (W : Type) [Fintype W] [DecidableEq W] :
    f.submatrix e e' ⊗ₖ (1 : Matrix W W ℂ) =
      (f ⊗ₖ (1 : Matrix W W ℂ)).submatrix (e.prodCongr (Equiv.refl W)) (e'.prodCongr (Equiv.refl W)) := by
  ext ⟨x, w⟩ ⟨z, w'⟩
  simp [Matrix.kroneckerMap_apply]

/-- Products of matrices reindexed on their outer coordinates. -/
theorem submatrix_mul_mul_submatrix {X' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Z'] [DecidableEq Z']
    (a : Matrix A X ℂ) (b : Matrix X Z ℂ) (c : Matrix Z B ℂ) (e : X' ≃ A) (e' : Z' ≃ B) :
    a.submatrix e id * b * c.submatrix id e' = (a * b * c).submatrix e e' := by
  rw [Matrix.submatrix_mul (a * b) c e id e' Function.bijective_id,
    Matrix.submatrix_mul a b e id id Function.bijective_id, Matrix.submatrix_id_id]

end Generic


/-! ### Charts that agree up to a recast -/

section Charts

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {X X₂ Z Z₂ : Type} [Fintype X] [DecidableEq X]
  [Fintype X₂] [DecidableEq X₂] [Fintype Z] [DecidableEq Z] [Fintype Z₂] [DecidableEq Z₂]

/-- **Two wires read on boundaries agree** up to a recast of the boundary and the change `e` of coordinates. -/
structure ChartMatch (A : WordChart R X) (B : WordChart R X₂) (e : X₂ ≃ X) : Prop where
  k : B.k = A.k
  side : A.side ∘ Fin.cast k = B.side
  current : A.current ∘ Fin.cast k = B.current
  chart : A.chart.submatrix (fun pins => pins ∘ Fin.cast k.symm) e = B.chart

/-- **Realisability is carried along agreeing charts.** -/
theorem ChartMatch.realisable {A : WordChart R X} {A₂ : WordChart R X₂} {B : WordChart R Z} {B₂ : WordChart R Z₂}
    {e : X₂ ≃ X} {e' : Z₂ ≃ Z} (hA : ChartMatch A A₂ e) (hB : ChartMatch B B₂ e') {f : Matrix Z X ℂ}
    (h : A.Realisable B f) : A₂.Realisable B₂ (f.submatrix e' e) :=
  R.currentCodeMapBank_recastCuts h hA.k hB.k hA.side hB.side hA.current hB.current e e' hA.chart hB.chart

/-- Agreeing charts with the identity recast. -/
theorem ChartMatch.of_eq {A : WordChart R X} {B : WordChart R X₂} {e : X₂ ≃ X} (k : B.k = A.k)
    (side : ∀ i, A.side (Fin.cast k i) = B.side i) (current : ∀ i, A.current (Fin.cast k i) = B.current i)
    (chart : ∀ w x, A.chart (w ∘ Fin.cast k.symm) (e x) = B.chart w x) : ChartMatch A B e :=
  ⟨k, funext side, funext current, by ext w x; exact chart w x⟩

/-- **Agreement is kept by juxtaposition.** -/
theorem ChartMatch.tensor {A : WordChart R X} {A₂ : WordChart R X₂} {B : WordChart R Z} {B₂ : WordChart R Z₂}
    {e : X₂ ≃ X} {e' : Z₂ ≃ Z} (hA : ChartMatch A A₂ e) (hB : ChartMatch B B₂ e') :
    ChartMatch (A.tensor B) (A₂.tensor B₂) (e.prodCongr e') := by
  obtain ⟨kA, sA, cA, chA, iA⟩ := A
  obtain ⟨kA₂, sA₂, cA₂, chA₂, iA₂⟩ := A₂
  obtain ⟨kB, sB, cB, chB, iB⟩ := B
  obtain ⟨kB₂, sB₂, cB₂, chB₂, iB₂⟩ := B₂
  obtain ⟨hk, hs, hc, hch⟩ := hA
  obtain ⟨hk', hs', hc', hch'⟩ := hB
  dsimp only at hk hs hc hch hk' hs' hc' hch'
  subst hk hk'
  simp only [Fin.cast_refl, Function.comp_id] at hs hc hch hs' hc' hch'
  subst hs hc hch hs' hc' hch'
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Fin.cast_refl, Function.comp_id]; rfl
  · simp only [Fin.cast_refl, Function.comp_id]; rfl
  · ext w ⟨x, z⟩
    simp only [Fin.cast_refl, Function.comp_id, WordChart.tensor, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.prodCongr_apply, Prod.map]

/-- **Agreement is transitive.** -/
theorem ChartMatch.trans {X₃ : Type} [Fintype X₃] [DecidableEq X₃] {A : WordChart R X} {B : WordChart R X₂}
    {E : WordChart R X₃} {e : X₂ ≃ X} {e' : X₃ ≃ X₂} (h : ChartMatch A B e) (h' : ChartMatch B E e') :
    ChartMatch A E (e'.trans e) := by
  obtain ⟨kA, sA, cA, chA, iA⟩ := A
  obtain ⟨kB, sB, cB, chB, iB⟩ := B
  obtain ⟨kE, sE, cE, chE, iE⟩ := E
  obtain ⟨hk, hs, hc, hch⟩ := h
  obtain ⟨hk', hs', hc', hch'⟩ := h'
  dsimp only at hk hs hc hch hk' hs' hc' hch'
  subst hk hk'
  simp only [Fin.cast_refl, Function.comp_id] at hs hc hch hs' hc' hch'
  subst hs hc hch hs' hc' hch'
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Fin.cast_refl, Function.comp_id]
  · simp only [Fin.cast_refl, Function.comp_id]
  · ext w x
    simp only [Fin.cast_refl, Function.comp_id, Matrix.submatrix_apply, Equiv.trans_apply]

end Charts

/-! ### The two actions of the list on strings read through a reindexed carrier -/

section Acts

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Yu Yu' : Type} [Fintype Yu] [DecidableEq Yu] [Fintype Yu']
  [DecidableEq Yu']

/-- The frame passage through a carrier read on new coordinates. -/
theorem framePassage_ofEquiv (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) (Pu : F.Carrier Yu)
    (eu : Yu' ≃ Yu) :
    F.framePassage (Pu.ofEquiv eu) sort =
      (F.framePassage Pu sort).submatrix (eu.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr eu) :=
  cablePass_reindexCarrier _ eu

/-- **The left action of the list algebra on strings read on new coordinates.** -/
theorem adjLeft_reindex (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) (eu : Yu' ≃ Yu) (η : F.Tup sort → ℂ) :
    adjLeft (Y := Yu') F sort η =
      (frobeniusLeftAction (F.frameMul sort) (Matrix.of fun k (_ : Unit) => η k) ⊗ₖ
        (1 : Matrix Yu Yu ℂ)).submatrix ((Equiv.refl _).prodCongr eu) ((Equiv.refl _).prodCongr eu) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp [adjLeft, listLeft, leftMulM, frobeniusLeftAction_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    eu.injective.eq_iff]

/-- **The right action of the list algebra on strings read through a carrier on new coordinates.** -/
theorem adjRight_reindex (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool) (Pu : F.Carrier Yu) (eu : Yu' ≃ Yu)
    (η : F.Tup sort → ℂ) :
    adjRight F sort (Pu.ofEquiv eu) η =
      ((F.framePassage Pu sort)ᴴ * ((1 : Matrix Yu Yu ℂ) ⊗ₖ
          frobeniusRightAction (F.frameMul sort) (Matrix.of fun k (_ : Unit) => η k)) *
        F.framePassage Pu sort).submatrix ((Equiv.refl _).prodCongr eu) ((Equiv.refl _).prodCongr eu) := by
  have h1 : ((1 : Matrix Yu' Yu' ℂ) ⊗ₖ listRight F sort η) =
      ((1 : Matrix Yu Yu ℂ) ⊗ₖ frobeniusRightAction (F.frameMul sort) (Matrix.of fun k (_ : Unit) => η k)).submatrix
        (eu.prodCongr (Equiv.refl _)) (eu.prodCongr (Equiv.refl _)) := by
    ext ⟨y, a⟩ ⟨y', b⟩
    simp [listRight, rightMulM, frobeniusRightAction_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      eu.injective.eq_iff]
  rw [adjRight_eq_conj, framePassage_ofEquiv, h1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **A map commuting with the actions of the list through two carriers commutes with the two actions on the strings
of legs those carriers are, read on new coordinates.** -/
theorem actsCommute_of_frame {T T' : List Bool} {Yw : Type} [Fintype Yw] [DecidableEq Yw]
    (Pu : (shoreFamily M).Carrier Yu) (Pw : (shoreFamily M).Carrier Yw) (eu : strType q T ≃ Yu)
    (ew : strType q T' ≃ Yw) (hu : Pu.ofEquiv eu = (shoreKindCharts M).strCarrier T)
    (hw : Pw.ofEquiv ew = (shoreKindCharts M).strCarrier T')
    (R : Matrix ((shoreFamily M).Tup bundleSort × Yw) ((shoreFamily M).Tup bundleSort × Yu) ℂ)
    (hl : ∀ w, R * (frobeniusLeftAction ((shoreFamily M).frameMul bundleSort) w ⊗ₖ (1 : Matrix Yu Yu ℂ)) =
      (frobeniusLeftAction ((shoreFamily M).frameMul bundleSort) w ⊗ₖ (1 : Matrix Yw Yw ℂ)) * R)
    (hr : ∀ w, R * (((shoreFamily M).framePassage Pu bundleSort)ᴴ * ((1 : Matrix Yu Yu ℂ) ⊗ₖ
          frobeniusRightAction ((shoreFamily M).frameMul bundleSort) w) *
          (shoreFamily M).framePassage Pu bundleSort) =
      (((shoreFamily M).framePassage Pw bundleSort)ᴴ * ((1 : Matrix Yw Yw ℂ) ⊗ₖ
          frobeniusRightAction ((shoreFamily M).frameMul bundleSort) w) *
          (shoreFamily M).framePassage Pw bundleSort) * R) :
    ActsCommute M bundleSort T T' (R.submatrix ((Equiv.refl _).prodCongr ew) ((Equiv.refl _).prodCongr eu)) := by
  intro η
  refine ⟨?_, ?_⟩
  · rw [adjLeft_reindex _ _ eu, adjLeft_reindex _ _ ew, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hl]
  · rw [← hu, ← hw, adjRight_reindex, adjRight_reindex, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hr]

/-- **The two actions through the sorts of the last two slots**: a map commuting with the actions of the list of sorts
`t = bundleSort`, read through the cast of the tuples. -/
theorem actsCommute_of_cast {T T' : List Bool} {Yw : Type} [Fintype Yw] [DecidableEq Yw] (t : Fin 2 → Bool)
    (h : t = bundleSort) (Pu : (shoreFamily M).Carrier Yu) (Pw : (shoreFamily M).Carrier Yw) (eu : strType q T ≃ Yu)
    (ew : strType q T' ≃ Yw) (hu : Pu.ofEquiv eu = (shoreKindCharts M).strCarrier T)
    (hw : Pw.ofEquiv ew = (shoreKindCharts M).strCarrier T')
    (R : Matrix ((shoreFamily M).Tup t × Yw) ((shoreFamily M).Tup t × Yu) ℂ)
    (hl : ∀ w, R * (frobeniusLeftAction ((shoreFamily M).frameMul t) w ⊗ₖ (1 : Matrix Yu Yu ℂ)) =
      (frobeniusLeftAction ((shoreFamily M).frameMul t) w ⊗ₖ (1 : Matrix Yw Yw ℂ)) * R)
    (hr : ∀ w, R * (((shoreFamily M).framePassage Pu t)ᴴ * ((1 : Matrix Yu Yu ℂ) ⊗ₖ
          frobeniusRightAction ((shoreFamily M).frameMul t) w) * (shoreFamily M).framePassage Pu t) =
      (((shoreFamily M).framePassage Pw t)ᴴ * ((1 : Matrix Yw Yw ℂ) ⊗ₖ
          frobeniusRightAction ((shoreFamily M).frameMul t) w) * (shoreFamily M).framePassage Pw t) * R) :
    ActsCommute M bundleSort T T' (R.submatrix ((Equiv.cast (congrArg (shoreFamily M).Tup h.symm)).prodCongr ew)
      ((Equiv.cast (congrArg (shoreFamily M).Tup h.symm)).prodCongr eu)) := by
  subst h
  simp only [Equiv.cast_refl]
  exact actsCommute_of_frame M Pu Pw eu ew hu hw R hl hr

end Acts

/-! ### The cell -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.CTY RNatCell.Notation.CBaseY RNatCell.Notation.CRY RNatCell.Notation.HostY

/-- **The legs of a list of letters of the cell**: `W` (`false`) is the leg `V` (`true`), `Wᵛ` (`true`) the leg `Vᵛ`
(`false`). -/
abbrev cellLegs (l : List Bool) : List Bool := l.map not

variable (period) in
/-- The coordinates of a string of legs are those of the word of the letters of charge `±1` of the list of letters
of the cell. -/
def keptStrEquiv : ∀ l : List Bool,
    strType q (cellLegs l) ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)
  | [] => Equiv.refl Unit
  | _ :: l => (Equiv.refl (Fin q)).prodCongr (keptStrEquiv l)

/-- **The coordinates of the base word of a word over the alphabet of the cell** as a string of legs. -/
def cellBaseStrEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    strType q (cellLegs ((AlphY).rword U)) ≃ Fine.wordTy (YB) ((CBaseY) U) :=
  (keptStrEquiv period ((AlphY).rword U)).trans (RNatCell.cellKeptEquiv Y U)

/-- **The coordinates of the opened word of a word over the alphabet of the cell** as the place `𝒪` and a string of
legs. -/
def cellOpenedEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    (shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword U)) ≃ openedIdx S (RNatCell.keptWord Y U) :=
  (pairTupEquiv S).prodCongr (keptStrEquiv period ((AlphY).rword U))


/-! ### The opened words as strings of legs -/

/-- **A palette word read on its pins**: its sides and currents with a chart. -/
def palChart (T : Word (Letter (FramedCyclicPresentation.localPalette D period))) {I : Type} [Fintype I]
    [DecidableEq I] (χ : Matrix (Fin (len T) → Fin q ⊕ Fin q) I ℂ) (iso : χᴴ * χ = 1) :
    WordChart (FramedCyclicPresentation.localPalette D period) I where
  k := len T
  side := shores T
  current := currents T
  chart := χ
  iso := iso

/-- **The chart of a juxtaposition of palette words** agrees with the juxtaposition of the charts. -/
theorem palChart_tensor_match (T T' : Word (Letter (FramedCyclicPresentation.localPalette D period)))
    {I I' I'' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] [Fintype I''] [DecidableEq I'']
    (χ : Matrix (Fin (len T) → Fin q ⊕ Fin q) I ℂ) (iso : χᴴ * χ = 1)
    (χ' : Matrix (Fin (len T') → Fin q ⊕ Fin q) I' ℂ) (iso' : χ'ᴴ * χ' = 1)
    (χ'' : Matrix (Fin (len (Word.tensor T T')) → Fin q ⊕ Fin q) I'' ℂ) (iso'' : χ''ᴴ * χ'' = 1) (e : I × I' ≃ I'')
    (hχ : ∀ w x, χ'' w (e x) = χ (fun i => w (Fin.castAdd (len T') i)) x.1 *
      χ' (fun i => w (Fin.natAdd (len T) i)) x.2) :
    ChartMatch (palChart (.tensor T T') χ'' iso'') ((palChart T χ iso).tensor (palChart T' χ' iso')) e := by
  refine ChartMatch.of_eq rfl (fun i => ?_) (fun i => ?_) (fun w x => ?_)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [palChart, WordChart.tensor, shores, flat]
    · simp [palChart, WordChart.tensor, shores, flat]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [palChart, WordChart.tensor, currents, flat]
    · simp [palChart, WordChart.tensor, currents, flat]
  · simp only [palChart, WordChart.tensor, Fin.cast_refl, Function.comp_id, Matrix.of_apply]
    exact hχ w x

/-- **The letters of the cell sit on the legs**: `W` (`false`) on `V` at the current of the leg `true`, `Wᵛ`
(`true`) on `Vᵛ` at the current of the leg `false`. -/
theorem chargeLetter_wire (b : Bool) :
    chargeLetter (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) (shoreDLetter period (wireLetter b)) =
      (false, (shoreKindCharts Y.M).legCurrent (!b)) := by
  have h := shoreCharged_wire_word Y.M (mirrorR1 Y.M) (mirrorRv Y.M) b
  cases b
  · change Word.letter (false, baseCurrent D period false 1) = Word.letter _ at h
    exact (Word.letter.inj h).symm
  · change Word.letter (false, baseCurrent D period false (period - 1)) = Word.letter _ at h
    exact (Word.letter.inj h).symm

/-- **A letter of the cell is a leg**, as a wire read on its pin. -/
theorem keptLetter_match (b : Bool) :
    ChartMatch (palChart (chargedLetterWord D period (shoreDLetter period (wireLetter b)))
        (wordPinChart (chargedLetterWord D period (shoreDLetter period (wireLetter b))))
        (wordPinChart_iso _)) ((shoreKindCharts Y.M).legWord (!b)) (Equiv.refl (Fin q)) := by
  have h := chargeLetter_wire Y b
  refine ChartMatch.of_eq rfl (fun i => ?_) (fun i => ?_) (fun w x => ?_)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · change physicalPinChart (shorePinEmbedding (chargeLetter (FramedCyclicPresentation.localPalette D period) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (shoreDLetter period (wireLetter b))).1) _ x = physicalPinChart _ w x
    rw [h]
    rfl

/-- **The word of the letters of charge `±1` of a list of letters of the cell is the string of its legs.** -/
theorem keptWord_match : ∀ l : List Bool,
    ChartMatch (palChart (keptPalWord D period (wireKept period l)) (chargedWordChart D period (wireKept period l))
        (chargedWordChart_iso _)) ((shoreKindCharts Y.M).legString (cellLegs l)) (keptStrEquiv period l)
  | [] => ChartMatch.of_eq rfl (fun i => i.elim0) (fun i => i.elim0) (fun w x => rfl)
  | b :: l => by
    have h1 := palChart_tensor_match (chargedLetterWord D period (shoreDLetter period (wireLetter b)))
      (keptPalWord D period (wireKept period l)) _ (wordPinChart_iso _) _ (chargedWordChart_iso (wireKept period l))
      (chargedWordChart D period (wireKept period (b :: l))) (chargedWordChart_iso _) (Equiv.refl _)
      (fun w x => rfl)
    exact h1.trans ((keptLetter_match Y b).tensor (keptWord_match l))

/-- **The last two slots of the cell are the place of `𝒪`**: their tuples are the tuples of `bundleSort`. -/
def cellTupEquiv : (shoreFamily Y.M).Tup bundleSort ≃ S.outer.Tup (Fine.lastTwo Y.O.sort) :=
  (pairTupEquiv S).trans (pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
    Y.lastSlotR_spec))

/-- **The coordinates of the reading at the cell** of a word over its alphabet: the place `𝒪` and the string of
legs of its base word. -/
def cellStringEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    (shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword U)) ≃
      S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U) :=
  (cellTupEquiv Y).prodCongr (cellBaseStrEquiv Y U)

/-- **The map of strings of a map of words over the alphabet of the cell**: its reading at the last two slots
(Lemma 15.17, the base change), between the strings of legs of the base words with the list `𝒪` adjoined. -/
def cellHost_stringMap {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword W)))
      ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword U))) ℂ :=
  ((CRY) g).submatrix (cellStringEquiv Y W) (cellStringEquiv Y U)

/-- The coordinates of the reading at the cell through the opened word. -/
theorem cellStringEquiv_eq (U : Detectors.Alpha.AWords (LObjY)) :
    cellStringEquiv Y U = (cellOpenedEquiv Y U).trans (RNatCell.keptIdxEquiv Y U) := rfl

/-- **The map of strings is the reading at the opened words** (`rhat`), in the coordinates of the place and the legs. -/
theorem cellHost_stringMap_eq_rhat {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    cellHost_stringMap Y g = (RNatCell.rhat Y g).submatrix (cellOpenedEquiv Y W) (cellOpenedEquiv Y U) := by
  unfold cellHost_stringMap RNatCell.rhat
  rw [Matrix.submatrix_submatrix]
  rfl

/-- The reading at the cell is the map of strings read back. -/
theorem cellRead_eq_stringMap {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    (CRY) g = (cellHost_stringMap Y g).submatrix (cellStringEquiv Y W).symm (cellStringEquiv Y U).symm := by
  unfold cellHost_stringMap
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **The decompressed transport of an actual map over the alphabet of the cell** (Lemma 15.17, the base change):
`(ι ⊗ 1) F(g) (ι^* ⊗ 1)`, on the old word, is the regular projection of the old opening after the identity of the
slots before the last two beside the map of strings `cellHost_stringMap g` on the place `𝒪` and the legs. -/
theorem cellHost_decompressed {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
    (Mx : FrobMixedCrossing S.outer.toFrob G) {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    (FrameChain.tupIota S.outer G Mx Y.O ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
        ((FrameChain.tupIota S.outer G Mx Y.O)ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      ((S.outer.regularProjectionOn Y.O.sort ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) *
        lastPairOpen Y.O.sort ((cellHost_stringMap Y g).submatrix (cellStringEquiv Y W).symm
          (cellStringEquiv Y U).symm)).submatrix
        ((CopyFrame.tupWord S.outer G Mx Y.O.sort).prodCongr (Equiv.refl _))
        ((CopyFrame.tupWord S.outer G Mx Y.O.sort).prodCongr (Equiv.refl _)) := by
  obtain ⟨Mb, -, rMb, hpo, -, e⟩ := RNatCell.exists_cellTransport_whole Y hg
  rw [← cellRead_eq_stringMap, ← hpo.eq_lastPairOpen, ← regular_cmp Mb rMb, ← e]
  have hl : FrameChain.tupIota S.outer G Mx Y.O ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ) =
      (Y.O.res.ι ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)).submatrix
        ((CopyFrame.tupWord S.outer G Mx Y.O.sort).prodCongr (Equiv.refl _)) id := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp [FrameChain.tupIota, Matrix.kroneckerMap_apply]
  have hr : (FrameChain.tupIota S.outer G Mx Y.O)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) =
      (Y.O.res.ιᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)).submatrix
        id ((CopyFrame.tupWord S.outer G Mx Y.O.sort).prodCongr (Equiv.refl _)) := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp [FrameChain.tupIota, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  rw [hl, hr, submatrix_mul_mul_submatrix]

/-- **The one-slot algebra is the list `𝒪` of the place**, as a wire read on its pins. -/
theorem oneSlot_match :
    ChartMatch (palChart (oneSlotWord D period) (oneSlotChart S) (oneSlotChart_iso S))
      ((shoreKindCharts Y.M).listChart bundleSort) (pairTupEquiv S) := by
  refine ChartMatch.of_eq rfl (fun i => ?_) (fun i => ?_) (fun w x => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · have e0 : ∀ v : Fin 1 → Fin q ⊕ Fin q, v = fun _ => v 0 := fun v => by
      funext j
      fin_cases j
      rfl
    simp only [palChart, KindCharts.listChart, Matrix.of_apply, Fin.prod_univ_two,
      MarkedRectangularOperator.orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [e0 (Prod.fst _), e0 (Prod.snd _)]
    rfl

/-- **The opened word of a word over the alphabet of the cell is the list `𝒪` beside the string of legs of its base
word.** -/
theorem opened_match (U : Detectors.Alpha.AWords (LObjY)) :
    ChartMatch (palChart (openedKeptWord D period (RNatCell.keptWord Y U)) (openedKeptChart S (RNatCell.keptWord Y U))
        (openedKeptChart_iso S _))
      (((shoreKindCharts Y.M).listChart bundleSort).tensor ((shoreKindCharts Y.M).legString (cellLegs ((AlphY).rword U))))
      (cellOpenedEquiv Y U) := by
  have h1 := palChart_tensor_match (oneSlotWord D period) (keptPalWord D period (RNatCell.keptWord Y U))
    (oneSlotChart S) (oneSlotChart_iso S) _ (chargedWordChart_iso (RNatCell.keptWord Y U))
    (openedKeptChart S (RNatCell.keptWord Y U)) (openedKeptChart_iso S _) (Equiv.refl _) (fun w x => rfl)
  exact h1.trans ((oneSlot_match Y).tensor (keptWord_match Y ((AlphY).rword U)))

/-- **The map of strings of an actual map is realisable** (Lemma 15.17: the reading of an actual map is a member
between its opened words), at the charts of the list `𝒪` and the legs. -/
theorem cellHost_stringMap_realisable {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    (shoreKindCharts Y.M).Realisable bundleSort (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W))
      (cellHost_stringMap Y g) := by
  rw [cellHost_stringMap_eq_rhat]
  exact (opened_match Y U).realisable (opened_match Y W) (RNatCell.rhat_mem Y hg)

/-- **The coordinates of the old word of the last two slots of the cell are the tuples of the place.** -/
def cellPairWordEquiv {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
    (Mx : FrobMixedCrossing S.outer.toFrob G) :
    (S.outer.toFrob.sum G Mx).word (CopyFrame.oldWord τ (Fine.lastTwo Y.O.sort)) ≃ (shoreFamily Y.M).Tup bundleSort :=
  (CopyFrame.tupWord S.outer G Mx (Fine.lastTwo Y.O.sort)).trans (cellTupEquiv Y).symm

/-- **The reading at the cell on the old word of the last two slots is the map of strings** of the place and the
legs. -/
theorem oldWordMat_cellRead {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
    (Mx : FrobMixedCrossing S.outer.toFrob G) {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    oldWordMat S.outer G Mx (Fine.lastTwo Y.O.sort) ((CRY) g) =
      (cellHost_stringMap Y g).submatrix ((cellPairWordEquiv Y G Mx).prodCongr (cellBaseStrEquiv Y W).symm)
        ((cellPairWordEquiv Y G Mx).prodCongr (cellBaseStrEquiv Y U).symm) := by
  rw [oldWordMat, cellRead_eq_stringMap, Matrix.submatrix_submatrix]
  congr 1 <;> funext p <;> simp [cellPairWordEquiv, cellStringEquiv]

/-! ### The carriers of the coarse codes -/

/-- **The carrier of a letter of the cell is its leg**: `W_1 = V` for `W`, `W_(N−1) = Vᵛ` for `Wᵛ`. -/
theorem chargedDCarrier_wire (b : Bool) :
    chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b)) = (shoreKindCharts Y.M).legCarrier (!b) :=
  (RNatCell.wireLetter_car Y b).symm.trans (by cases b <;> rfl)

/-- **The carrier of the letters of charge `±1` of a list of letters of the cell is the carrier of its string of
legs.** -/
theorem keptCarrier_eq : ∀ l : List Bool,
    (oldWordCarrier S (wireKept period l)).ofEquiv (keptStrEquiv period l) =
      (shoreKindCharts Y.M).strCarrier (cellLegs l)
  | [] => Fine.Carrier.unitC_ofEquiv_refl
  | b :: l => by
    change ((chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))).tensor
        (oldWordCarrier S (wireKept period l))).ofEquiv ((Equiv.refl (Fin q)).prodCongr (keptStrEquiv period l)) =
      ((shoreKindCharts Y.M).legCarrier (!b)).tensor ((shoreKindCharts Y.M).strCarrier (cellLegs l))
    rw [← Carrier.tensor_ofEquiv_right, keptCarrier_eq l, chargedDCarrier_wire Y b]

/-- **The carrier of the one-slot algebra is the carrier of the tuples of the place.** -/
theorem pinCarrier_ofEquiv :
    (pinCarrier S).ofEquiv (pairTupEquiv S) = Section15.tupCarrier (shoreFamily Y.M) bundleSort := by
  refine CodeFamily.Carrier.ext_pass (funext fun s => ?_)
  ext ⟨z, x⟩ ⟨x', z'⟩
  rw [CodeFamily.Carrier.ofEquiv_pass, Section15.tupCarrier_pass]
  change successiveCarrierPassage (S.outer.cross s false) (S.outer.cross s true) ((z 0, z 1), x) (x', (z' 0, z' 1)) =
    star (Opened.cablePass (fun i => S.outer.cross (bundleSort i) s) (x', z') (z, x))
  rw [successiveCarrierPassage_apply]
  simp only [Opened.cablePass, Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.mul_one, passageBlock, Matrix.mul_apply, star_sum, star_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h0 := congrFun (congrFun (S.outer.opposite s false) (x', z' 0)) (z 0, h)
  have h1 := congrFun (congrFun (S.outer.opposite s true) (h, z' 1)) (z 1, x)
  rw [Matrix.conjTranspose_apply] at h0 h1
  erw [h0, h1]
  simp only [star_star]
  exact mul_comm _ _

/-- **The carrier of the opened word of a word over the alphabet of the cell** is the carrier of the tuples of the place
beside the carrier of its string of legs. -/
theorem oldCarrier_ofEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    (oldCarrier S (RNatCell.keptWord Y U)).ofEquiv (cellOpenedEquiv Y U) =
      (Section15.tupCarrier (shoreFamily Y.M) bundleSort).tensor
        ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword U))) := by
  rw [cellOpenedEquiv, ← Fine.Carrier.ofEquiv_tensor, pinCarrier_ofEquiv, keptCarrier_eq]

/-- **The map of strings of an actual map is natural for the coarse codes** (Lemma 15.17, the old naturality): a map
of the carriers of `𝒪 ⊗ T` and `𝒪 ⊗ T'`. -/
theorem cellHost_stringMap_hom {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    CodeFamily.Carrier.Hom
      ((Section15.tupCarrier (shoreFamily Y.M) bundleSort).tensor
        ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword U))))
      ((Section15.tupCarrier (shoreFamily Y.M) bundleSort).tensor
        ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword W))))
      (cellHost_stringMap Y g) := by
  have h := (RNatCell.rhat_oldNatural Y hg).ofEquiv (cellOpenedEquiv Y U) (cellOpenedEquiv Y W)
  rw [oldCarrier_ofEquiv, oldCarrier_ofEquiv] at h
  rw [cellHost_stringMap_eq_rhat]
  exact h

/-- The tuples of the place are those of the last two slots, by the cast along `cell_lastTwo`. -/
theorem cellTupEquiv_eq : cellTupEquiv Y = Equiv.cast (congrArg (shoreFamily Y.M).Tup
    (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec).symm) := by
  ext x
  simp [cellTupEquiv, pairTupEquivAt]

open scoped RNatCell.Notation.PBY in
/-- **The carrier of the base word of a word over the alphabet of the cell is the carrier of its string of legs.** -/
theorem wordCar_ofEquiv_cellBase (U : Detectors.Alpha.AWords (LObjY)) :
    (wordCar (PBY) ((CBaseY) U)).ofEquiv (cellBaseStrEquiv Y U) =
      (shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword U)) := by
  rw [cellBaseStrEquiv, Carrier.ofEquiv_trans]
  erw [← RNatCell.oldWordCarrier_wireKept Y ((AlphY).rword U)]
  exact keptCarrier_eq Y _

open scoped RNatCell.Notation.PBY in
/-- **The map of strings of an actual map commutes with the two actions of the list `𝒪`** (Lemma 15.17: the reading
at the cell commutes with the left and right actions of the frame of the last two slots). -/
theorem cellHost_stringMap_acts {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    ActsCommute Y.M bundleSort (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W)) (cellHost_stringMap Y g) := by
  have h := actsCommute_of_cast Y.M (Fine.lastTwo Y.O.sort)
    (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)
    (wordCar (PBY) ((CBaseY) U)) (wordCar (PBY) ((CBaseY) W)) (cellBaseStrEquiv Y U) (cellBaseStrEquiv Y W)
    (wordCar_ofEquiv_cellBase Y U) (wordCar_ofEquiv_cellBase Y W) ((CRY) g)
    (fun w => cellLastRead_left Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg w)
    (fun w => cellLastRead_right Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg w)
  rw [← cellTupEquiv_eq] at h
  exact h

/-! ### Composites, faithfulness and the projection of the host -/

/-- **The map of strings takes composites of actual maps to products.** -/
theorem cellHost_stringMap_comp {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U'} {h : U' ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    cellHost_stringMap Y (g ≫ h) = cellHost_stringMap Y h * cellHost_stringMap Y g := by
  unfold cellHost_stringMap
  rw [cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv hg hh, Matrix.submatrix_mul_equiv]

/-- **The map of strings is faithful on actual maps.** -/
theorem eq_zero_of_cellHost_stringMap {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (h : cellHost_stringMap Y g = 0) : g = 0 := by
  have hR : (CRY) g = 0 := by
    rw [cellRead_eq_stringMap, h]
    rfl
  obtain ⟨Mb, -, -, hpo, -, e⟩ := RNatCell.exists_cellTransport_whole Y hg
  have hMb : Mb = 0 := by
    rw [hpo.eq_lastPairOpen, hR]
    exact (PairOpened.zero (Ya := Fine.wordTy (YB) ((CBaseY) U)) (Yb := Fine.wordTy (YB) ((CBaseY) W))
      (F := S.outer) Y.O.sort).eq_lastPairOpen.symm
  have h0 : (CTY) g = (CTY) (0 : U ⟶ W) := by
    rw [e, hMb, show (0 : U ⟶ W) = (0 : ℂ) • (0 : U ⟶ W) from (zero_smul ℂ _).symm,
      RNatCell.cellTransport_smul, zero_smul]
    simp [FrameBank.cmp]
  exact cellTransport_injective Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h0

/-- **The projection of the host** (Lemma 15.43, rule (L4)): the map of strings of the projection of the uncut host is
a realisable idempotent commuting with the two actions. -/
theorem cellHost_stringMap_e :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword (HostY).obj)) (cellLegs ((AlphY).rword (HostY).obj))
      (cellHost_stringMap Y (RNatCell.CellWordCode.eOf (RNatCell.wholeHostCode Y))) none :=
  AnchoredStringMap.idem _ (cellHost_stringMap_realisable Y (RNatCell.wholeHostCode Y).he)
    (by rw [← cellHost_stringMap_comp Y (RNatCell.wholeHostCode Y).he (RNatCell.wholeHostCode Y).he,
      RNatCell.CellWordCode.eOf, (RNatCell.wholeHostCode Y).e_idem])
    (cellHost_stringMap_acts Y (RNatCell.wholeHostCode Y).he)

/-! ### The anchors of the product and the unit -/

/-- **The insertion `𝒪 → 𝒪 ⊗ ∅`** at the empty word of the cell (`emptyIns`). -/
abbrev cellUnitIns : Matrix ((shoreFamily Y.M).Tup bundleSort ×
    strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    ((shoreFamily Y.M).Tup bundleSort) ℂ :=
  emptyIns (M := Y.M) (sort := bundleSort) (q := q)

/-- The insertion commutes with the left actions. -/
theorem cellUnitIns_left (η : (shoreFamily Y.M).Tup bundleSort → ℂ) :
    cellUnitIns Y * listLeft (shoreFamily Y.M) bundleSort η =
      adjLeft (Y := strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
        (shoreFamily Y.M) bundleSort η * cellUnitIns Y :=
  emptyIns_listLeft (M := Y.M) (sort := bundleSort) η

/-- The insertion commutes with the right actions. -/
theorem cellUnitIns_right (η : (shoreFamily Y.M).Tup bundleSort → ℂ) :
    cellUnitIns Y * listRight (shoreFamily Y.M) bundleSort η =
      adjRight (shoreFamily Y.M) bundleSort
        ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))) η *
        cellUnitIns Y :=
  nilIns_listRight (K := shoreKindCharts Y.M) (sort := bundleSort) η

/-- A map vanishing after the insertion vanishes. -/
theorem eq_zero_of_mul_cellUnitIns {Z : Type} [Fintype Z] [DecidableEq Z]
    {A : Matrix Z ((shoreFamily Y.M).Tup bundleSort ×
      strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))) ℂ}
    (h : A * cellUnitIns Y = 0) : A = 0 := by
  have e := congrArg (· * (cellUnitIns Y)ᴴ) h
  simp only [Matrix.zero_mul, Matrix.mul_assoc] at e
  rwa [emptyIns_mul_adjoint (M := Y.M) (sort := bundleSort), Matrix.mul_one] at e

/-- **An actual vector of a word anchors every actual map out of the word that it does not kill** (Lemma 15.43, rule
(L5)): the anchor `g₀ = (map of strings of h) ∘ (𝒪 → 𝒪 ⊗ ∅)`, with `f g₀ = (map of strings of h ≫ g) ∘ (𝒪 → 𝒪 ⊗ ∅)`
(`cellHost_anchor_image`). -/
theorem cellHost_anchored {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {h : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (hh : h.hom ∈ (EActY).actual) (hne : h ≫ g ≠ 0) :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W)) (cellHost_stringMap Y g)
      (some (cellHost_stringMap Y h * cellUnitIns Y)) := by
  refine AnchoredStringMap.anchored _ _ (cellHost_stringMap_realisable Y hg) (cellHost_stringMap_acts Y hg)
    (fun η => ?_) (fun η => ?_) ?_
  · rw [Matrix.mul_assoc, cellUnitIns_left, ← Matrix.mul_assoc, ((cellHost_stringMap_acts Y hh) η).1,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, cellUnitIns_right, ← Matrix.mul_assoc, ((cellHost_stringMap_acts Y hh) η).2,
      Matrix.mul_assoc]
  · intro h0
    rw [← Matrix.mul_assoc, ← cellHost_stringMap_comp Y hh hg] at h0
    exact hne (eq_zero_of_cellHost_stringMap Y ((EActY).comp_mem hh hg) (eq_zero_of_mul_cellUnitIns Y h0))

/-- **The image of the anchor**: `f g₀` is the map of strings of `h ≫ g` after the insertion. -/
theorem cellHost_anchor_image {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {h : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (hh : h.hom ∈ (EActY).actual) :
    cellHost_stringMap Y g * (cellHost_stringMap Y h * cellUnitIns Y) =
      cellHost_stringMap Y (h ≫ g) * cellUnitIns Y := by
  rw [← Matrix.mul_assoc, cellHost_stringMap_comp Y hh hg]

/-- **The projection of the uncut host, the identity, is not zero.** -/
theorem hostProj_ne_zero : RNatCell.CellWordCode.eOf (RNatCell.wholeHostCode Y) ≠ 0 := by
  have h := RNatCell.host_lact_one_ne_zero Y
  simp only [Pair.lact, id_whiskerRight, Category.id_comp, Iso.inv_hom_id] at h
  exact h

/-- **The unscaled unit of the host is not zero.** -/
theorem cellHostUnit_ne_zero : RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ≠ 0 := by
  intro h0
  have h := (RNatCell.wholeHostCode Y).unit_mul
  change (λ_ _).inv ≫ (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ⊗ₘ _) ≫ _ = _ at h
  rw [h0] at h
  simp only [MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero] at h
  exact hostProj_ne_zero Y h.symm

/-- **The unit of the host is anchored by the insertion** `𝒪 → 𝒪 ⊗ ∅` (Lemma 15.43, rule (L5)): `g₀ = cellUnitIns`,
and `f g₀` is the map of strings of the unit after the insertion. -/
theorem cellHost_stringMap_u :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))
      (cellLegs ((AlphY).rword (HostY).obj))
      (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) (some (cellUnitIns Y)) := by
  refine AnchoredStringMap.anchored _ _ (cellHost_stringMap_realisable Y (RNatCell.wholeHostCode Y).hu)
    (cellHost_stringMap_acts Y (RNatCell.wholeHostCode Y).hu) (cellUnitIns_left Y) (cellUnitIns_right Y) ?_
  intro h0
  exact cellHostUnit_ne_zero Y (eq_zero_of_cellHost_stringMap Y (RNatCell.wholeHostCode Y).hu
    (eq_zero_of_mul_cellUnitIns Y h0))

/-- **The anchor of the product of the host**: the unit beside the unit, `u ≫ λ⁻¹ ≫ (u ▷ H) : 𝟙 → H ⊗ H`. -/
abbrev hostUnitPair : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj ⊗ (HostY).obj :=
  RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ≫ (λ_ _).inv ≫
    (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ▷ (HostY).obj)

/-- The anchor of the product is actual. -/
theorem hostUnitPair_actual : (hostUnitPair Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (RNatCell.wholeHostCode Y).hu ((EActY).comp_mem (Chains.actual_leftUnitorInv (EActY) _)
    ((EActY).whiskerRight_mem _ (RNatCell.wholeHostCode Y).hu))

/-- **The product carries its anchor to the unit**: `(u ≫ λ⁻¹ ≫ (u ▷ H)) ≫ m = u`. -/
theorem hostUnitPair_mul :
    hostUnitPair Y ≫ RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y) =
      RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) := by
  have h := (RNatCell.wholeHostCode Y).unit_mul
  change (λ_ _).inv ≫ (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ⊗ₘ 𝟙 _) ≫
    RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y) = 𝟙 _ at h
  rw [tensorHom_id] at h
  simp only [hostUnitPair, Category.assoc]
  rw [h, Category.comp_id]

/-- **The product of the host is anchored by the unit beside the unit** (Lemma 15.43, rule (L5)):
`g₀ = (map of strings of u ≫ λ⁻¹ ≫ (u ▷ H)) ∘ (𝒪 → 𝒪 ⊗ ∅)`, and `f g₀` is the map of strings of the unit after the
insertion (`cellHost_mu_anchor_image`). -/
theorem cellHost_stringMap_mu :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (cellLegs ((AlphY).rword (HostY).obj))
      (cellHost_stringMap Y (RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y)))
      (some (cellHost_stringMap Y (hostUnitPair Y) * cellUnitIns Y)) :=
  cellHost_anchored Y (RNatCell.wholeHostCode Y).hmu (hostUnitPair_actual Y)
    (by rw [hostUnitPair_mul]; exact cellHostUnit_ne_zero Y)

/-- **The image of the anchor of the product** is the map of strings of the unit after the insertion. -/
theorem cellHost_mu_anchor_image :
    cellHost_stringMap Y (RNatCell.CellWordCode.muOf (RNatCell.wholeHostCode Y)) *
        (cellHost_stringMap Y (hostUnitPair Y) * cellUnitIns Y) =
      cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y := by
  rw [cellHost_anchor_image Y (RNatCell.wholeHostCode Y).hmu (hostUnitPair_actual Y), hostUnitPair_mul]

end SymPlGH.Paper.Section15Steps
