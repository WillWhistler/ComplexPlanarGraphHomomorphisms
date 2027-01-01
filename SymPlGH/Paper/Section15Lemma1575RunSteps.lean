module

public import SymPlGH.Paper.Section15Lemma1575AssemblyChain
public import SymPlGH.Paper.Section15Lemma1575ReadingAssembly
public import SymPlGH.Paper.Section15PiecesChartReadingRuns

/-!
# Lemma 15.75 (T2): the setting at every cut of a run, and the transport letter by letter

For a string `T₁` of pieces running from a minimal realisable central projection `k₀` and cuts `e ≤ k₀`, `ẽ` with
`e T₁ = T₁ ẽ ≠ 0` (the setting of (T2)), the cuts reached letter by letter (Lemma 15.74 (T1)) give the setting of (T2)
again at every cut of the run, for every substring starting there:

* `runString_end_append`, `runString_runs_split`, `runString_reach_split`, `runString_reach_append`,
  `runString_reach_cut`: strings in an algebra of cuts, split and joined;
* `t2Setting_of_reach`: the setting of (T2) from a cut `e ≤ k₀` reaching `ẽ` along a run from `k₀`;
* `stringReach_of_t2Setting`: conversely, in the setting of (T2) the cut `e` reaches `ẽ` letter by letter;
* `t2Setting_append_split`, `t2Setting_append_join`, `t2Setting_cons_split`: the setting of (T2) along `T₁ T′` is the
  setting along `T₁` up to a cut `c` and along `T′` from `c`;
* `transportReading_of_step`: the inverse of the transport through one letter is a reading of the calculi;
* `CalcReading.refl`, `CalcReading.trans`: the identity reading and the composite of two readings;
* `t2Setting_letter_induction`, `t2Setting_reading_induction`, `t2Setting_coords_induction`: induction over the
  letters of a string, carrying the cut reached and the composite of the readings through the letters.

Paper: Lemma 15.75 (T2), (T2e); Lemma 15.74 (T1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Strings in an algebra of cuts, split and joined -/

section Strings

variable {Z Y : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Y] (A : CutAlgebra Z Y)

/-- The projection reached at the end of `L₁ L₂` from `k₀` is the one reached along `L₂` from the end of `L₁`. -/
theorem runString_end_append : ∀ (k₀ : Z) (L₁ L₂ : List (Y × Z)),
    CutAlgebra.stringEnd k₀ (L₁ ++ L₂) = CutAlgebra.stringEnd (CutAlgebra.stringEnd k₀ L₁) L₂
  | _, [], _ => rfl
  | _, (_, k₁) :: L₁, L₂ => runString_end_append k₁ L₁ L₂

/-- A run of `L₁ L₂` from `k₀` is a run of `L₁` from `k₀` and a run of `L₂` from the end of `L₁`. -/
theorem runString_runs_split {MinR : Z → Prop} : ∀ (k₀ : Z) (L₁ L₂ : List (Y × Z)),
    A.StringRuns MinR k₀ (L₁ ++ L₂) →
      A.StringRuns MinR k₀ L₁ ∧ A.StringRuns MinR (CutAlgebra.stringEnd k₀ L₁) L₂
  | _, [], _, h => ⟨trivial, h⟩
  | _, (_, k₁) :: L₁, L₂, ⟨heq, hne, hk₁, h⟩ =>
    ⟨⟨heq, hne, hk₁, (runString_runs_split k₁ L₁ L₂ h).1⟩, (runString_runs_split k₁ L₁ L₂ h).2⟩

/-- A cut reaching a cut along `L₁ L₂` reaches a cut `c` along `L₁`, from which it reaches the last one along `L₂`. -/
theorem runString_reach_split {Cc : Z → Prop} : ∀ (e f : Z) (L₁ L₂ : List (Y × Z)),
    A.StringReach Cc e (L₁ ++ L₂) f → ∃ c, A.StringReach Cc e L₁ c ∧ A.StringReach Cc c L₂ f
  | e, _, [], _, h => ⟨e, rfl, h⟩
  | _, f, (_, _) :: L₁, L₂, ⟨e₁, he₁, heq, hne, h⟩ => by
    obtain ⟨c, h1, h2⟩ := runString_reach_split e₁ f L₁ L₂ h
    exact ⟨c, ⟨e₁, he₁, heq, hne, h1⟩, h2⟩

/-- Reaching `c` along `L₁` and then `f` along `L₂` is reaching `f` along `L₁ L₂`. -/
theorem runString_reach_append {Cc : Z → Prop} : ∀ (e c f : Z) (L₁ L₂ : List (Y × Z)),
    A.StringReach Cc e L₁ c → A.StringReach Cc c L₂ f → A.StringReach Cc e (L₁ ++ L₂) f
  | _, _, _, [], _, h1, h2 => by
    change _ = _ at h1
    subst h1
    exact h2
  | _, c, f, (_, _) :: L₁, L₂, ⟨e₁, he₁, heq, hne, h1⟩, h2 =>
    ⟨e₁, he₁, heq, hne, runString_reach_append e₁ c f L₁ L₂ h1 h2⟩

/-- A cut under `k₀` reaching a cut along a string reaches a cut under the projection reached at the end. -/
theorem runString_reach_cut {Cc : Z → Prop} : ∀ (k₀ e f : Z) (L : List (Y × Z)),
    A.IsCCut Cc k₀ e → A.StringReach Cc e L f → A.IsCCut Cc (CutAlgebra.stringEnd k₀ L) f
  | _, _, _, [], he, h => by
    change _ = _ at h
    subst h
    exact he
  | _, _, f, (_, k₁) :: L, _, ⟨e₁, he₁, _, _, h⟩ => runString_reach_cut k₁ e₁ f L he₁ h

end Strings

/-! ### The identity and the composite of readings of calculi -/

section Readings

universe u

variable {F : MatFrame.{u}}

/-- **The identity reading** of a calculus with a nonzero trace of its cut in itself. -/
def CalcReading.refl (K : CutCalc F) (h : K.cutTrace ≠ 0) : CalcReading K K where
  τ X X' := LinearMap.id
  maps f hf := hf
  inj f _ h := h
  comp f g _ _ := rfl
  id X := rfl
  adj f _ := rfl
  prod f g _ _ := rfl
  cross X Y := rfl
  cutTrace_ne := h
  trace f _ := rfl

/-- **The composite of two readings**: a reading `τ₁` of `K′` in `K` after a reading `τ₂` of `K″` in `K′` is a
reading `τ₁ ∘ τ₂` of `K″` in `K`. -/
def CalcReading.trans {K K' K'' : CutCalc F} (τ₁ : CalcReading K K') (τ₂ : CalcReading K' K'') :
    CalcReading K K'' where
  τ X X' := τ₁.τ X X' ∘ₗ τ₂.τ X X'
  maps f hf := τ₁.maps _ (τ₂.maps f hf)
  inj f hf h0 := τ₂.inj f hf (τ₁.inj _ (τ₂.maps f hf) h0)
  comp f g hf hg := by
    simp only [LinearMap.comp_apply]
    rw [τ₂.comp f g hf hg, τ₁.comp _ _ (τ₂.maps f hf) (τ₂.maps g hg)]
  id X := by simp only [LinearMap.comp_apply]; rw [τ₂.id, τ₁.id]
  adj f hf := by simp only [LinearMap.comp_apply]; rw [τ₂.adj f hf, τ₁.adj _ (τ₂.maps f hf)]
  prod f g hf hg := by
    simp only [LinearMap.comp_apply]
    rw [τ₂.prod f g hf hg, τ₁.prod _ _ (τ₂.maps f hf) (τ₂.maps g hg)]
  cross X Y := by simp only [LinearMap.comp_apply]; rw [τ₂.cross, τ₁.cross]
  cutTrace_ne := τ₂.cutTrace_ne
  trace f hf := by
    simp only [LinearMap.comp_apply]
    have h2 := τ₂.trace f hf
    have h1 := τ₁.trace _ (τ₂.maps f hf)
    apply mul_left_cancel₀ τ₁.cutTrace_ne
    calc K'.cutTrace * (K.cutTrace * Matrix.trace f) = K.cutTrace * (K'.cutTrace * Matrix.trace f) := by ring
      _ = K.cutTrace * (K''.cutTrace * Matrix.trace (τ₂.τ _ _ f)) := by rw [h2]
      _ = K''.cutTrace * (K.cutTrace * Matrix.trace (τ₂.τ _ _ f)) := by ring
      _ = K''.cutTrace * (K'.cutTrace * Matrix.trace (τ₁.τ _ _ (τ₂.τ _ _ f))) := by rw [h1]
      _ = K'.cutTrace * (K''.cutTrace * Matrix.trace (τ₁.τ _ _ (τ₂.τ _ _ f))) := by ring

/-- The composite reading is applied letter after letter: `(τ₁ ∘ τ₂)(f) = τ₁(τ₂ f)`. -/
theorem CalcReading.trans_apply {K K' K'' : CutCalc F} (τ₁ : CalcReading K K') (τ₂ : CalcReading K' K'') {X X' : F.Obj}
    (f : Matrix (F.L X') (F.L X) ℂ) : (τ₁.trans τ₂).τ X X' f = τ₁.τ X X' (τ₂.τ X X' f) := rfl

/-- Coordinates carried along a composite reading are carried along each in turn: `ω ∘ (τ₁ ∘ τ₂) = (ω ∘ τ₁) ∘ τ₂`. -/
theorem CutSignedCoords.carried_trans_omega {K K' K'' : CutCalc F} (ω : CutSignedCoords K) (τ₁ : CalcReading K K')
    (τ₂ : CalcReading K' K'') {X X' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) :
    (ω.carried (τ₁.trans τ₂)).ω X X' f = ((ω.carried τ₁).carried τ₂).ω X X' f := rfl

/-- The coordinates carried along the identity reading are the coordinates themselves. -/
theorem CutSignedCoords.carried_refl_omega {K : CutCalc F} (ω : CutSignedCoords K) (h : K.cutTrace ≠ 0)
    {X X' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) : (ω.carried (CalcReading.refl K h)).ω X X' f = ω.ω X X' f := rfl

end Readings

/-! ### The setting of (T2) at every cut of a run -/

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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cut" => printedCuts M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => IsCProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **A minimal realisable projection with a nonzero cut of a piece lies below its left end projection.** -/
theorem minimalRealisable_le_leftEnd_of_run (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ) (hk₀ : MinR k₀)
    (hk₁ : MinR k₁)
    (hrun : leftCut M xfer roots conj keep positive d lxfer hpc R k₀ (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x))
    (hne : rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x) ≠ 0) :
    regAlgProd (frobRegAlg R) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₀ := by
  refine minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper R
    (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
    (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₀ ?_
  rw [hrun]; exact hne

/-- **The setting of (T2) from a cut reaching a cut along a run** (Lemma 15.74 (T1)): with (15.leftright) from either
end at every piece, the closures of the pieces with one `d ≠ 0` and the charts of the cut pieces onto their algebras,
a string running from a minimal realisable `k₀` and a cut `e ≤ k₀` reaching `ẽ` along it letter by letter, `e` and
`ẽ` are cuts of the setting of (T2) along the string: `ẽ` is a cut below the projection reached and
`e T₁ = T₁ ẽ ≠ 0`. -/
theorem t2Setting_of_reach (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hclose : ∃ dd : ℂ, dd ≠ 0 ∧ ∀ x : Cs.X pieceSort,
      SymPlGH.Evaluation.Odd.Codes.ptrR (GG x) =
          dd • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) ∧
        SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
            GG x * (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
          dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (hk₀ : MinR k₀)
    (hL : (Cut).StringRuns MinR k₀ (L.map fun p => (GG p.1, p.2))) (he : NCU O k₀ e)
    (hr : (Cut).StringReach (CP O) e (L.map fun p => (GG p.1, p.2)) f) :
    TSe O L k₀ e f := by
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  obtain ⟨dd, hdd, hcl⟩ := hclose
  have hf := (hcut _ f).1 (runString_reach_cut (Cut) k₀ e f _ ((hcut k₀ e).2 he) hr)
  refine ⟨hleft, hright, ⟨dd, hdd, hcl⟩, honto, hk₀, hL, he, hf, ?_, ?_⟩
  · exact pieceString_cut_of_reach M xfer roots conj keep positive d lxfer hpc R O L he.1.1 hr
  · exact pieceString_rightCut_ne_zero M xfer roots conj keep positive d lxfer hpc hper R O hdd
      (fun x => (hcl x).1) (minimalRealisable_le_leftEnd_of_run M xfer roots conj keep positive d lxfer hpc hper R)
      L k₀ e f hk₀ hL he hr

/-- **In the setting of (T2) the cut `e` reaches `ẽ` letter by letter** (Lemma 15.74 (T1)). -/
theorem stringReach_of_t2Setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f) :
    (Cut).StringReach (CP O) e (L.map fun p => (GG p.1, p.2)) f := by
  obtain ⟨hleft, hright, ⟨dd, hdd, hcl⟩, -, hk₀, hL, he, hf, heq, hne⟩ := h
  exact stringReach_of_cut_eq M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hdd
    (fun x => (hcl x).1) L hk₀ hL he hf heq hne

/-- **The setting of (T2) along `T₁ T′` splits at the cut reached after `T₁`**: there is a cut `c` with the setting of
(T2) along `T₁` from `e` to `c` (from `k₀`) and along `T′` from `c` to `ẽ` (from the projection reached after `T₁`). -/
theorem t2Setting_append_split (O : OuterOpening (shoreFamily M)) (L₁ L₂ : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : TSe O (L₁ ++ L₂) k₀ e f) :
    ∃ c, TSe O L₁ k₀ e c ∧ TSe O L₂ (CutAlgebra.stringEnd k₀ (L₁.map fun p => (GG p.1, p.2))) c f := by
  have hr := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O _ h
  obtain ⟨hleft, hright, hclose, honto, hk₀, hL, he, -, -, -⟩ := h
  rw [List.map_append] at hr hL
  obtain ⟨c, hr₁, hr₂⟩ := runString_reach_split (Cut) e f _ _ hr
  obtain ⟨hL₁, hL₂⟩ := runString_runs_split (Cut) k₀ _ _ hL
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have hc := (hcut _ c).1 (runString_reach_cut (Cut) k₀ e c _ ((hcut k₀ e).2 he) hr₁)
  exact ⟨c, t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hclose honto L₁ hk₀
      hL₁ he hr₁,
    t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hclose honto L₂
      (chart_string_runs_end hk₀ hL₁) hL₂ hc hr₂⟩

/-- **The settings of (T2) along `T₁` up to `c` and along `T′` from `c` give the setting along `T₁ T′`.** -/
theorem t2Setting_append_join (O : OuterOpening (shoreFamily M)) (L₁ L₂ : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e c f : Fin k → ℂ} (h₁ : TSe O L₁ k₀ e c)
    (h₂ : TSe O L₂ (CutAlgebra.stringEnd k₀ (L₁.map fun p => (GG p.1, p.2))) c f) :
    TSe O (L₁ ++ L₂) k₀ e f := by
  have hr₁ := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O _ h₁
  have hr₂ := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O _ h₂
  obtain ⟨hleft, hright, hclose, honto, hk₀, hL₁, he, -, -, -⟩ := h₁
  have hL₂ := h₂.2.2.2.2.2.1
  have hr := runString_reach_append (Cut) e c f _ _ hr₁ hr₂
  have hL := chart_string_runs_append hL₁ hL₂
  rw [← List.map_append] at hr hL
  exact t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hclose honto _ hk₀ hL he hr

/-- **The setting of (T2) through the first letter**: along a string `x T′` from `k₀`, there is a cut `e₁` with the
setting of (T2) along the one letter `x` from `e` to `e₁` and along `T′` from `e₁` (from the projection `k₁` reached
after `x`) to `ẽ`. -/
theorem t2Setting_cons_split (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (k₁ : Fin k → ℂ)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O ((x, k₁) :: L) k₀ e f) :
    ∃ e₁, TSe O [(x, k₁)] k₀ e e₁ ∧ TSe O L k₁ e₁ f :=
  t2Setting_append_split M xfer roots conj keep positive d lxfer hpc hper R O [(x, k₁)] L h

/-- **The setting of (T2) at every cut of a run, for every substring starting there**: along `T₀ T₁ T′` from `k₀`,
there are cuts `c` and `c′` with the setting of (T2) along `T₁` from `c` to `c′`, from the projection reached after
`T₀`. -/
theorem t2Setting_of_run_substring (O : OuterOpening (shoreFamily M))
    (L₀ L₁ L₂ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O (L₀ ++ L₁ ++ L₂) k₀ e f) :
    ∃ c c', TSe O L₀ k₀ e c ∧ TSe O L₁ (CutAlgebra.stringEnd k₀ (L₀.map fun p => (GG p.1, p.2))) c c' ∧
      TSe O L₂ (CutAlgebra.stringEnd k₀ ((L₀ ++ L₁).map fun p => (GG p.1, p.2))) c' f := by
  obtain ⟨c', h01, h2⟩ := t2Setting_append_split M xfer roots conj keep positive d lxfer hpc hper R O _ _ h
  obtain ⟨c, h0, h1⟩ := t2Setting_append_split M xfer roots conj keep positive d lxfer hpc hper R O _ _ h01
  exact ⟨c, c', h0, h1, h2⟩

/-! ### The transport through one letter -/

/-- **The inverse of the transport through one letter is a reading of the calculi** (Lemma 15.75 (T2b), (T2e)), at
a step of a run: from the setting of (T2) along one letter `x` from a cut `c` to the cut `c₁` reached, with the
transport through every piece, the counting, and the product, passage and single-bundle laws of the letter. -/
theorem transportReading_of_step (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {k₀ k₁ c c₁ : Fin k → ℂ}
    (h : TSe O [(x, k₁)] k₀ c c₁)
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hprod : StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (hcross : StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (hsingle : SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁) :
    ∃ τ : CalcReading (CL c) (CL c₁),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ ∧
      ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' c₁ * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' c * g :=
  transportReading_of_inputs M xfer roots conj keep positive d lxfer hpc hper R O [(x, k₁)] h hone hsurj hprod hcross
    hsingle

/-! ### Induction over the letters of a string -/

/-- **Induction over the letters of a string in the setting of (T2)**: a property `P pre kk c` of the letters `pre`
already read, the projection `kk` and the cut `c` reached, kept by every letter step with the setting of (T2) along
the one letter, holds after the whole string. -/
theorem t2Setting_letter_induction (O : OuterOpening (shoreFamily M))
    (P : List (Cs.X pieceSort × (Fin k → ℂ)) → (Fin k → ℂ) → (Fin k → ℂ) → Prop)
    (step : ∀ (pre : List (Cs.X pieceSort × (Fin k → ℂ))) (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ),
      TSe O [(x, k₁)] kk c c₁ → P pre kk c → P (pre ++ [(x, k₁)]) k₁ c₁) :
    ∀ (L pre : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f → P pre kk c →
      P (pre ++ L) (CutAlgebra.stringEnd kk (L.map fun p => (GG p.1, p.2))) f
  | [], pre, kk, c, f, h, hP => by
    have hr := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O [] h
    change c = f at hr
    subst hr
    rw [List.append_nil]
    exact hP
  | (x, k₁) :: L, pre, kk, c, f, h, hP => by
    obtain ⟨c₁, h1, h2⟩ := t2Setting_cons_split M xfer roots conj keep positive d lxfer hpc hper R O x k₁ L h
    have := t2Setting_letter_induction O P step L (pre ++ [(x, k₁)]) k₁ c₁ f h2 (step pre x k₁ kk c c₁ h1 hP)
    rw [show pre ++ (x, k₁) :: L = pre ++ [(x, k₁)] ++ L by simp]
    exact this

/-- **Induction over the letters of a string, carrying the composite reading** (Lemma 15.75 (T2e), letter by letter):
fix the cut `e` at the start. A property `P pre kk c σ` of the letters `pre` read, the projection `kk` and the cut `c`
reached and a reading `σ` of the calculus at `c` in that at `e`, kept by every letter step `x` from `c` to `c₁` for
every reading `τ` of the calculus at `c₁` in that at `c` inverse to the transport through `x` (on the maps of the
lifts and on the words, keeping the lifted maps), with `σ` replaced by the composite `σ ∘ τ`, holds after the whole
string for some reading at the cut reached. The transport through each letter comes from the transport through every
piece, the counting, and the product, passage and single-bundle laws at every one-letter setting. -/
theorem t2Setting_reading_induction (O : OuterOpening (shoreFamily M))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hlaws : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (e : Fin k → ℂ)
    (P : List (Cs.X pieceSort × (Fin k → ℂ)) → (Fin k → ℂ) → (c : Fin k → ℂ) → CalcReading (CL e) (CL c) → Prop)
    (step : ∀ (pre : List (Cs.X pieceSort × (Fin k → ℂ))) (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ)
      (σ : CalcReading (CL e) (CL c)) (τ : CalcReading (CL c) (CL c₁)),
      TSe O [(x, k₁)] kk c c₁ →
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      (∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' c₁ * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' c * g) →
      P pre kk c σ → P (pre ++ [(x, k₁)]) k₁ c₁ (σ.trans τ)) :
    ∀ (L pre : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ) (σ : CalcReading (CL e) (CL c)),
      TSe O L kk c f → P pre kk c σ →
      ∃ ρ : CalcReading (CL e) (CL f), P (pre ++ L) (CutAlgebra.stringEnd kk (L.map fun p => (GG p.1, p.2))) f ρ
  | [], pre, kk, c, f, σ, h, hP => by
    have hr := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O [] h
    change c = f at hr
    subst hr
    rw [List.append_nil]
    exact ⟨σ, hP⟩
  | (x, k₁) :: L, pre, kk, c, f, σ, h, hP => by
    obtain ⟨c₁, h1, h2⟩ := t2Setting_cons_split M xfer roots conj keep positive d lxfer hpc hper R O x k₁ L h
    obtain ⟨hprod, hcross, hsingle⟩ := hlaws x k₁ kk c c₁ h1
    obtain ⟨τ, hinv, hinvW, hlift⟩ := transportReading_of_step M xfer roots conj keep positive d lxfer hpc hper R O x h1
      hone hsurj hprod hcross hsingle
    obtain ⟨ρ, hρ⟩ := t2Setting_reading_induction O hone hsurj hlaws e P step L (pre ++ [(x, k₁)]) k₁ c₁ f
      (σ.trans τ) h2 (step pre x k₁ kk c c₁ σ τ h1 hinv hinvW hlift hP)
    rw [show pre ++ (x, k₁) :: L = pre ++ [(x, k₁)] ++ L by simp]
    exact ⟨ρ, hρ⟩

/-- **Induction over the letters of a string from the start of the setting of (T2), carrying the coordinates**: for
the setting of (T2) along a string from `k₀`, from `e` to `ẽ`, and signed coordinates `ω` at `e`, a property
`P pre kk c σ` holding at the start for the identity reading and kept by every letter step (as in
`t2Setting_reading_induction`) holds at the end for some reading `ρ` of the calculus at `ẽ` in that at `e`; the
carried coordinates `ω ∘ ρ` are signed coordinates at `ẽ`. -/
theorem t2Setting_coords_induction (O : OuterOpening (shoreFamily M))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hlaws : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (ω : CutSignedCoords (CL e))
    (P : List (Cs.X pieceSort × (Fin k → ℂ)) → (Fin k → ℂ) → (c : Fin k → ℂ) → CalcReading (CL e) (CL c) → Prop)
    (start : P [] k₀ e (CalcReading.refl (CL e) ω.cutTrace_ne))
    (step : ∀ (pre : List (Cs.X pieceSort × (Fin k → ℂ))) (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ)
      (σ : CalcReading (CL e) (CL c)) (τ : CalcReading (CL c) (CL c₁)),
      TSe O [(x, k₁)] kk c c₁ →
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      (∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' c₁ * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' c * g) →
      P pre kk c σ → P (pre ++ [(x, k₁)]) k₁ c₁ (σ.trans τ)) :
    ∃ ρ : CalcReading (CL e) (CL f),
      P L (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) f ρ ∧
      ∀ U U' (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        (ω.carried ρ).ω U U' g = ω.ω U U' (ρ.τ U U' g) := by
  obtain ⟨ρ, hρ⟩ := t2Setting_reading_induction M xfer roots conj keep positive d lxfer hpc hper R O hone hsurj hlaws e P
    step L [] k₀ e f _ h start
  rw [List.nil_append] at hρ
  exact ⟨ρ, hρ, fun U U' g => rfl⟩

end SymPlGH.Paper.Section15Steps
