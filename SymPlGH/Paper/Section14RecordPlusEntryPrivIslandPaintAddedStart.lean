module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodCross
public import SymPlGH.Paper.Section14RecordPlusEntryLegNames

/-!
# Corresponding starts of the readers and of the legs read backwards (Section 14.10,
Lemmas 14.46 and 14.47; proof of Lemma 14.23)

A letter of the second filling is a corresponding start of a letter of the first filling (`addedStartCorr`) when it
is a corresponding start of its readers (`readerStartCorr`) and, if the letter is the letter of the leg read
backwards of the rank of an added private variable that is read, a reader of that variable. Then every corresponding
start of a reader inside a hole is a reader of its private copy (`addedStartCorr_hhole`), every corresponding start of
the leg of the rank of an added variable is a reader of it (`addedStartCorr_end`, the last clause of the ends of the
added chains of `addedChains_ctx`), and every letter of the second filling is a corresponding start of a letter
reading no variable and not the leg of such a rank (`addedStartCorr_of_free`). At a hole holding a fixed tensor the
corresponding starts of the legs come from the private copies of the readers and from the selections of the added
variables at the output legs (`hsegS_fixed_added`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **The letter of a leg read backwards is a letter `0`.** -/
theorem bwdLegLetter_snd {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (k : ℕ) :
    (Record.bwdLegLetter Cat K r k).2 = 0 := by
  unfold Record.bwdLegLetter
  cases (Record.bwdLegs Cat K r)[k]? <;> rfl

section Start

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The corresponding starts of the readers and of the legs read backwards**: every variable read at the first
letter has its private copy read at the second, and if the first letter is the leg `bwd (rk j)` of an added private
variable `j` that is read, the second letter reads `j`. -/
def addedStartCorr (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ) (x z : ℕ × ℕ) : Prop :=
  readerStartCorr K srcs x z ∧ ∀ j, srcs[j]? = some none → (∃ z', (z', j) ∈ varLetters K.fillR 0 0) →
    x = bwd (rk j) → (z, j) ∈ varLetters K.fillR 0 0

variable (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ)

/-- **Every corresponding start of the leg of the rank of an added variable that is read is a reader of it**
(the last clause of the ends of the added chains). -/
theorem addedStartCorr_end : ∀ j, (∃ x, (x, j) ∈ varLetters K.fillR 0 0) → srcs[j]? = some none →
    ∀ z', addedStartCorr K srcs bwd rk (bwd (rk j)) z' → (z', j) ∈ varLetters K.fillR 0 0 :=
  fun j hx hj _ hz => hz.2 j hj hx rfl

/-- **Every corresponding start of a reader is a reader of its private copy.** -/
theorem addedStartCorr_reader {x₀ : ℕ × ℕ} {v : ℕ} (hv : (x₀, v) ∈ varLetters K.fillL 0 0) :
    ∀ u', addedStartCorr K srcs bwd rk x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0 :=
  fun _ hu => hu.1 v hv

/-- **Every letter of the second filling is a corresponding start of a letter reading no variable and not the leg of
the rank of an added variable that is read.** -/
theorem addedStartCorr_of_free {x : ℕ × ℕ} (hx : ∀ v, (x, v) ∉ varLetters K.fillL 0 0)
    (hb : ∀ j, srcs[j]? = some none → (∃ z', (z', j) ∈ varLetters K.fillR 0 0) → x ≠ bwd (rk j)) (z : ℕ × ℕ) :
    addedStartCorr K srcs bwd rk x z :=
  ⟨readerStartCorr_of_not_reader K srcs hx z, fun j hj hz hxb => absurd hxb (hb j hj hz)⟩

/-- **At a letter that is not a letter `0`, the corresponding starts are those of its readers**, the legs read
backwards being letters `0`. -/
theorem addedStartCorr_of_reader (hbwd : ∀ k, (bwd k).2 = 0) {x z : ℕ × ℕ} (hx : x.2 ≠ 0)
    (h : readerStartCorr K srcs x z) : addedStartCorr K srcs bwd rk x z :=
  ⟨h, fun j _ _ hxb => absurd (by rw [hxb]; exact hbwd _) hx⟩

/-- **At a letter `0`, the corresponding starts are given by the legs read backwards**, a letter `0` reading no
variable. -/
theorem addedStartCorr_of_zero {p : ℕ} {z : ℕ × ℕ}
    (h : ∀ j, srcs[j]? = some none → (∃ z', (z', j) ∈ varLetters K.fillR 0 0) → (p, 0) = bwd (rk j) →
      (z, j) ∈ varLetters K.fillR 0 0) : addedStartCorr K srcs bwd rk (p, 0) z :=
  ⟨fun v hv => absurd hv (not_mem_varLetters_zero _ _ _ _ _), h⟩

end Start

section Hole

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **Every corresponding start of a reader inside a hole is a reader of the private copy** (the hypothesis `hhole`
of `hpub_of_public`). -/
theorem addedStartCorr_hhole (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ)
    (ρ : H) :
    ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', addedStartCorr K srcs bwd rk x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0 :=
  fun _ v hv _ _ _ _ _ _ _ _ _ _ u' hu' => hu'.1 v hv

end Hole

section Fixed

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **Chains inside a hole holding a fixed tensor from a letter to a boundary letter**, from corresponding starts of
the readers and of the legs read backwards (Lemma 14.47; the hypothesis `hsegS` of `letterChain_splice_start`
at the hole): the input legs and the occurrence are no legs read backwards of added variables that are read, the
reader of an input leg has its private copy read by the same leg, the reader of an output leg by the letter of the
target of the reader layer, and an added variable whose leg read backwards is an output leg is read by the letter of
the target of the reader layer there. -/
theorem hsegS_fixed_added (hactOne : ∀ t, act t 1 = 1) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ)
    (hbwd : ∀ k, (bwd k).2 = 0)
    (lg : ℕ → Letter → CExpr Q.R.signature) (k : Fin Q.R.signature.coupons) (u v : Word)
    (ls : List (Fin Q.R.letters)) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 (Cat.wrapOcc ws₀ lg k u v)
      (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE vbE' ρE oE oE')
    (hu : ∀ o a, a ∈ u → (∃ b, lg o a = .read b) ∨
      ∃ w, lg o a = .identity w ∧ (portWordAt ws w).length = 1 ∧ (portWordAt ws' w).length = 1)
    (hv : ∀ o a, a ∈ v → PaintLegOne ws (lg o a))
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hemp' : (portWordAt ws' (Cat.emptyAddr ws₀, false)).length = 0)
    (hnotb : ∀ x : ℕ × ℕ, oE ≤ x.1 → x.1 < oE + (u.length + 1) + 1 → ∀ j, srcs[j]? = some none →
      (∃ z', (z', j) ∈ varLetters K.fillR 0 0) → x ≠ bwd (rk j))
    (hin : ∀ (j : ℕ) (a : Letter) (b : Fin Q.R.letters), u[j]? = some a → lg j a = .read b →
      readerStartCorr K srcs (oE + j, 1) (oE' + j, 1))
    (hout : ∀ (j : ℕ) (z' : ℕ × ℕ),
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' false j = some z' →
      readerStartCorr K srcs (oE + (u.length + 1) + 1 + j, 1) z' ∧
      ∀ j', srcs[j']? = some none → (∃ z'', (z'', j') ∈ varLetters K.fillR 0 0) →
        (oE + (u.length + 1) + 1 + j, 0) = bwd (rk j') → (z', j') ∈ varLetters K.fillR 0 0) :
    ∀ (x : ℕ × ℕ) (bv : Bool) (jv : ℕ) (z z' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ x.1 → x.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v) →
      holeBnd ws (Cat.wrapOcc ws₀ lg k u v) oE bv jv = some z →
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' bv jv = some z' →
      LetterChainIn (ws := ws) (passes := passes)
        (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v)) K.fillL x s z →
      ∃ x' s', addedStartCorr K srcs bwd rk x x' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x' s' z' ∧
        (holeCorr T code act X' ws' ρE (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' =
        (holeCorr T code act X ws ρE (Cat.wrapOcc ws₀ lg k u v) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s := by
  have hu1 : ∀ o a, a ∈ u → PaintLegOne ws (lg o a) := fun o a ha => by
    rcases hu o a ha with ⟨b, hb⟩ | ⟨w, hb, hw, -⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr (Or.inr ⟨w, hb, hw⟩)
  obtain ⟨iE, iE', hE, -⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  have hlc := leafCount_readsAt_one Cat ws₀ lg u 0 hu1
  -- the letters of the occurrence read no variable
  have hocc : ∀ (p w : ℕ), ((oE + (u.length + 1), p), w) ∉ varLetters K.fillL 0 0 := by
    intro p w hw
    have hl := varLetters_local hE.posAt _ w hw (by simp) (by
      simp only [PlusCatalogue.wrapOcc, leafCount]; rw [hlc]; omega)
    simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append] at hl
    rcases hl with hl | hl | hl
    · have := varLetters_bounds_gen _ _ _ _ _ hl; rw [hlc] at this; simp only at this; omega
    · simp [varLetters] at hl
    · have := varLetters_bounds_gen _ _ _ _ _ hl; rw [hlc] at this; simp [leafCount] at this
  refine hsegS_fixed Cat hlo hM hactOne (addedStartCorr K srcs bwd rk) lg k u v ls hH hu hv hemp hemp'
    (fun j a ha => ⟨?_, fun hb => ?_⟩) (fun p x' => ?_) (fun j z' hz => ⟨?_, ?_⟩)
  · have hj := (List.getElem?_eq_some_iff.mp ha).1
    exact addedStartCorr_of_zero K srcs bwd rk fun j' hj' hz hx =>
      absurd hx (hnotb _ (by simp) (by simp only; omega) j' hj' hz)
  · obtain ⟨b, hb⟩ := hb
    exact addedStartCorr_of_reader K srcs bwd rk hbwd (by simp) (hin j a b ha hb)
  · exact addedStartCorr_of_free K srcs bwd rk (fun w => hocc p w)
      (fun j' hj' hz => hnotb _ (by simp only; omega) (by simp only; omega) j' hj' hz) x'
  · exact addedStartCorr_of_zero K srcs bwd rk fun j' hj' hz' hx => (hout j z' hz).2 j' hj' hz' hx
  · exact addedStartCorr_of_reader K srcs bwd rk hbwd (by simp) (hout j z' hz).1

end Fixed

end SymPlGH.Paper.Section14Record
