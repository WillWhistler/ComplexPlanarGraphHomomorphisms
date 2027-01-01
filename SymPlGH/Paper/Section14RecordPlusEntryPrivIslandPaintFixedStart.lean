module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAddedStart

/-!
# Chains inside a hole holding a fixed tensor from corresponding starts, with the legs read at their places (Section
14.10, Lemma 14.47; proof of Lemma 14.23)

`hsegS_fixed` and `hsegS_fixed_added` with the legs of the source of the fixed tensor readers or identities at their
own places only (`hsegS_fixed_at`, `hsegS_fixed_added_at`), every leg of one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section FixedAt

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

set_option hygiene false in
local notation "𝐃" => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1
  K.fillR y'

include hlo hM in
/-- **Chains inside a hole holding a fixed tensor from a letter to a boundary letter** (Lemma 14.47; the
hypothesis `hsegS` of `letterChain_splice_start` at the hole): the colours of the input legs are the private colours
of the same legs, those of the output legs the private colours of the letters of the target of the reader layer, so
every chain inside the hole from a letter of the hole to a boundary letter is a chain with share steps of the second
filling from a corresponding start, given the corresponding starts of the legs. -/
theorem hsegS_fixed_at (hactOne : ∀ t, act t 1 = 1) (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (lg : ℕ → Letter → CExpr Q.R.signature) (k : Fin Q.R.signature.coupons) (u v : Word)
    (ls : List (Fin Q.R.letters)) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 (Cat.wrapOcc ws₀ lg k u v)
      (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE vbE' ρE oE oE')
    (hu1 : ∀ o a, a ∈ u → PaintLegOne ws (lg o a)) (hu1' : ∀ o a, a ∈ u → PaintLegOne ws' (lg o a))
    (hu0 : ∀ (j : ℕ) (a : Letter), u[j]? = some a → (∃ b, lg j a = .read b) ∨ ∃ w, lg j a = .identity w)
    (hv : ∀ o a, a ∈ v → PaintLegOne ws (lg o a))
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0)
    (hemp' : (portWordAt ws' (Cat.emptyAddr ws₀, false)).length = 0)
    (hSCin : ∀ (j : ℕ) (a : Letter), u[j]? = some a → StartCorr (oE + j, 0) (oE' + j, 0) ∧
      ((∃ b, lg j a = .read b) → StartCorr (oE + j, 1) (oE' + j, 1)))
    (hSCocc : ∀ (p : ℕ) (x' : ℕ × ℕ), StartCorr (oE + (u.length + 1), p) x')
    (hSCout : ∀ (j : ℕ) (z' : ℕ × ℕ),
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' false j = some z' →
      StartCorr (oE + (u.length + 1) + 1 + j, 0) z' ∧ StartCorr (oE + (u.length + 1) + 1 + j, 1) z') :
    ∀ (x : ℕ × ℕ) (bv : Bool) (jv : ℕ) (z z' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ x.1 → x.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v) →
      holeBnd ws (Cat.wrapOcc ws₀ lg k u v) oE bv jv = some z →
      holeBnd ws' (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) oE' bv jv = some z' →
      LetterChainIn (ws := ws) (passes := passes)
        (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v)) K.fillL x s z →
      ∃ x' s', StartCorr x x' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x' s' z' ∧
        (holeCorr T code act X' ws' ρE (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' =
        (holeCorr T code act X ws ρE (Cat.wrapOcc ws₀ lg k u v) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s := by
  set e := Cat.wrapOcc ws₀ lg k u v with he
  set e' : CExpr Q.R.signature := .comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls)) with he'
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  -- the moves of the legs
  have hM1 : ∀ j, movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE (Cat.readsAt ws₀ lg 0 u) vbE y
      j) = 1 := fun j => movesPerm_srcMoves_occFree T code act _ _ X ws hactOne _
    (occFree_readsAt_one Cat ws₀ lg u 0 hu1) ρE vbE y j
  have hM1' : ∀ j, holeCorr T code act X' ws' ρE e' vbE' y' true j = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act _ _ X' ws' hactOne _ (occFree_readsAt_one (ws := ws') Cat ws₀ lg u 0 hu1')
      ρE vbE' y' j
  have hM2 : ∀ j, movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE (Cat.readsAt ws₀ lg u.length v)
      (vbE + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := Q.R.signature) k)) y j) = 1 := fun j =>
    movesPerm_srcMoves_occFree T code act _ _ X ws hactOne _ (occFree_readsAt_one Cat ws₀ lg v _ hv) ρE _ y j
  -- the letters of the source of the second site
  have hxs : ∀ (j : ℕ) (a : Letter), u[j]? = some a → holeBnd ws' e' oE' true j = some (oE' + j, 0) := fun j a h =>
    runSrc_readsAt_one Cat ws₀ ws' lg u 0 oE' hu1' j a h
  have hxn : ∀ j, u.length ≤ j → holeBnd ws' e' oE' true j = none := fun j hj => by
    simp only [he', holeBnd, runSrc]
    rw [List.getElem?_eq_none (by rw [length_runSrc_readsAt_one Cat ws₀ ws' lg hemp' u 0 oE' hu1']; exact hj)]
    try rfl
  have hS : ∀ j, holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE' j =
      if j < u.length then 𝐃 (oE' + j, 0) else SiteColour.bot := by
    intro j
    by_cases hj : j < u.length
    · obtain ⟨a, ha⟩ : ∃ a, u[j]? = some a := ⟨_, List.getElem?_eq_getElem hj⟩
      simp only [holeColoursSrc, hxs j a ha, hM1', inv_one, SiteColour.push_one, if_pos hj]
    · simp only [holeColoursSrc, hxn j (by omega), if_neg hj]
  -- the reader legs of the second site keep the private colour
  have hrd : ∀ (j : ℕ) (a : Letter) (b : Fin Q.R.letters), u[j]? = some a → lg j a = .read b → 𝐃 (oE' + j, 0) = 𝐃 (oE' + j, 1) := by
    intro j a b ha hb
    have hl := leaf_readsAt (ws := ws') Cat ws₀ lg u 0 oE' hu1' j a ha
    rw [Nat.zero_add, hb] at hl
    have hlG : (oE' + j, CExpr.read b) ∈ leavesFrom K.fillR 0 := by
      refine leavesFrom_posAt hE'.posAt _ ?_
      simp only [he', leavesFrom, List.mem_append]
      exact Or.inl hl
    have hch : LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR (oE' + j, 1)
        [(some (.read (oE' + j)), true)] (oE' + j, 0) := ⟨_, ⟨⟨b, Or.inl hlG⟩, rfl, rfl⟩, rfl⟩
    rw [privColour_chain hch]
    simp [chainTransportS, stepPerm, stepMoves, movesPerm, SiteColour.push_one]
  -- the colouring
  have hP := paintOK_wrapOcc_good (Good := fun x C => C = SiteColour.bot ∨ ∃ x', StartCorr x x' ∧ C = 𝐃 x')
    (T := T) (code := code) (act := act) (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (passes := passes)
    (y := y) Cat ws₀ lg hemp (fun _ => Or.inl rfl) k u v hu1 hv ρE vbE oE
    (holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE')
    (holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false)
    (fun j a ha => by
      have hj : j < u.length := (List.getElem?_eq_some_iff.mp ha).1
      rw [hM1, SiteColour.push_one, hS, if_pos hj]
      refine ⟨Or.inr ⟨_, (hSCin j a ha).1, rfl⟩, fun h => ?_⟩
      rw [Nat.zero_add] at h
      rcases hu0 j a ha with ⟨b, hb⟩ | ⟨w, hb⟩
      · exact Or.inr ⟨_, (hSCin j a ha).2 ⟨b, hb⟩, hrd j a b ha hb⟩
      · rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hb] at hc <;> cases hc)
    (fun p _ => by
      rw [hM1, SiteColour.push_one, hS]
      split
      · exact Or.inr ⟨_, hSCocc p _, rfl⟩
      · exact Or.inl rfl)
    (fun p _ => by
      rw [hM2, inv_one, SiteColour.push_one]
      unfold holeColours
      split
      · exact Or.inr ⟨_, hSCocc _ _, rfl⟩
      · exact Or.inl rfl)
    (fun j a _ => by
      unfold holeColours
      split
      · rename_i z' hz'
        exact ⟨Or.inr ⟨z', (hSCout j z' hz').1, rfl⟩, fun _ => Or.inr ⟨z', (hSCout j z' hz').2, rfl⟩⟩
      · exact ⟨Or.inl rfl, fun _ => Or.inl rfl⟩)
  obtain ⟨F, ⟨hFt, hFs, hFi⟩, hG⟩ := hP
  refine hsegS_of_colour F (fun b j => holeCorr T code act X ws ρE e vbE y b j)
    (fun b j => holeCorr T code act X' ws' ρE e' vbE' y' b j) StartCorr hE hFi (fun b j x x' hx hx' => ?_) hG
  cases b with
  | false =>
      rw [hFt j x (by simpa [holeBnd] using hx), holeColours_of hx']
      simp only [holeCorr_false, inv_one, mul_one, SiteColour.push_one]
  | true =>
      rw [hFs j x (by simpa [holeBnd] using hx)]
      simp only [holeColoursSrc, hx', holeCorr_true]
      rw [SiteColour.push_push]


end FixedAt

section FixedAddedAt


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
theorem hsegS_fixed_added_at (hactOne : ∀ t, act t 1 = 1) (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ)
    (hbwd : ∀ k, (bwd k).2 = 0)
    (lg : ℕ → Letter → CExpr Q.R.signature) (k : Fin Q.R.signature.coupons) (u v : Word)
    (ls : List (Fin Q.R.letters)) {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 (Cat.wrapOcc ws₀ lg k u v)
      (.comp (Cat.readsAt ws₀ lg 0 u) (.comp (.occ k) (.select ls))) vbE vbE' ρE oE oE')
    (hu1 : ∀ o a, a ∈ u → PaintLegOne ws (lg o a)) (hu1' : ∀ o a, a ∈ u → PaintLegOne ws' (lg o a))
    (hu0 : ∀ (j : ℕ) (a : Letter), u[j]? = some a → (∃ b, lg j a = .read b) ∨ ∃ w, lg j a = .identity w)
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
  refine hsegS_fixed_at Cat hlo hM hactOne (addedStartCorr K srcs bwd rk) lg k u v ls hH hu1 hu1' hu0 hv hemp hemp'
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

end FixedAddedAt

end SymPlGH.Paper.Section14Record
