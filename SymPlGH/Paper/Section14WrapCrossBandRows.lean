module

public import SymPlGH.Paper.Section14WrapCrossBandIds
public import SymPlGH.Paper.Section14WrapReadSplit
public import SymPlGH.Paper.Section14PlusCrossChiShape

/-!
# (14.wrap) at a wrap by a string through a gate that reads the inner letters (Lemma 14.51)

In a crossing wrap by a string of several letters the gate reads the inner letters of the string (the read cups of the
string and of the letters inside the bent crossings), so it covers only the selected words of its output whose middle
satisfies a predicate `Q` (`WrapSelQ`). When the value of the identities of the rest of the string around the wrapped
disc lies on the selected words satisfying `Q` (`rowsOn M Q`), the map `Ω` of the outer letter is still injective on
it (`wrapMap_injOn_rowsOn`), and (14.wrap) holds along the string (`stationRow_crossBand_ne_zero_iff_rowsOn`).

* `map_ne_zero_iff_of_injOn_rows`: an injective linear map on the fixed rows of a subspace;
* `stationRow_crossBand_ne_zero_iff_rowsOn`: **(14.wrap) at a wrap by a string through a gate reading its inner
  letters**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- An injective linear map on the rows of a subspace fixed by a restriction does not vanish at such a row exactly
when the row is not zero. -/
theorem map_ne_zero_iff_of_injOn_rows (Ω : M.PRow →ₗ[L.K] M.PRow) {Sp : Submodule L.K M.PRow}
    {Q : SelWord R → Prop} (hinj : Set.InjOn Ω {G | G ∈ Sp ∧ rowsOn M Q G = G}) {y : M.PRow}
    (hy : y ∈ Sp ∧ rowsOn M Q y = y) : Ω y ≠ 0 ↔ y ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, map_zero]),
    fun h h0 => h (hinj hy ⟨Sp.zero_mem, map_zero _⟩ (h0.trans (map_zero Ω).symm))⟩

/-- **The composite step with the identity gate keeps the rows**: a nonzero entry of the probe row after the value of
the identity at the lifts is a nonzero entry of the probe row. -/
theorem compP_id_ne_zero (hA : TwistLaws R A act) (ρ : H) (Q : List (Fin n)) (G : M.PRow)
    (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : M.compP (T.word Q (leftLift T.σ Q ρ))
      (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * 1) ρ (Expr.id (S := S) Q) 1 1 1))
      G p o q ≠ 0) : G p o q ≠ 0 := by
  have key : ∀ (lin : H) (hlin : lin = leftLift T.σ Q ρ)
      (Γ : Matrix (R.Reg × WordIdx R.letterDim (T.word Q (leftLift T.σ Q ρ)))
        (R.Reg × WordIdx R.letterDim (T.word Q lin)) L.K)
      (hΓ : HEq Γ (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word Q (leftLift T.σ Q ρ)))
        (R.Reg × WordIdx R.letterDim (T.word Q (leftLift T.σ Q ρ))) L.K)),
      M.compP (T.word Q (leftLift T.σ Q ρ)) (ML.lmatM Γ) G p o q ≠ 0 → G p o q ≠ 0 := by
    intro lin hlin Γ hΓ h
    subst hlin
    cases hΓ
    unfold MoritaLines.compP at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨w', p'⟩ := p
    by_cases hw : w' = T.word Q (leftLift T.σ Q ρ)
    · subst hw
      rw [ML.lmatM_mk] at hr
      unfold MultLines.basisRow at hr
      rw [Matrix.one_mulVec, ML.basisCoef_basisVec] at hr
      by_cases hpr : p' = r
      · subst hpr
        exact left_ne_zero_of_mul hr
      · rw [ite_eq_right hpr, mul_zero] at hr
        exact absurd rfl hr
    · exfalso
      unfold MultLines.lmatM at hr
      rw [dite_eq_right hw, mul_zero] at hr
      exact hr rfl
  refine key _ (mul_one _) _ ?_ hne
  have e := T.typedVal_id_one (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ Q 1
    (id_consistent_one (act := act) ρ Q)
  have hmul : leftLift T.σ Q ρ * 1 = leftLift T.σ Q ρ := mul_one _
  clear hne
  revert e
  generalize leftLift T.σ Q ρ * 1 = lin at hmul ⊢
  subst hmul
  intro e
  exact heq_of_eq e

omit [Group H] in
theorem selPosOf_append_lt (a b : SelWord R) {k : ℕ} (h : k < a.length) : R.posOf (a ++ b) k = R.posOf a k := by
  simp [RecordDatum.posOf, List.getElem?_append_left h]

omit [Group H] in
theorem selPosOf_append_ge (a b : SelWord R) {k : ℕ} (h : a.length ≤ k) :
    R.posOf (a ++ b) k = R.posOf b (k - a.length) := by
  simp [RecordDatum.posOf, List.getElem?_append_right h]

omit [Group H] in
theorem tselPos_append_lt (a b : TSel readers) {k : ℕ} (h : k < a.length) : TSel.pos (a ++ b) k = TSel.pos a k := by
  simp [TSel.pos, List.getElem?_append_left h]

omit [Group H] in
theorem tselPos_append_ge (a b : TSel readers) {k : ℕ} (h : a.length ≤ k) :
    TSel.pos (a ++ b) k = TSel.pos b (k - a.length) := by
  simp [TSel.pos, List.getElem?_append_right h]

section Ids

variable {ι : Type} {fa fb : ι → Fin n}

set_option maxHeartbeats 3200000 in
/-- **(14.wrap) at a wrap of a disc by a string through a gate** (Lemma 14.51, applied once for each letter from the
outside in): let the term of the wrap be a gate `G` followed by the identities of the string `x :: X` and of its dual
around the term `Y` of the wrapped disc, the source read along `h`. At consistent labels, the letters of the front
being lines and the matchings of the right letters defined along the way, when the gate covers the readers of its
output that read the outer letter at its number `i` moved back by the list of `Y`, a selected word satisfying `Q`, and
the dual letter at its number `j`, and the value of the identities of the rest of the string around `Y` lies on the
selected words satisfying `Q`,
the value of the wrap at the station `c` does not vanish exactly when the value of `Y` (at its labels read off those of
the wrap) at its lift past the right letters and the station reached through their matchings does not. -/
theorem stationRow_crossBand_ne_zero_iff_rowsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (ρ : H)
    {P u w : List (Fin n)} (x : ι) (X : List ι)
    (G : Expr S P ([fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))) (Y : Expr S u w)
    (h : bandLeftW fa (x :: X) ++ (u ++ bandRightW fb (x :: X)) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h (bandIdsE fa fb (x :: X) Y))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp G (SymPlGH.Record.Direct.castSource h (bandIdsE fa fb (x :: X) Y))) μ)
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (tL tRr : TSel readers) (htL : tL.letters = bandLeftW fa X)
    (htR : tRr.letters = X.map fb) (tX : TSel readers) (htX : tX.letters = w) (c : Fin M.blocks)
    (hl : ∀ y ∈ T.selWord readers hreaders (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr))
      (leftLift T.σ (bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) ρ), M.isLine y.1)
    (hch : BandChain T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c)
    (Q : SelWord R → Prop)
    (hgate : ∃ Z, R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1) Q) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G μ.2.1 1 1 * Z) =
      R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1) Q))
    (hsupp : ∀ hw' : (bandFront tL tX tRr).letters = bandLeftW fa X ++ (w ++ bandRightW fb X),
      rowsOn M Q (stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) (bandIdsE fa fb X Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb (leftLift T.σ [fb x] ρ) X Y
            (castSourceLabInv h _ μ.2.2).2.2.2.1) (bandFront tL tX tRr) hw'
          (bandNextStation T readers hreaders ρ ⟨fb x, j⟩ c)) =
        stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) (bandIdsE fa fb X Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb (leftLift T.σ [fb x] ρ) X Y
            (castSourceLabInv h _ μ.2.2).2.2.2.1) (bandFront tL tX tRr) hw'
          (bandNextStation T readers hreaders ρ ⟨fb x, j⟩ c))
    (hw : (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)).letters =
      bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) :
    stationRow ML T mat A readers hreaders ρ
        (Expr.comp G (SymPlGH.Record.Direct.castSource h (bandIdsE fa fb (x :: X) Y))) μ
        (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)) hw c ≠ 0 ↔
      stationRow ML T mat A readers hreaders (bandInLift T readers (⟨fb x, j⟩ :: tRr) ρ) Y
        (castSourceLabInv h _ μ.2.2).2.2.2.1 tX htX (bandInStation T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c) ≠ 0 := by
  have hR₀ := castSourceLab_castSourceLabInv h _ μ.2.2
  have hR' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ _
      (castSourceLabInv h _ μ.2.2) :=
    (castSourceLab_consistent_iff ρ h _ _).mp (by rw [hR₀]; exact hc.2.1)
  have hY' := hR'.2.1.1
  simp only [bandRightW] at hY'
  rw [leftLift_append] at hY'
  have hc₂ := leftOf_bandNextStation (T := T) (hreaders := hreaders) (M := M) ρ ⟨fb x, j⟩ c hch.1
  have hf : bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr) =
      [⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]) := by
    simp [bandFront]
  have htX' : (bandFront tL tX tRr).letters = bandLeftW fa X ++ (w ++ bandRightW fb X) := by
    have hR' : TSel.letters tRr.reverse = bandRightW fb X := by
      rw [bandRightW_eq_reverse]
      simp only [TSel.letters, List.map_reverse] at htR ⊢
      rw [htR]
    have htL' := htL
    simp only [bandFront, TSel.letters, List.map_append] at htL' hR' ⊢
    rw [htL', hR', show List.map Sigma.fst tX = w from htX]
  have hV : bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X)) =
      [fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x]) := by
    simp [bandLeftW, bandRightW, List.append_assoc]
  have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
      (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x])) ρ),
      M.isLine y.1 := by
    rw [← hf, ← hV]
    exact hl
  have hw₁ : TSel.letters ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩])) =
      ([fa x] ++ bandLeftW fa X) ++ (w ++ (bandRightW fb X ++ [fb x])) := by
    rw [← hf]; exact hw
  have hg := top_idsWLab (laws := laws) (mat := mat) (A := A) hA (leftLift T.σ [fb x] ρ)
    (idsE (S := S) (bandLeftW fa X)) (idsE (bandRightW fb X)) Y (natOne_idsE _) (natOne_idsE _)
    (castSourceLabInv h _ μ.2.2).2.2.2.1
  refine Iff.trans (Iff.of_eq (congrArg (· ≠ 0) ((stationRow_tw_congr ρ _ _ hf hw hw₁ c).trans
    (stationRow_crossBand_step ML hA hT ρ G (idsE (S := S) (bandLeftW fa (x :: X)))
      (idsE (bandLeftW fa X)) (idsE (bandRightW fb X)) (idsE (bandRightW fb (x :: X))) Y h
      (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) μ hc _ hR₀ i j _ htX' hl' c _ hc₂ hw₁)))) ?_
  obtain ⟨Z, hZ⟩ := hgate
  refine (map_ne_zero_iff_of_injOn_rows _
    (wrapMap_injOn_rowsOn hA hT hR ρ (fa x) (fb x) i j _ htX' _ Q _
      (fun G hG h0 => ML.compProgram_lmatM_eq_zero_of_range _
        (WrapSelQ T readers hreaders ρ _ _ (fa x) (fb x) i j _ Q) Z ?_ G hG h0) hl' hrow c _ hc₂)
    ⟨stationRow_mem_stationSpace hA _ _ _ _ htX' _, hsupp htX'⟩).trans
    (stationRow_bandIds_ne_zero_iff hA hT hR hrow Y _ tX htX X (leftLift T.σ [fb x] ρ) tL tRr
      htL htR _ hY' (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 htX')
  have hg' : Expr.top (bandIdsE fa fb X Y) (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb
      (leftLift T.σ [fb x] ρ) X Y (castSourceLabInv h _ μ.2.2).2.2.2.1) =
      Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1 := hg
  rw [hg']
  exact hZ

variable (T readers hreaders fa fb) in
/-- **The selected words of the port of the identities of a string around a disc at which their value at a station can
be nonzero**: from the outside in, the left letter at its number moved back by the list `g` of the disc, the selected
word of the rest, and the dual letter at its number. -/
def BandRows (g : R.Perms) (u w : List (Fin n)) : List ι → TSel readers → TSel readers → H → SelWord R → Prop
  | [], _, _, _, σ => σ.length = u.length
  | x :: X, s :: tL, t :: tRr, ρ, σ => ∃ σ' : SelWord R,
      σ = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [t.1]) ρ)) [s])
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [t.1])) ρ) ++
        (σ' ++ [wrapSlot T readers hreaders (leftLift T.σ [t.1] ρ) t.1 t.2]) ∧
      BandRows g u w X tL tRr (leftLift T.σ [t.1] ρ) σ'
  | _, _, _, _, _ => False

set_option maxHeartbeats 3200000 in
/-- **The rows of the identities of a string around a disc** (Lemma 14.51): at labels of the disc `Y` consistent at
its lift past the right letters, the letters of the front being lines and the matchings of the right letters defined
along the way, a nonzero entry of the value of the identities of the string `Xs` and of its dual around `Y` at a
station sits at a selected word of the port of the form `BandRows`, with the list `g` of `Y`. -/
theorem stationRow_bandIds_rows (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {u w : List (Fin n)}
    (Y : Expr S u w) (ℓY : Expr.Labels R.Perms readers Y) (tX : TSel readers) (htX : tX.letters = w) :
    ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers), tL.letters = bandLeftW fa Xs → tRr.letters = Xs.map fb →
      ∀ (c : Fin M.blocks),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (bandRightW fb Xs) ρ) Y ℓY →
      (∀ y ∈ T.selWord readers hreaders (bandFront tL tX tRr)
        (leftLift T.σ (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) ρ), M.isLine y.1) →
      BandChain T readers hreaders tRr ρ c →
      ∀ (hw : (bandFront tL tX tRr).letters = bandLeftW fa Xs ++ (w ++ bandRightW fb Xs))
        (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx),
      stationRow ML T mat A readers hreaders ρ (bandIdsE fa fb Xs Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb ρ Xs Y ℓY) (bandFront tL tX tRr) hw c p o q ≠ 0 →
        BandRows T readers hreaders fa fb (Expr.top Y ℓY) u w Xs tL tRr ρ p.2.1.1
  | [], ρ, _, _, _, _, c, _, _, _, hw, p, o, q, hne => by
      unfold stationRow at hne
      obtain ⟨hpu, -, -⟩ := ML.mrow_ne_zero _ _ _ c p o q hne
      have h1 : p.2.1.1.length = p.1.length := by
        have := congrArg List.length p.2.1.2
        simpa [SelWord.letters] using this
      show p.2.1.1.length = u.length
      rw [h1, hpu, T.length_word]
      simp [bandLeftW, bandRightW]
  | x :: X, ρ, tL, tRr, htL, htR, c, hY, hl, hch, hw, p, o, q, hne => by
      rcases tL with _ | ⟨⟨a, i⟩, tL⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨⟨b, j⟩, tRr⟩ <;> simp [TSel.letters] at htR
      obtain ⟨rfl, htL⟩ := htL
      obtain ⟨rfl, htR⟩ := htR
      have hc₂ := leftOf_bandNextStation (T := T) (hreaders := hreaders) (M := M) ρ ⟨fb x, j⟩ c hch.1
      have hf : bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr) =
          [⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]) := by
        simp [bandFront]
      have htL' : TSel.letters tL = bandLeftW fa X := by
        simpa [bandLeftW, TSel.letters] using htL
      have htX' : (bandFront tL tX tRr).letters = bandLeftW fa X ++ (w ++ bandRightW fb X) := by
        have hR' : TSel.letters tRr.reverse = bandRightW fb X := by
          rw [bandRightW_eq_reverse]
          simp only [TSel.letters, List.map_reverse] at htR ⊢
          rw [htR]
        simp only [bandFront, TSel.letters, List.map_append] at htL' hR' ⊢
        rw [htL', hR', show List.map Sigma.fst tX = w from htX]
      have hQ : bandLeftW fa (x :: X) ++ (u ++ bandRightW fb (x :: X)) =
          [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hc := idsWLab_consistent (laws := laws) (mat := mat) (A := A) hA ρ
        (idsE (S := S) (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) Y (natOne_idsE _) (natOne_idsE _)
        ℓY hY
      have hY' := hY
      simp only [bandRightW] at hY'
      rw [leftLift_append] at hY'
      have hw₁ : TSel.letters ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩])) =
          ([fa x] ++ bandLeftW fa X) ++ (w ++ (bandRightW fb X ++ [fb x])) := by
        rw [← hf]; exact hw
      have hV : bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X)) =
          [fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x])) ρ),
          M.isLine y.1 := by
        rw [← hf, ← hV]
        exact hl
      have E : stationRow ML T mat A readers hreaders ρ (bandIdsE fa fb (x :: X) Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb ρ (x :: X) Y ℓY)
          (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)) hw c = _ :=
        (stationRow_tw_congr ρ _ _ hf hw hw₁ c).trans
        ((stationRow_id_gate hA ρ hQ _ _ hc _ hw₁ c).trans
        (stationRow_crossBand_step ML hA hT ρ (Expr.id _) (idsE (S := S) (bandLeftW fa (x :: X)))
          (idsE (bandLeftW fa X)) (idsE (bandRightW fb X)) (idsE (bandRightW fb (x :: X))) Y hQ
          (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) _
          (compLab_consistent ρ _ _ _ _ (id_consistent_one ρ _)
            ((castSourceLab_consistent_iff ρ hQ _ _).mpr hc)) _ rfl i j _ htX' hl' c _ hc₂ hw₁))
      rw [E, wrapMap_apply] at hne
      have hne' := compP_id_ne_zero hA ρ _ _ p o q hne
      have hg := top_idsWLab (laws := laws) (mat := mat) (A := A) hA (leftLift T.σ [fb x] ρ)
        (idsE (S := S) (bandLeftW fa X)) (idsE (bandRightW fb X)) Y (natOne_idsE _) (natOne_idsE _) ℓY
      obtain ⟨σ', hσ, hQσ, -⟩ := wrapOuter_support_of hA hT hR ρ _ _ (fa x) (fb x) _ i j c _ _
        (BandRows T readers hreaders fa fb (Expr.top Y ℓY) u w X tL tRr (leftLift T.σ [fb x] ρ))
        (fun p' o' q' h' => stationRow_bandIds_rows hA hT hR Y ℓY tX htX X (leftLift T.σ [fb x] ρ) tL tRr htL' htR
          _ hY' (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 htX' p' o' q' h') p o q hne'
      refine ⟨σ', ?_, hQσ⟩
      rw [hσ]
      congr 4

variable (T readers hreaders fa fb) in
/-- **The numbers of the left letters of a string moved back by the list `g`**, each at the lift of its position in
`BandRows`, from the outside in. -/
def bandLeftMoved (g : R.Perms) (w : List (Fin n)) : List ι → TSel readers → TSel readers → H → TSel readers
  | x :: X, s :: tL, t :: tRr, ρ =>
      T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [t.1]) ρ)) [s] ++
        bandLeftMoved g w X tL tRr (leftLift T.σ [t.1] ρ)
  | _, _, _, _ => []

/-- **The positions of the rows of the identities of a string around a disc**: the left letters at their numbers moved
back by the list of the disc (`bandLeftMoved`), anything on the port of the disc, and the right letters at their
numbers. -/
theorem BandRows.pos (g : R.Perms) (u w : List (Fin n)) :
    ∀ (Xs : List ι) (tL tRr : TSel readers) (ρ : H) (σ : SelWord R), tL.length = Xs.length →
      tRr.length = Xs.length → BandRows T readers hreaders fa fb g u w Xs tL tRr ρ σ →
      σ.length = Xs.length + (u.length + Xs.length) ∧
        (∀ k < Xs.length, R.posOf σ k = (bandLeftMoved T readers hreaders fa fb g w Xs tL tRr ρ).pos k) ∧
        (∀ k < Xs.length, R.posOf σ (Xs.length + (u.length + k)) = TSel.pos tRr.reverse k)
  | [], _, _, _, σ, _, _, h => ⟨by simp only [BandRows] at h; simp [h], fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | x :: X, [], _, _, _, hL, _, _ => absurd hL (by simp)
  | x :: X, _, [], _, _, _, hR, _ => absurd hR (by simp)
  | x :: X, s :: tL, t :: tRr, ρ, σ, hL, hR, ⟨σ', hσ, h'⟩ => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL hR
      obtain ⟨hlen, hleft, hright⟩ := BandRows.pos g u w X tL tRr (leftLift T.σ [t.1] ρ) σ' hL hR h'
      set A := T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [t.1]) ρ)) [s])
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [t.1])) ρ) with hA
      have hA1 : A.length = 1 := by simp [hA, LiftedLetters.selWord, LiftedLetters.moveSel]
      have hM1 : (T.moveSel readers hreaders g⁻¹
          (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [t.1]) ρ)) [s]).length
          = 1 := by simp [LiftedLetters.moveSel]
      subst hσ
      refine ⟨by simp [hA1, hlen]; omega, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [List.length_cons] at hk
        rcases k with _ | k
        · rw [selPosOf_append_lt _ _ (by omega), hA, T.posOf_selWord]
          show _ = TSel.pos (_ ++ _) 0
          rw [tselPos_append_lt _ _ (by omega)]
        · rw [selPosOf_append_ge _ _ (by omega), hA1, selPosOf_append_lt _ _ (by omega),
            show k + 1 - 1 = k by omega, hleft k (by omega)]
          show _ = TSel.pos (_ ++ _) (k + 1)
          rw [tselPos_append_ge _ _ (by omega), hM1, show k + 1 - 1 = k by omega]
      · simp only [List.length_cons] at hk ⊢
        rw [selPosOf_append_ge _ _ (by omega), hA1, List.reverse_cons]
        by_cases hkX : k < X.length
        · rw [selPosOf_append_lt _ _ (by omega), show X.length + 1 + (u.length + k) - 1 = X.length + (u.length + k) by
            omega, hright k hkX, tselPos_append_lt _ _ (by simp; omega)]
        · have hk' : k = X.length := by omega
          subst hk'
          rw [selPosOf_append_ge _ _ (by omega), tselPos_append_ge _ _ (by simp; omega)]
          simp [RecordDatum.posOf, TSel.pos, hlen, hR]

/-- **A row of the identities of a string around a disc reads the inner letters at given numbers** (`CrossMidQ`):
when the optional positions `oL` of the left letters give, where given, their numbers moved back by the list of the
disc, and `oR` those of the right letters their numbers, the positions `o` of the middle word (nothing on the port of
the disc) are read by every selected word of the form `BandRows`. -/
theorem BandRows.crossMidQ (g : R.Perms) (u w : List (Fin n)) (Xs : List ι) (tL tRr : TSel readers) (ρ : H)
    (σ : SelWord R) (hL : tL.length = Xs.length) (hR : tRr.length = Xs.length)
    (h : BandRows T readers hreaders fa fb g u w Xs tL tRr ρ σ) (mid Lt Ut : List (Fin R.letters))
    (hmid : mid.length = Xs.length + (u.length + Xs.length)) (hLt : Lt.length = Xs.length)
    (hUt : Ut.length = u.length) (oL oR : ℕ → Option ℕ)
    (hoL : ∀ k < Xs.length, oL k = none ∨ oL k = some ((bandLeftMoved T readers hreaders fa fb g w Xs tL tRr ρ).pos k))
    (hoR : ∀ k < Xs.length, oR k = none ∨ oR k = some (TSel.pos tRr.reverse k)) :
    CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR)) σ := by
  obtain ⟨-, hleft, hright⟩ := BandRows.pos g u w Xs tL tRr ρ σ hL hR h
  intro k hk
  unfold RecordDatum.appendPosO
  rw [hLt, hUt]
  split_ifs with h1 h2
  · rcases hoL k h1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h0.trans (congrArg some (hleft k h1).symm))
  · exact Or.inl rfl
  · rw [hmid] at hk
    rcases hoR (k - Xs.length - u.length) (by omega) with h0 | h0
    · exact Or.inl h0
    · refine Or.inr (h0.trans (congrArg some ?_))
      rw [← hright _ (by omega)]
      congr 1
      omega

set_option maxHeartbeats 3200000 in
/-- **The value of the identities of a string around a disc lies on the rows reading the inner letters at their
numbers** (the support fact of `stationRow_crossBand_ne_zero_iff_rowsOn`), under the hypotheses of
`stationRow_bandIds_rows` and with the positions of `BandRows.crossMidQ`. -/
theorem rowsOn_stationRow_bandIds (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {u w : List (Fin n)}
    (Y : Expr S u w) (ℓY : Expr.Labels R.Perms readers Y) (tX : TSel readers) (htX : tX.letters = w)
    (Xs : List ι) (ρ : H) (tL tRr : TSel readers) (htL : tL.letters = bandLeftW fa Xs) (htR : tRr.letters = Xs.map fb)
    (c : Fin M.blocks)
    (hY : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ (bandRightW fb Xs) ρ) Y ℓY)
    (hl : ∀ y ∈ T.selWord readers hreaders (bandFront tL tX tRr)
      (leftLift T.σ (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) ρ), M.isLine y.1)
    (hch : BandChain T readers hreaders tRr ρ c)
    (hw : (bandFront tL tX tRr).letters = bandLeftW fa Xs ++ (w ++ bandRightW fb Xs))
    (mid Lt Ut : List (Fin R.letters)) (hmid : mid.length = Xs.length + (u.length + Xs.length))
    (hLt : Lt.length = Xs.length) (hUt : Ut.length = u.length) (oL oR : ℕ → Option ℕ)
    (hoL : ∀ k < Xs.length, oL k = none ∨
      oL k = some ((bandLeftMoved T readers hreaders fa fb (Expr.top Y ℓY) w Xs tL tRr ρ).pos k))
    (hoR : ∀ k < Xs.length, oR k = none ∨ oR k = some (TSel.pos tRr.reverse k)) :
    rowsOn M (CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR)))
        (stationRow ML T mat A readers hreaders ρ (bandIdsE fa fb Xs Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb ρ Xs Y ℓY) (bandFront tL tX tRr) hw c) =
      stationRow ML T mat A readers hreaders ρ (bandIdsE fa fb Xs Y)
        (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb ρ Xs Y ℓY) (bandFront tL tX tRr) hw c := by
  classical
  have hLn : tL.length = Xs.length := by
    have := congrArg List.length htL
    simpa [TSel.letters, bandLeftW] using this
  have hRn : tRr.length = Xs.length := by
    have := congrArg List.length htR
    simpa [TSel.letters] using this
  funext p o q
  rw [rowsOn_apply]
  split_ifs with hQ
  · rfl
  · by_contra hne
    exact hQ (BandRows.crossMidQ _ u w Xs tL tRr ρ _ hLn hRn
      (stationRow_bandIds_rows hA hT hR Y ℓY tX htX Xs ρ tL tRr htL htR c hY hl hch hw p o q (Ne.symm hne))
      mid Lt Ut hmid hLt hUt oL oR hoL hoR)

end Ids

end SymPlGH.Paper.StepsDiscs
