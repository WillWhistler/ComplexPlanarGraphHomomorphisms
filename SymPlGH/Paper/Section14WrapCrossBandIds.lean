module

public import SymPlGH.Paper.Section14WrapCrossBandStep
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Cross

/-!
# (14.wrap) along the identities of a string around a disc (Lemma 14.51, a whole string wrapping a disc)

When a whole string `Xs` wraps a disc `Δ'` through a gate, Rule 2 at the outer letter (`stationRow_crossBand_step`)
leaves the identities of the rest of the string and of its dual around the term `Y` of `Δ'`. Rule 2 applies to them
letter by letter with the identity as the gate (`stationRow_id_gate`), and the map `Ω` of the identity gate is injective
on the space `𝓜` of the station (`wrapMap_id_injOn`). So the value of the identities around `Y` at a station does not
vanish exactly when the value of `Y` does not, at its lift past the right letters and the station reached through their
matchings (`stationRow_bandIds_ne_zero_iff`).

* `idsWLab`, `bandIdsE`, `bandIdsLab`: the identities of a string and its dual around a disc, and their labels;
* `stationRow_eq_of_heq_unitL₂`: the value at a station depends only on the value at the lifts, on equal words;
* `stationRow_id_gate`: a disc read after the identity gate;
* `typedVal_id_range`, `wrapMap_id_injOn`: the map `Ω` of the identity gate is injective on `𝓜`;
* `stationRow_bandIds_ne_zero_iff`: **(14.wrap) along the identities of a string around a disc**.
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

variable (T act) in
/-- **The labels of the identities `IL`, `IR` around a disc** from the labels `ℓY` of the disc: the labels `1` at the
identities and consistent lists at the tensor nodes, at the right lift `ρ`. -/
def idsWLab (ρ : H) {l r u w : List (Fin n)} (IL : Expr S l l) (IR : Expr S r r) (Y : Expr S u w)
    (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (ℓY : Expr.Labels R.Perms readers Y) :
    Expr.Labels R.Perms readers (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r))) :=
  tensorLab T act ρ IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r)) (natLab IL nIL)
    (tensorLab T act ρ Y IR ℓY (natLab IR nIR))

theorem idsWLab_consistent (hA : TwistLaws R A act) (ρ : H) {l r u w : List (Fin n)} (IL : Expr S l l)
    (IR : Expr S r r) (Y : Expr S u w) (nIL : NatOne (laws := laws) T mat A IL)
    (nIR : NatOne (laws := laws) T mat A IR) (ℓY : Expr.Labels R.Perms readers Y)
    (hY : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ r ρ) Y ℓY) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r))) (idsWLab T act ρ IL IR Y nIL nIR ℓY) :=
  tensorLab_consistent _ _ _ _ _ (natLab_consistent hA IL nIL _)
    (tensorLab_consistent _ _ _ _ _ hY (natLab_consistent hA IR nIR _))

/-- **The top label of the identities around a disc is that of the disc.** -/
theorem top_idsWLab (hA : TwistLaws R A act) (ρ : H) {l r u w : List (Fin n)} (IL : Expr S l l) (IR : Expr S r r)
    (Y : Expr S u w) (nIL : NatOne (laws := laws) T mat A IL) (nIR : NatOne (laws := laws) T mat A IR)
    (ℓY : Expr.Labels R.Perms readers Y) :
    Expr.top (Expr.tensor IL (Expr.tensor Y IR : Expr S (u ++ r) (w ++ r))) (idsWLab T act ρ IL IR Y nIL nIR ℓY) =
      Expr.top Y ℓY := by
  show Expr.top IL (natLab IL nIL) * act (nodeTwist T.σ l l (leftLift T.σ (w ++ r) ρ)) (Expr.top Y ℓY *
      act (nodeTwist T.σ u w (leftLift T.σ r ρ)) (Expr.top IR (natLab IR nIR))) = Expr.top Y ℓY
  rw [nIL.top_eq_one hA ρ _ (natLab_consistent hA IL nIL ρ), nIR.top_eq_one hA ρ _ (natLab_consistent hA IR nIR ρ),
    RecordDatum.act_one_right laws hA, mul_one, one_mul, nodeTwist_self, RecordDatum.one_act laws hA]

section Ids

variable {ι : Type} {fa fb : ι → Fin n}

variable (fa fb) in
/-- **The identities of a string `Xs` and of its dual around a disc** `Y`. -/
abbrev bandIdsE (Xs : List ι) {u w : List (Fin n)} (Y : Expr S u w) :
    Expr S (bandLeftW fa Xs ++ (u ++ bandRightW fb Xs)) (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) :=
  Expr.tensor (idsE (bandLeftW fa Xs))
    (Expr.tensor Y (idsE (bandRightW fb Xs)) : Expr S (u ++ bandRightW fb Xs) (w ++ bandRightW fb Xs))

variable (fa fb T act) in
/-- The labels of the identities of a string around a disc, from the labels of the disc. -/
abbrev bandIdsLab (ρ : H) (Xs : List ι) {u w : List (Fin n)} (Y : Expr S u w) (ℓY : Expr.Labels R.Perms readers Y) :
    Expr.Labels R.Perms readers (bandIdsE fa fb Xs Y) :=
  idsWLab (laws := laws) (mat := mat) (A := A) T act ρ (idsE (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)) Y
    (natOne_idsE _) (natOne_idsE _) ℓY

end Ids

/-- **The value of a disc at a station depends on its expression only through its value at the lifts**, for two
expressions between equal words. -/
theorem stationRow_eq_of_heq_unitL₂ (ρ : H) {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (D : Expr S u v)
    (D' : Expr S u' v') (μ : Expr.Labels R.Perms readers D) (μ' : Expr.Labels R.Perms readers D')
    (hU : HEq (T.unitL laws mat A readers hreaders ρ D μ) (T.unitL laws mat A readers hreaders ρ D' μ'))
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c =
      stationRow ML T mat A readers hreaders ρ D' μ' tw (hw.trans hv) c := by
  subst hu
  exact stationRow_eq_of_heq_unitL ML ρ hv D D' μ μ' hU tw hw c

/-- The labels `1` of an identity are consistent. -/
theorem id_consistent_one (ρ : H) (Q : List (Fin n)) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id (S := S) Q) 1 := rfl

/-- **A disc read after the identity gate**: the value of a disc at a station is that of the identity of a word equal
to its source followed by the disc read on that word. -/
theorem stationRow_id_gate (hA : TwistLaws R A act) (ρ : H) {u Q v : List (Fin n)} (h : u = Q) (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D μ)
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c =
      stationRow ML T mat A readers hreaders ρ (Expr.comp (Expr.id Q) (SymPlGH.Record.Direct.castSource h D))
        (compLab T act ρ (Expr.id Q) (SymPlGH.Record.Direct.castSource h D) 1 (castSourceLab h D μ)) tw hw c := by
  subst h
  refine stationRow_eq_of_heq_unitL₂ ρ rfl rfl D _ μ _ (heq_of_eq ?_) tw hw c
  show _ = T.unitL laws mat A readers hreaders ρ (Expr.comp (Expr.id u) D) (compLab T act ρ (Expr.id u) D 1 μ)
  rw [T.unitL_comp hA ρ _ _ _ (compLab_consistent ρ _ _ _ _ (id_consistent_one ρ u) hc)]
  exact (congrArg _ (unitL_id_one hA ρ u)).trans (Matrix.mul_one _) |>.symm

/-- **The identity gate covers every row**: its value at the lifts has a right inverse. -/
theorem typedVal_id_range (hA : TwistLaws R A act) (ρ : H) (Q : List (Fin n)) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (T.word Q (leftLift T.σ Q ρ * 1)))
        (R.Reg × WordIdx R.letterDim (T.word Q (leftLift T.σ Q ρ))) L.K,
      T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * 1) ρ (Expr.id (S := S) Q) 1 1 1 * Z = 1 := by
  rw [T.typedVal_id hA _ ρ Q 1 (id_consistent_one (act := act) ρ Q), laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one]
  refine ⟨(1 : Matrix (R.Reg × WordIdx T.dim Q) (R.Reg × WordIdx T.dim Q) L.K).submatrix
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv Q (leftLift T.σ Q ρ * 1)))
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv Q (leftLift T.σ Q ρ))), ?_⟩
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]

/-- An injective linear map on a subspace does not vanish at a vector of it exactly when the vector is not zero. -/
theorem map_ne_zero_iff_of_injOn {K V : Type} [Field K] [AddCommGroup V] [Module K V] (Ω : V →ₗ[K] V)
    {Sp : Submodule K V} (hinj : Set.InjOn Ω Sp) {y : V} (hy : y ∈ Sp) : Ω y ≠ 0 ↔ y ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hinj hy Sp.zero_mem (h0.trans (map_zero Ω).symm))⟩

/-- **The map `Ω` of the identity gate is injective on the space `𝓜` of the station** (Lemma 14.51), the letters of the
front being lines. -/
theorem wrapMap_id_injOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (ρ : H)
    {uX wX : List (Fin n)} (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers)
    (htX : tX.letters = wX) (g : R.Perms)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    Set.InjOn (wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * 1) ρ
          (Expr.id (S := S) ([fa] ++ (uX ++ [da]))) 1 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) g fa da uX i j c c₂)
      (stationSpace ML T A readers hreaders (leftLift T.σ [da] ρ) uX wX tX htX g c₂) := by
  obtain ⟨Z, hZ⟩ := typedVal_id_range (laws := laws) (T := T) (mat := mat) (readers := readers)
    (hreaders := hreaders) hA ρ ([fa] ++ (uX ++ [da]))
  exact wrapMap_injOn_of_range hA hT hR ρ fa da i j tX htX g _ ⟨Z, by rw [hZ, Matrix.mul_one]⟩ hl hrow c c₂ hc₂

section Ids

variable {ι : Type} {fa fb : ι → Fin n}

set_option maxHeartbeats 3200000 in
/-- **(14.wrap) along the identities of a string around a disc** (Lemma 14.51, applied once for each letter from the
outside in, with the identity as the gate): at labels of the disc `Y` consistent at its lift past the right letters, the
letters of the front being lines and the matchings of the right letters defined along the way, the value of the
identities of the string `Xs` and of its dual around `Y` at the station `c` does not vanish exactly when the value of
`Y` at its lift past the right letters and the station reached through their matchings does not. -/
theorem stationRow_bandIds_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') {u w : List (Fin n)}
    (Y : Expr S u w) (ℓY : Expr.Labels R.Perms readers Y) (tX : TSel readers) (htX : tX.letters = w) :
    ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers), tL.letters = bandLeftW fa Xs → tRr.letters = Xs.map fb →
      ∀ (c : Fin M.blocks),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (bandRightW fb Xs) ρ) Y ℓY →
      (∀ y ∈ T.selWord readers hreaders (bandFront tL tX tRr)
        (leftLift T.σ (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) ρ), M.isLine y.1) →
      BandChain T readers hreaders tRr ρ c →
      ∀ (hw : (bandFront tL tX tRr).letters = bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)),
      (stationRow ML T mat A readers hreaders ρ (bandIdsE fa fb Xs Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb ρ Xs Y ℓY) (bandFront tL tX tRr) hw c ≠ 0 ↔
        stationRow ML T mat A readers hreaders (bandInLift T readers tRr ρ) Y ℓY tX htX
          (bandInStation T readers hreaders tRr ρ c) ≠ 0)
  | [], ρ, tL, tRr, htL, htR, c, hY, _, _, hw => by
      rcases tL with _ | ⟨_, _⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨_, _⟩ <;> simp [TSel.letters] at htR
      have hc := idsWLab_consistent (laws := laws) (mat := mat) (A := A) hA ρ (idsE (S := S) []) (idsE []) Y
        (natOne_idsE _) (natOne_idsE _) ℓY hY
      have hU := T.heq_unitL_sandwich_nil (hreaders := hreaders) laws hA hT ρ Y _ hc
      have hf : bandFront [] tX [] = tX := by simp [bandFront]
      exact Iff.of_eq (congrArg (· ≠ 0) ((stationRow_eq_of_heq_unitL₂ ρ (List.append_nil u)
        (by simp) _ Y _ ℓY hU _ hw c).trans (stationRow_tw_congr ρ Y ℓY hf _ htX c)))
  | x :: X, ρ, tL, tRr, htL, htR, c, hY, hl, hch, hw => by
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
      have hV : bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X)) =
          [fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x])) ρ),
          M.isLine y.1 := by
        rw [← hf, ← hV]
        exact hl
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
      refine Iff.trans (Iff.of_eq (congrArg (· ≠ 0) ((stationRow_tw_congr ρ _ _ hf hw hw₁ c).trans
        ((stationRow_id_gate hA ρ hQ _ _ hc _ hw₁ c).trans
        (stationRow_crossBand_step ML hA hT ρ (Expr.id _) (idsE (S := S) (bandLeftW fa (x :: X)))
          (idsE (bandLeftW fa X)) (idsE (bandRightW fb X)) (idsE (bandRightW fb (x :: X))) Y hQ
          (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) (natOne_idsE _) _
          (compLab_consistent ρ _ _ _ _ (id_consistent_one ρ _)
            ((castSourceLab_consistent_iff ρ hQ _ _).mpr hc)) _ rfl i j _ htX' hl' c _ hc₂ hw₁))))) ?_
      exact (map_ne_zero_iff_of_injOn _
        (wrapMap_id_injOn hA hT hR hrow ρ (fa x) (fb x) i j _ htX' _ hl' c _ hc₂)
        (stationRow_mem_stationSpace hA _ _ _ _ htX' _)).trans
        (stationRow_bandIds_ne_zero_iff hA hT hR hrow Y ℓY tX htX X (leftLift T.σ [fb x] ρ) tL tRr
          htL' htR _ hY' (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 htX')


set_option maxHeartbeats 3200000 in
/-- **(14.wrap) at a wrap of a disc by a string through a gate** (Lemma 14.51, applied once for each letter from the
outside in): let the term of the wrap be a gate `G` followed by the identities of the string `x :: X` and of its dual
around the term `Y` of the wrapped disc, the source read along `h`. At consistent labels, the letters of the front
being lines and the matchings of the right letters defined along the way, when the gate covers the readers of its
output that read the outer letter at its number `i` moved back by the list of `Y` and the dual letter at its number `j`,
the value of the wrap at the station `c` does not vanish exactly when the value of `Y` (at its labels read off those of
the wrap) at its lift past the right letters and the station reached through their matchings does not. -/
theorem stationRow_crossBand_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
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
    (hgate : ∃ Z, R.selOn laws _ (WrapSelP T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1)) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G μ.2.1 1 1 * Z) =
      R.selOn laws _ (WrapSelP T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1)))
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
  refine (map_ne_zero_iff_of_injOn _
    (wrapMap_injOn_of_range hA hT hR ρ (fa x) (fb x) i j _ htX' _ _ ?_ hl' hrow c _ hc₂)
    (stationRow_mem_stationSpace hA _ _ _ _ htX' _)).trans
    (stationRow_bandIds_ne_zero_iff hA hT hR hrow Y _ tX htX X (leftLift T.σ [fb x] ρ) tL tRr
      htL htR _ hY' (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 htX')
  have hg' : Expr.top (Expr.tensor (idsE (S := S) (bandLeftW fa X))
      (Expr.tensor Y (idsE (bandRightW fb X)) : Expr S (u ++ bandRightW fb X) (w ++ bandRightW fb X)))
      (bandWLab (b := fb x) (laws := laws) (mat := mat) (A := A) T act ρ _ _ Y (natOne_idsE _) (natOne_idsE _)
        (castSourceLabInv h _ μ.2.2).2.2.2.1) = Expr.top Y (castSourceLabInv h _ μ.2.2).2.2.2.1 := hg
  rw [hg']
  exact hgate

end Ids

end SymPlGH.Paper.StepsDiscs
