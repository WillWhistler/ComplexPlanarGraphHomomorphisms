module

public import SymPlGH.Paper.Section14WrapCrossBandRows

/-!
# The expansion of a crossing wrap by a string regrouped as a gate (Lemma 14.51)

The expansion of a crossing wrap by a string `Y` (`wrapYE`) is the identity of the port beside the cups of `Y`, then
the crossings beside the identities of `Y^∨`, then the identities of `Y` and `Y^∨` around the wrapped disc. At the lifts
it is the gate `wrapYGate` (the first two maps) followed by the identities around the wrapped disc, at the labels
`wrapYLab` (`stationRow_wrapYE_regroup`), so (14.wrap) along the string applies to it
(`stationRow_wrapYE_ne_zero_iff`).

* `wrapYE`, `wrapYGate`, `castCompLab`, `wrapYLab`: the expansion, its gate and the regrouped labels;
* `stationRow_comp_assoc`, `stationRow_castComp`: regrouping a composite at the lifts;
* `stationRow_crossBand_ne_zero_iff_rowsOnQ`: the band lemma for a gate whose output is read along an equality;
* `stationRow_wrapYE_ne_zero_iff`: **(14.wrap) at the expansion of a crossing wrap by a string**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The expansion of a crossing wrap by a string**: the identity `eP` of the port beside the cups `cupE` of the
string, read on the string and its dual along `h₁`, then the crossings `chiE` beside the identities `IR` of the dual
string, then the identities `IL` of the string and `IR` of its dual around the wrapped disc `ed`. -/
abbrev wrapYE {wP wP' Lw Rd Cw up vd : List (Fin n)} (eP : OExpr S wP wP') (cupE : OExpr S [] Cw)
    (IL : OExpr S Lw Lw) (IR : OExpr S Rd Rd) (chiE : OExpr S (wP' ++ Lw) (Lw ++ up)) (ed : OExpr S up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) : OExpr S (wP ++ []) (Lw ++ (vd ++ Rd)) :=
  Expr.comp (Expr.tensor eP cupE)
    (castSource h₁ (Expr.comp (Expr.tensor chiE IR)
      (castSource (List.append_assoc Lw up Rd).symm (Expr.tensor IL (Expr.tensor ed IR)))))

/-- **The gate of the expansion of a crossing wrap by a string**: the identity of the port beside the cups of the
string, then the crossings beside the identities of the dual string. -/
abbrev wrapYGate {wP wP' Lw Rd Cw up : List (Fin n)} (eP : OExpr S wP wP') (cupE : OExpr S [] Cw)
    (IR : OExpr S Rd Rd) (chiE : OExpr S (wP' ++ Lw) (Lw ++ up)) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) :
    OExpr S (wP ++ []) ((Lw ++ up) ++ Rd) :=
  Expr.comp (Expr.tensor eP cupE) (castSource h₁ (Expr.tensor chiE IR))

/-- An expression with its target read along an equality of words. -/
def bandCastOut {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) : Expr S u v' := h ▸ e

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- The labels of a cast composite read on the composite with the cast on its first arm. -/
def castCompLab {u u' v w : List (Fin n)} (h : u = u') (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) :
    Expr.Labels R.Perms readers (Expr.comp (SymPlGH.Record.Direct.castSource h f) g) := by
  subst h
  exact ℓ

/-- **A composite after a cast composite is the composite with the cast on the first arm**, at the labels read along:
the same value at a station and the same consistency. -/
theorem stationRow_castComp (ρ : H) {P u u' v w : List (Fin n)} (F : Expr S P u') (h : u = u') (f : Expr S u v)
    (g : Expr S v w) (μ : Expr.Labels R.Perms readers
      (Expr.comp F (SymPlGH.Record.Direct.castSource h (Expr.comp f g))))
    (tw : TSel readers) (hw : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp F (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) μ
        tw hw c =
      stationRow ML T mat A readers hreaders ρ (Expr.comp F (Expr.comp (SymPlGH.Record.Direct.castSource h f) g))
        (μ.1, μ.2.1, castCompLab h f g μ.2.2) tw hw c ∧
    (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.comp F (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) μ ↔
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.comp F (Expr.comp (SymPlGH.Record.Direct.castSource h f) g)) (μ.1, μ.2.1, castCompLab h f g μ.2.2)) := by
  subst h
  exact ⟨rfl, Iff.rfl⟩

/-- **Regrouping a composite does not change its value at a station**, at consistent labels. -/
theorem stationRow_comp_assoc (hA : TwistLaws R A act) (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q)
    (G₂ : Expr S Q Mw) (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ)
    (tw : TSel readers) (hw : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp G₁ (Expr.comp G₂ W)) μ tw hw c =
      stationRow ML T mat A readers hreaders ρ (Expr.comp (Expr.comp G₁ G₂) W)
        (assocLabels T readers act ρ G₁ G₂ W μ) tw hw c := by
  unfold stationRow
  rw [typedVal_assoc hA _ ρ G₁ G₂ W μ hc]

section Ids

variable {ι : Type} {fa fb : ι → Fin n}

/-- The labels of a gate followed by a map, with the target of the gate and the source of the map read along an
equality of words. -/
def castGateLab {P Qw Q' U w : List (Fin n)} (hQ : Qw = Q') (h : U = Qw) (G : Expr S P Qw) (W : Expr S U w)
    (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h W))) :
    Expr.Labels R.Perms readers (Expr.comp (bandCastOut hQ G) (SymPlGH.Record.Direct.castSource (h.trans hQ) W)) := by
  subst hQ
  exact μ

/-- **A gate followed by a map, read along an equality of the middle words**: the same value at a station and the
same consistency. -/
theorem stationRow_castGate (ρ : H) {P Qw Q' U w : List (Fin n)} (hQ : Qw = Q') (h : U = Qw) (G : Expr S P Qw)
    (W : Expr S U w) (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h W)))
    (tw : TSel readers) (hw : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp G (SymPlGH.Record.Direct.castSource h W)) μ tw hw c =
      stationRow ML T mat A readers hreaders ρ
        (Expr.comp (bandCastOut hQ G) (SymPlGH.Record.Direct.castSource (h.trans hQ) W)) (castGateLab hQ h G W μ) tw hw c ∧
    (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.comp G (SymPlGH.Record.Direct.castSource h W)) μ ↔
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.comp (bandCastOut hQ G) (SymPlGH.Record.Direct.castSource (h.trans hQ) W)) (castGateLab hQ h G W μ)) := by
  subst hQ
  exact ⟨rfl, Iff.rfl⟩
variable (T act) in
/-- **The labels of the expansion of a crossing wrap by a string regrouped as its gate followed by the identities of
the string around the wrapped disc**, the target of the gate and the source of the identities read on the regrouped
word along `hQ`. -/
def wrapYLab (ρ : H) {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁)) :
    Expr.Labels R.Perms readers (Expr.comp (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁))
      (SymPlGH.Record.Direct.castSource
        ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ)
        (bandIdsE fa fb (x :: X) Y))) :=
  castGateLab hQ (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm _ (bandIdsE fa fb (x :: X) Y) (assocLabels T readers act ρ _ _
    (SymPlGH.Record.Direct.castSource (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm (bandIdsE fa fb (x :: X) Y)) (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2))

set_option maxHeartbeats 3200000 in
/-- **(14.wrap) at the expansion of a crossing wrap by a string** (Lemma 14.51, applied once for each letter from the
outside in): the expansion `wrapYE` of a crossing wrap by the string `x :: X` is, at the lifts, its gate followed by
the identities of the string around the wrapped disc; under the hypotheses of
`stationRow_crossBand_ne_zero_iff_rowsOn` for this gate at the regrouped labels `wrapYLab`, the value of the wrap at
the station `c` does not vanish exactly when the value of the wrapped disc at its lift past the right letters and the
station reached through their matchings does not. -/
theorem stationRow_wrapYE_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (ρ : H)
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u)) (Y : Expr S u w)
    (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁) μ)
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (tL tRr : TSel readers) (htL : tL.letters = bandLeftW fa X)
    (htR : tRr.letters = X.map fb) (tX : TSel readers) (htX : tX.letters = w) (c : Fin M.blocks)
    (hl : ∀ y ∈ T.selWord readers hreaders (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr))
      (leftLift T.σ (bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) ρ), M.isLine y.1)
    (hch : BandChain T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c)
    (Q : SelWord R → Prop)
    (hgate : ∃ Z, R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ) (bandIdsE fa fb (x :: X) Y)
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1) Q) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ (wP ++ []) ρ * 1) ρ
          (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁))
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.1 1 1 * Z) =
      R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
          (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j
          (Expr.top Y (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ) (bandIdsE fa fb (x :: X) Y)
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1) Q))
    (hsupp : ∀ hw' : (bandFront tL tX tRr).letters = bandLeftW fa X ++ (w ++ bandRightW fb X),
      rowsOn M Q (stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) (bandIdsE fa fb X Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb (leftLift T.σ [fb x] ρ) X Y
            (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ) (bandIdsE fa fb (x :: X) Y)
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1) (bandFront tL tX tRr) hw'
          (bandNextStation T readers hreaders ρ ⟨fb x, j⟩ c)) =
        stationRow ML T mat A readers hreaders (leftLift T.σ [fb x] ρ) (bandIdsE fa fb X Y)
          (bandIdsLab (laws := laws) (mat := mat) (A := A) T act fa fb (leftLift T.σ [fb x] ρ) X Y
            (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ) (bandIdsE fa fb (x :: X) Y)
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1) (bandFront tL tX tRr) hw'
          (bandNextStation T readers hreaders ρ ⟨fb x, j⟩ c))
    (hw : (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)).letters =
      bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) :
    stationRow ML T mat A readers hreaders ρ
        (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁) μ
        (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)) hw c ≠ 0 ↔
      stationRow ML T mat A readers hreaders (bandInLift T readers (⟨fb x, j⟩ :: tRr) ρ) Y
        (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ) (bandIdsE fa fb (x :: X) Y)
          (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1 tX htX (bandInStation T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c) ≠ 0 := by
  have e1 := stationRow_castComp (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ (Expr.tensor eP cupE) h₁
    (Expr.tensor chiE (idsE (bandRightW fb (x :: X))))
    (SymPlGH.Record.Direct.castSource (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm
      (bandIdsE fa fb (x :: X) Y)) μ _ hw c
  have hc1 := e1.2.mp hc
  have e2 := stationRow_comp_assoc (ML := ML) (hreaders := hreaders) hA ρ _ _ _ _ hc1 _ hw c
  have hc2 := assocLabels_consistent ρ _ _ _ _ hc1
  have e3 := stationRow_castGate (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ hQ
    (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm
    (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁) (bandIdsE fa fb (x :: X) Y)
    (assocLabels T readers act ρ _ _ _ (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)) _ hw c
  have hc3 := e3.2.mp hc2
  refine Iff.trans (Iff.of_eq (congrArg (· ≠ 0) (e1.1.trans (e2.trans e3.1)))) ?_
  exact stationRow_crossBand_ne_zero_iff_rowsOn hA hT hR hrow ρ x X _ Y _ _ hc3 i j tL tRr htL htR tX htX c hl hch Q
    hgate hsupp hw

end Ids

end SymPlGH.Paper.StepsDiscs
