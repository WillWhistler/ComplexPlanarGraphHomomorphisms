module

public import SymPlGH.Paper.Section14WrapRuleIsland
public import SymPlGH.Paper.Section14Rule1Lemma

/-!
# Lemma 14.51 (Rule 2: a wrap) at the wraps of the cores of islands

A construction (C2) wraps a disc `Δ'` by one factor: `T_Δ = (1_{fa} ⊗ T_{Δ'} ⊗ 1_{da}) ∘ gate`. At the labels that
the tuple gives the new nodes (the list `1` at the identities of the two ends of the letter, the products of the lists
below them at the tensor products and the composite, `wrapLabels`), the value of `Δ` at a station is `Ω` of the value
of `Δ'` at the image of the station under the matching of the letter at its right end, whatever the labels of `Δ'`
and of the gate (`rule2_station`).

* `onesL`, `lcn_onesL`: the list `1` at every node of an expression without readers, consistent at every right lift;
* `gateLabels`: **the labels of the gate** of a wrap, the list `1` at every node (the gate has no readers), consistent
  at every right lift (`gateLabels_consistent`);
* `lemma_14_51`: **Lemma 14.51** at the wraps of the route (the word subdivisions of the cores of its islands, the
  gate the cup of the letter beside the port with the crossings of the letter with the strands of the port): the value
  formula, the injectivity of `Ω` at the labels of the gate on the space `𝓜` of the station where `x = g_{Δ'}(x')`,
  and the finite list of the maps `Ω`.

The lemma at the wraps of the family of discs of `D⁺` is `lemma_14_51_printed` (Section14Rule2Printed), from
`lemma_14_51` at the island cores of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Rule 2 at the labels of the tuple -/

section Wrap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **The labels of a wrap**: the labels `ℓg` of the gate and `μX` of the wrapped disc, the list `1` at the
identities of the two ends of the letter, and at the two tensor products and the composite the products of the lists
below them. -/
def wrapLabels (ρ : H) {P uX wX : List (Fin n)} (fa da : Fin n) (gate : Expr S P ([fa] ++ (uX ++ [da])))
    (X : Expr S uX wX) (ℓg : Expr.Labels R.Perms readers gate) (μX : Expr.Labels R.Perms readers X) :
    Expr.Labels R.Perms readers (Expr.comp gate (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor X (Expr.id [da])))) :=
  ((1 : R.Perms) * act (nodeTwist T.σ [fa] [fa] (leftLift T.σ (wX ++ [da]) ρ))
        (Expr.top X μX * act (nodeTwist T.σ uX wX (leftLift T.σ [da] ρ)) (1 : R.Perms)) *
      act (nodeTwist T.σ ([fa] ++ (uX ++ [da])) ([fa] ++ (wX ++ [da])) ρ) (Expr.top gate ℓg),
    ℓg, ((1 : R.Perms) * act (nodeTwist T.σ [fa] [fa] (leftLift T.σ (wX ++ [da]) ρ))
        (Expr.top X μX * act (nodeTwist T.σ uX wX (leftLift T.σ [da] ρ)) (1 : R.Perms)),
      (1 : R.Perms), (Expr.top X μX * act (nodeTwist T.σ uX wX (leftLift T.σ [da] ρ)) (1 : R.Perms), μX,
        (1 : R.Perms))))

variable {ML T mat A readers hreaders act}

/-- The value of a term at labels that are not consistent is zero. -/
theorem typedVal_eq_zero_of_not_consistent (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (lin ρ : H)
    {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) (h : R.Perms) (s : H)
    (hn : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ D μ) :
    T.typedVal laws mat A readers hreaders lin ρ D μ h s = 0 := by
  have h0 : T.unitL laws mat A readers hreaders ρ D μ = 0 := by
    change atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ D μ) = 0
    rw [R.liftTerm_eq_zero_of_not_consistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
      (fun w b d g => wordPassageAt_twist hT hA w b d g)
      (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) ρ D μ hn]
    ext p q
    simp [atUnit]
  unfold LiftedLetters.typedVal
  rw [h0, Matrix.zero_mul]
  rfl

/-- The local matrix of the zero map is zero. -/
theorem lmatM_zero {u v : List (Fin R.letters)} :
    ML.lmatM (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
  funext p r
  unfold MultLines.lmatM MultLines.basisRow
  have h0 : ∀ y : R.Reg × WordIdx R.letterDim u → L.K,
      (0 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) *ᵥ y =
        (0 : L.K) • (0 : R.Reg × WordIdx R.letterDim v → L.K) := fun y => by
    rw [Matrix.zero_mulVec, zero_smul]
  simp only [h0, ML.basisCoef_smul, zero_mul]
  split_ifs <;> rfl

/-- **Rule 2 at the labels of the tuple** (Lemma 14.51): at the labels `wrapLabels` of the wrap, for all labels `ℓg`
of the gate and `μX` of the wrapped disc, the front a string of numbered letters, at every station `c` and its image
`c₂` under the matching of the letter at its right end, `val_Δ(z, c) = Ω(val_{Δ'}(z, c₂))`. -/
theorem rule2_station (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {P uX wX : List (Fin n)}
    (fa da : Fin n) (gate : Expr S P ([fa] ++ (uX ++ [da]))) (X : Expr S uX wX)
    (ℓg : Expr.Labels R.Perms readers gate) (μX : Expr.Labels R.Perms readers X)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hfront : ∀ x ∈ [fa] ++ (wX ++ [da]), ∀ l, M.isLine (T.lo l x))
    (c c₂ : Fin M.blocks) (hc₂ : M.leftOf [wrapSlot T readers hreaders (leftLift T.σ [da] ρ) da j] c = some c₂) :
    stationRow ML T mat A readers hreaders ρ
        (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))))
        (wrapLabels T readers act ρ fa da gate X ℓg μX)
        ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (wrapFront_letters readers fa da i j tX htX) c =
      wrapMap ML T mat A readers hreaders
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ gate ℓg 1 1))
        ρ (leftLift T.σ (wX ++ [da]) ρ) (Expr.top X μX) fa da uX i j c c₂
        (stationRow ML T mat A readers hreaders (leftLift T.σ [da] ρ) X μX tX htX c₂) := by
  have hfront' : TSel.letters ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) = [fa] ++ (wX ++ [da]) :=
    wrapFront_letters readers fa da i j tX htX
  by_cases hX : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [da] ρ) X μX
  · by_cases hg : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ gate ℓg
    · have hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))))
          (wrapLabels T readers act ρ fa da gate X ℓg μX) :=
        ⟨hg, ⟨rfl, ⟨hX, rfl, rfl⟩, rfl⟩, rfl⟩
      exact rule2 hA hT ρ fa da gate X _ hc i j tX htX
        (selWord_isLine _ _ fun x hx l => hfront x (hfront' ▸ hx) l) c c₂ hc₂
    · rw [stationRow_eq_zero_of_not_consistent hA hT ρ
          (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))))
          (wrapLabels T readers act ρ fa da gate X ℓg μX) _ _ c (fun hc => hg hc.1),
        typedVal_eq_zero_of_not_consistent hA hT _ ρ gate ℓg 1 1 hg, lmatM_zero]
      funext p o q
      rw [wrapMap_apply]
      simp [MoritaLines.compP]
  · rw [stationRow_eq_zero_of_not_consistent hA hT ρ
        (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))))
        (wrapLabels T readers act ρ fa da gate X ℓg μX) _ _ c (fun hc => hX hc.2.1.2.1.1),
      stationRow_eq_zero_of_not_consistent hA hT _ X μX tX htX c₂ hX, map_zero]

end Wrap

/-! ## The labels of an expression without readers -/

section Ones

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] (readers : Fin n → ℕ)

/-- **The labels `1` of an expression without readers**: the list `1` at every node. -/
def onesL : ∀ {u v : List (Fin n)} (e : Expr S u v), SymPlGH.Record.Direct.ForcedBy (fun _ => True) e →
    Expr.Labels G readers e
  | _, _, .coupon _, _ => (1 : G)
  | _, _, .id _, _ => (1 : G)
  | _, _, .read _, h => absurd h id
  | _, _, .comp f g, h => ((1 : G), onesL f h.1, onesL g h.2)
  | _, _, .tensor f g, h => ((1 : G), onesL f h.1, onesL g h.2)

theorem top_onesL : ∀ {u v : List (Fin n)} (e : Expr S u v) (h : SymPlGH.Record.Direct.ForcedBy (fun _ => True) e),
    Expr.top e (onesL (G := G) readers e h) = 1
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => absurd h id
  | _, _, .comp _ _, _ => rfl
  | _, _, .tensor _ _, _ => rfl

variable {readers}

theorem forcedBy_cast_iff {good : Fin S.coupons → Prop} {a b u v : List (Fin n)} (ha : a = u) (hb : b = v)
    (e : Expr S a b) :
    SymPlGH.Record.Direct.ForcedBy good (hb ▸ ha ▸ e : Expr S u v) ↔ SymPlGH.Record.Direct.ForcedBy good e := by
  subst ha hb
  rfl

/-- An expression without readers has none after a renaming of its coupons. -/
theorem forcedTrue_mapSig {S' : CouponSignature n} (g : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (g k) = S.input k) (hout : ∀ k, S'.output (g k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), SymPlGH.Record.Direct.ForcedBy (fun _ => True) e →
      SymPlGH.Record.Direct.ForcedBy (fun _ => True) (Expr.mapSig g hin hout e)
  | _, _, .coupon k, _ => by
      simp only [Expr.mapSig]
      rw [forcedBy_cast_iff]
      trivial
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => absurd h id
  | _, _, .comp f f', h => ⟨forcedTrue_mapSig g hin hout f h.1, forcedTrue_mapSig g hin hout f' h.2⟩
  | _, _, .tensor f f', h => ⟨forcedTrue_mapSig g hin hout f h.1, forcedTrue_mapSig g hin hout f' h.2⟩

/-- A law of the coupons implies `True`. -/
theorem forcedTrue_of : ∀ {good : Fin S.coupons → Prop} {u v : List (Fin n)} (e : Expr S u v),
    SymPlGH.Record.Direct.ForcedBy good e → SymPlGH.Record.Direct.ForcedBy (fun _ => True) e
  | _, _, _, .coupon _, _ => trivial
  | _, _, _, .id _, _ => trivial
  | _, _, _, .read _, h => absurd h id
  | _, _, _, .comp f g, h => ⟨forcedTrue_of f h.1, forcedTrue_of g h.2⟩
  | _, _, _, .tensor f g, h => ⟨forcedTrue_of f h.1, forcedTrue_of g h.2⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {H : Type} [Group H]
  {dim : Fin n → ℕ} {σ : Fin n → H} {P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K} {B : H → Matrix R.Reg R.Reg L.K}
  {act : H → R.Perms → R.Perms}

/-- **The labels `1` of an expression without readers are consistent at every right lift**, when the lifts fix the
list `1`. -/
theorem lcn_onesL (hact : ∀ t, act t 1 = 1) : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (h : SymPlGH.Record.Direct.ForcedBy (fun _ => True) e),
    R.LiftConsistentNode laws dim σ P mat B act readers ρ e (onesL readers e h)
  | _, _, _, .coupon _, _ => fun _ => rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, h => absurd h id
  | ρ, _, _, .comp f g, h => by
      refine ⟨lcn_onesL hact ρ f h.1, lcn_onesL hact ρ g h.2, ?_⟩
      change (1 : R.Perms) = Expr.top g (onesL readers g h.2) * act _ (Expr.top f (onesL readers f h.1))
      rw [top_onesL, top_onesL, hact, mul_one]
  | ρ, _, _, .tensor (v' := v') f g, h => by
      refine ⟨lcn_onesL hact (leftLift σ v' ρ) f h.1, lcn_onesL hact ρ g h.2, ?_⟩
      change (1 : R.Perms) = Expr.top f (onesL readers f h.1) * act _ (Expr.top g (onesL readers g h.2))
      rw [top_onesL, top_onesL, hact, mul_one]

end Ones

/-! ## Lemma 14.51 at the wraps of the route -/

section Island

open SymPlGH SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)


/-- **The labels of the gate of a wrap**: the list `1` at every node. The gate, the cup of the letter beside the port
with the crossings of the letter with the strands of the port, has no readers. -/
def gateLabels (readers : Fin (2 * κ.names.length) → ℕ) (a : Fin (C.datum f conj).letters)
    (Q : List (Fin (C.datum f conj).letters)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)) :=
  onesL readers _ (forcedTrue_mapSig _ _ _ _ (forcedTrue_of _ (D.gateForced a Q)))

/-- **The labels of the gate of a wrap are consistent at every right lift.** -/
theorem gateLabels_consistent {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hTw : TwistLaws (TD.datum f conj) B act) (readers : Fin (2 * κ.names.length) → ℕ)
    (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) (ρ : Equiv.Perm V) :
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) (gateLabels D readers a Q) :=
  lcn_onesL (fun t => RecordDatum.act_one_right laws hTw t) ρ _ _

/-- **The clauses of Lemma 14.51** at the matched pair `(a, Q)`: the value formula at every station, whatever the labels
of the gate and of the wrapped disc; the injectivity of `Ω` at the labels of the gate on the space `𝓜` of the station
where `x = g_{Δ'}(x')`; and the finite list of the maps `Ω`. -/
abbrev Rule2Clauses (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
    (readers : Fin (2 * κ.names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (a : Fin (C.datum f conj).letters)
    (Q : List (Fin (C.datum f conj).letters)) : Prop :=
  (∀ (ρ : Equiv.Perm V) {wX : List (Fin (C.datum f conj).letters)}
    (X : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).withMirrors.signature (D.nextPort a Q) wX)
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)))
    (μX : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers X)
    (i : Fin (readers (D.far a))) (j : Fin (readers (D.dualL a))) (tX : TSel readers) (htX : tX.letters = wX),
    (∀ x ∈ [D.far a] ++ (wX ++ [D.dualL a]), ∀ l, M.isLine ((routeLifted TD f conj s).lo l x)) →
    ∀ (c c₂ : Fin M.blocks), M.leftOf [wrapSlot (routeLifted TD f conj s) readers hreaders
      (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.dualL a) j] c = some c₂ →
    stationRow ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.comp ((C.datum f conj).toMirrors (D.gate a Q))
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [D.far a])
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor X (SymPlGH.Evaluation.Odd.Record.Expr.id [D.dualL a]))))
        (wrapLabels (routeLifted TD f conj s) readers act ρ (D.far a) (D.dualL a)
          ((C.datum f conj).toMirrors (D.gate a Q)) X ℓg μX)
        ([⟨D.far a, i⟩] ++ (tX ++ [⟨D.dualL a, j⟩])) (wrapFront_letters readers (D.far a) (D.dualL a) i j tX htX) c =
      wrapMap ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders
        (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders
          (leftLift (routeLifted TD f conj s).σ Q ρ * 1) ρ ((C.datum f conj).toMirrors (D.gate a Q)) ℓg 1 1))
        ρ (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)
        (SymPlGH.Evaluation.Odd.Record.Expr.top X μX) (D.far a) (D.dualL a) (D.nextPort a Q) i j c c₂
        (stationRow ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders
          (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) X μX tX htX c₂)) ∧
  (∀ (ρ : Equiv.Perm V) {wX : List (Fin (C.datum f conj).letters)} (i : Fin (readers (D.far a)))
      (j : Fin (readers (D.dualL a))) (tX : TSel readers) (htX : tX.letters = wX) (g : (TD.datum f conj).Perms),
    (finCongr (hreaders (leftLift (routeLifted TD f conj s).σ [D.far a]
        (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a))
      ((TD.datum f conj).readerAct g⁻¹ ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [D.far a]
        (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a))
        (finCongr (hreaders (leftLift (routeLifted TD f conj s).σ [D.far a]
          (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a)).symm i))).val = j.val →
    (∀ x ∈ [D.far a] ++ (wX ++ [D.dualL a]), ∀ l, M.isLine ((routeLifted TD f conj s).lo l x)) →
    ∀ (c c₂ : Fin M.blocks), M.leftOf [wrapSlot (routeLifted TD f conj s) readers hreaders
      (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.dualL a) j] c = some c₂ →
    Set.InjOn (wrapMap ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders
        (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders
          (leftLift (routeLifted TD f conj s).σ Q ρ * 1) ρ ((C.datum f conj).toMirrors (D.gate a Q))
          (gateLabels D readers a Q) 1 1))
        ρ (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ) g (D.far a) (D.dualL a) (D.nextPort a Q) i j c
        c₂)
      (stationSpace ML (routeLifted TD f conj s) B readers hreaders
        (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.nextPort a Q) wX tX htX g c₂)) ∧
  (Set.range fun p : Equiv.Perm V × SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)) × Equiv.Perm V × (TD.datum f conj).Perms ×
      Fin (readers (D.far a)) × Fin (readers (D.dualL a)) × Fin M.blocks × Fin M.blocks =>
    wrapMap ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders
      (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders
        (leftLift (routeLifted TD f conj s).σ Q p.1 * 1) p.1 ((C.datum f conj).toMirrors (D.gate a Q)) p.2.1 1 1))
      p.1 p.2.2.1 p.2.2.2.1 (D.far a) (D.dualL a) (D.nextPort a Q) p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2).Finite

include hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim in
/-- **Lemma 14.51 (Rule 2: a wrap)** at the wraps of the route: the disc `Δ` is obtained by (C2) from a disc `Δ'`
(term `X`, port `nextPort a Q`, front `wX` with the numbers `tX`) and the factor of a matched pair `(a, Q)` of a strip
of an island core, its letter entering at the left end of the front as `far a` with the number `i` and leaving at the
right end as `dualL a` with the number `j`; the gate is the cup of the letter beside the port with the crossings of
the letter with the strands of the port. Then:

1. at the labels of the tuple (`wrapLabels`: whatever the labels `ℓg` of the gate and `μX` of `Δ'`), the front a
   string of numbered letters, at every station `c` and its image `c₂` under the matching of the letter at its right
   end, `val_Δ(z, c) = Ω(val_{Δ'}(z, c₂))`, `Ω = wrapMap …` linear, determined by the gate, the two numbers, the port
   with its list `g_{Δ'}`, the offsets and the stations;
2. `Ω`, at the labels of the gate (`gateLabels`: the list `1` at every node, the gate having no readers), is injective
   on the space `𝓜` of the station where `x = g_{Δ'}(x')`: the number `i` of the far end moved back by the list `g` of
   `Δ'` is the number `j` of the dual end;
3. the maps `Ω` of the factor come from a finite list: as the offsets, the labels of the gate, the list, the two
   numbers and the stations vary, they take finitely many values. -/
theorem lemma_14_51
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (hold : ∀ a, D.good a → (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters)
    (hlineG : ∀ a, D.good a → ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))
    (hlineG' : ∀ a, D.good a → ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))))
    (hTw : TwistLaws (TD.datum f conj) B act)
    (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
    (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) (hgood : D.StripGood a Q) :
    Rule2Clauses D act readers hreaders ML a Q := by
  refine ⟨fun ρ wX X ℓg μX i j tX htX hfront c c₂ hc₂ => ?_,
    fun ρ wX i j tX htX g hdiag hfront c c₂ hc₂ => ?_, ?_⟩
  rotate_left 2
  · have h1 : Finite (Equiv.Perm V) := inferInstance
    have h2 : Fintype (TD.datum f conj).Perms := inferInstance
    have h3 : Fintype (SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
        ((C.datum f conj).toMirrors (D.gate a Q))) :=
      SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype readers _
    exact Set.finite_range _
  · exact rule2_station hTw hT ρ (D.far a) (D.dualL a) _ X ℓg μX i j tX htX hfront c c₂ hc₂
  · have hfront' : TSel.letters ([⟨D.far a, i⟩] ++ (tX ++ [⟨D.dualL a, j⟩])) = [D.far a] ++ (wX ++ [D.dualL a]) :=
      wrapFront_letters readers (D.far a) (D.dualL a) i j tX htX
    exact wrapMap_injOn_island D hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim ML hrow hold hlineG
      hlineG' hTw hT hR ρ a Q hgood (gateLabels D readers a Q) (gateLabels_consistent D hTw readers a Q ρ) i j tX htX g
      hdiag
      (selWord_isLine _ _ fun x hx l => hfront x (hfront' ▸ hx) l) c c₂ hc₂

end Island

end SymPlGH.Paper.StepsDiscs
