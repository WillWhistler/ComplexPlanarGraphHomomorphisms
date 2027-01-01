module

public import SymPlGH.Paper.Section14PlusDiscHval
public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# Rule 1 at the discs of `D⁺` with the readers at given coordinates replaced by identities (proof of Lemma 14.36)

The value of a disc sums the summands of the colour wires inside it as the components of one vector (Section 14.10,
'The value at a station'): the readers at the colour turns of the expansion `e'` of the term of a disc are replaced by
identities (`dropReads`), with the labels read down by `dropLab`. Replacing readers keeps the composite and the tensor
products of the expansion, with the coordinates of the two factors shifted (`dropReads_comp`), so Rule 1 holds at the
expression with the readers replaced just as at `e'` (Lemma 14.50, at every set `Q` of coordinates):

* `plusDisc_rule1_drop`: the value of a disc (C1) of `D⁺` at the expansion with the readers at `Q` replaced, in the
  form of Rule 1, at every labelling of that expression;
* `plusDisc_rule1_dropLab`: the same at the labels `dropLab Q e' μ` read down from a labelling `μ` of `e'`;
* `plusDisc_c1_hval_drop`: the value in the form of a shape (the hypothesis `hval` of the part of the discs).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section DropMap

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

theorem dropReads_castWords (Q : ℕ → Bool) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S a b) :
    dropReads Q (hb ▸ ha ▸ e : Expr S u v) = hb ▸ ha ▸ dropReads Q e := by
  subst ha hb
  rfl

/-- **Replacing readers commutes with a map of coupon types.** -/
theorem mapSig_dropReads (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v),
      Expr.mapSig f hin hout (dropReads Q e) = dropReads Q (Expr.mapSig f hin hout e)
  | Q, _, _, .coupon k => by
      change (hout k ▸ hin k ▸ Expr.coupon (f k) : Expr S' _ _) = dropReads Q (hout k ▸ hin k ▸ Expr.coupon (f k))
      rw [dropReads_castWords]
      rfl
  | _, _, _, .id _ => rfl
  | Q, _, _, .read a => by
      change Expr.mapSig f hin hout (readOrId (Q 1) a) = readOrId (Q 1) a
      cases Q 1 <;> rfl
  | Q, _, _, .comp e e' => by
      change Expr.comp (Expr.mapSig f hin hout (dropReads (fun i => Q (i + 1)) e))
          (Expr.mapSig f hin hout (dropReads (fun i => Q (i + (1 + Expr.arity e))) e')) =
        Expr.comp (dropReads (fun i => Q (i + 1)) (Expr.mapSig f hin hout e))
          (dropReads (fun i => Q (i + (1 + Expr.arity (Expr.mapSig f hin hout e)))) (Expr.mapSig f hin hout e'))
      rw [Expr.arity_mapSig, mapSig_dropReads f hin hout _ e, mapSig_dropReads f hin hout _ e']
  | Q, _, _, .tensor e e' => by
      change Expr.tensor (Expr.mapSig f hin hout (dropReads (fun i => Q (i + 1)) e))
          (Expr.mapSig f hin hout (dropReads (fun i => Q (i + (1 + Expr.arity e))) e')) =
        Expr.tensor (dropReads (fun i => Q (i + 1)) (Expr.mapSig f hin hout e))
          (dropReads (fun i => Q (i + (1 + Expr.arity (Expr.mapSig f hin hout e)))) (Expr.mapSig f hin hout e'))
      rw [Expr.arity_mapSig, mapSig_dropReads f hin hout _ e, mapSig_dropReads f hin hout _ e']

theorem sigmaLabels_castCoupon (Q : ℕ → Bool) {u v : List (Fin n)} (k : Fin S'.coupons) (ha : S'.input k = u)
    (hb : S'.output k = v) (ℓ : Expr.Labels G readers (hb ▸ ha ▸ Expr.coupon k : Expr S' u v)) :
    (⟨_, ℓ⟩ : Σ x : Expr S' u v, Expr.Labels G readers x) =
      ⟨dropReads Q (hb ▸ ha ▸ Expr.coupon k : Expr S' u v), dropLab Q _ ℓ⟩ := by
  subst ha hb
  rfl

theorem sigmaLabels_comp {u v w : List (Fin n)} {A A' : Expr S u v} {B B' : Expr S v w}
    {a : Expr.Labels G readers A} {a' : Expr.Labels G readers A'} {b : Expr.Labels G readers B}
    {b' : Expr.Labels G readers B'} (g : G)
    (h1 : (⟨A, a⟩ : Σ x : Expr S u v, Expr.Labels G readers x) = ⟨A', a'⟩)
    (h2 : (⟨B, b⟩ : Σ x : Expr S v w, Expr.Labels G readers x) = ⟨B', b'⟩) :
    (⟨Expr.comp A B, (g, a, b)⟩ : Σ x : Expr S u w, Expr.Labels G readers x) = ⟨Expr.comp A' B', (g, a', b')⟩ := by
  cases h1
  cases h2
  rfl

theorem sigmaLabels_tensor {u v u' v' : List (Fin n)} {A A' : Expr S u v} {B B' : Expr S u' v'}
    {a : Expr.Labels G readers A} {a' : Expr.Labels G readers A'} {b : Expr.Labels G readers B}
    {b' : Expr.Labels G readers B'} (g : G)
    (h1 : (⟨A, a⟩ : Σ x : Expr S u v, Expr.Labels G readers x) = ⟨A', a'⟩)
    (h2 : (⟨B, b⟩ : Σ x : Expr S u' v', Expr.Labels G readers x) = ⟨B', b'⟩) :
    (⟨Expr.tensor A B, (g, a, b)⟩ : Σ x : Expr S (u ++ u') (v ++ v'), Expr.Labels G readers x) =
      ⟨Expr.tensor A' B', (g, a', b')⟩ := by
  cases h1
  cases h2
  rfl

theorem sigmaLabels_shift (Q Q' : ℕ → Bool) (hQ : Q = Q') {u v : List (Fin n)} (e : Expr S' u v)
    (ℓ : Expr.Labels G readers e) {x : Σ y : Expr S' u v, Expr.Labels G readers y}
    (h : x = ⟨dropReads Q e, dropLab Q e ℓ⟩) : x = ⟨dropReads Q' e, dropLab Q' e ℓ⟩ := by
  subst hQ
  exact h

/-- **Reading the labels down commutes with a map of coupon types**: the labels carried along the map of the
expression with the readers at `Q` replaced, read down from `ℓ`, are those read down from the labels carried along the
map (as pairs of an expression and its labels, the two expressions being equal by `mapSig_dropReads`). -/
theorem labelsMap_dropLab (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      (⟨_, Expr.labelsMap G readers f hin hout (dropReads Q e) (dropLab Q e ℓ)⟩ :
          Σ x : Expr S' u v, Expr.Labels G readers x) =
        ⟨_, dropLab Q (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ)⟩
  | Q, _, _, .coupon k, ℓ => by
      refine (sigmaLabels_castCoupon (G := G) (readers := readers) Q (f k) (hin k) (hout k)
        (Expr.labelsMap G readers f hin hout (Expr.coupon k) ℓ)).trans ?_
      rfl
  | _, _, _, .id _, _ => rfl
  | Q, _, _, .read a, ℓ => by
      change (⟨Expr.mapSig f hin hout (readOrId (Q 1) a),
          Expr.labelsMap G readers f hin hout (readOrId (Q 1) a) (readOrIdLab (Q 1) a ℓ)⟩ :
          Σ x : Expr S' [a] [a], Expr.Labels G readers x) = ⟨readOrId (Q 1) a, readOrIdLab (Q 1) a ℓ⟩
      cases Q 1 <;> rfl
  | Q, _, _, .comp e e', ℓ =>
      sigmaLabels_comp ℓ.1 (labelsMap_dropLab f hin hout _ e ℓ.2.1)
        (sigmaLabels_shift _ _ (by rw [Expr.arity_mapSig]) _ _ (labelsMap_dropLab f hin hout _ e' ℓ.2.2))
  | Q, _, _, .tensor e e', ℓ =>
      sigmaLabels_tensor ℓ.1 (labelsMap_dropLab f hin hout _ e ℓ.2.1)
        (sigmaLabels_shift _ _ (by rw [Expr.arity_mapSig]) _ _ (labelsMap_dropLab f hin hout _ e' ℓ.2.2))

/-- **Replacing readers commutes with reading an expression in the datum with mirrors.** -/
theorem toMirrors_dropReads {Lp : PlanarCounting.Statement.ExactFieldPresentation} (Rd : RecordDatum Lp)
    (Q : ℕ → Bool) {u v : List (Fin Rd.letters)} (e : Expr Rd.signature u v) :
    Rd.toMirrors (dropReads Q e) = dropReads Q (Rd.toMirrors e) :=
  mapSig_dropReads _ _ _ Q e

/-- **Reading the labels down commutes with reading them in the datum with mirrors** (as pairs of an expression and
its labels, the two expressions being equal by `toMirrors_dropReads`). -/
theorem labelsToMirrors_dropLab {Lp : PlanarCounting.Statement.ExactFieldPresentation} (Rd : RecordDatum Lp)
    (Q : ℕ → Bool) {u v : List (Fin Rd.letters)} (e : Expr Rd.signature u v)
    (ℓ : Expr.Labels Rd.Perms Rd.readerCount e) :
    (⟨_, Rd.labelsToMirrors (dropReads Q e) (dropLab Q e ℓ)⟩ :
        Σ x : Expr Rd.withMirrors.signature u v, Expr.Labels Rd.withMirrors.Perms Rd.withMirrors.readerCount x) =
      ⟨_, dropLab Q (Rd.toMirrors e) (Rd.labelsToMirrors e ℓ)⟩ :=
  labelsMap_dropLab _ _ _ Q e ℓ

/-- **No reader is replaced when `Q` is false at every coordinate of the labels of the expression.** -/
theorem dropReads_eq_self : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v),
    (∀ i, i < Expr.arity e → Q i = false) → dropReads Q e = e
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | Q, _, _, .read a, h => by
      change readOrId (Q 1) a = Expr.read a
      rw [h 1 (show 1 < 2 by decide)]
      rfl
  | Q, _, _, .comp f g, h => by
      change Expr.comp (dropReads _ f) (dropReads _ g) = Expr.comp f g
      have ha : Expr.arity (Expr.comp f g) = 1 + Expr.arity f + Expr.arity g := rfl
      rw [dropReads_eq_self _ f (fun i hi => h _ (by omega)), dropReads_eq_self _ g (fun i hi => h _ (by omega))]
  | Q, _, _, .tensor f g, h => by
      change Expr.tensor (dropReads _ f) (dropReads _ g) = Expr.tensor f g
      have ha : Expr.arity (Expr.tensor f g) = 1 + Expr.arity f + Expr.arity g := rfl
      rw [dropReads_eq_self _ f (fun i hi => h _ (by omega)), dropReads_eq_self _ g (fun i hi => h _ (by omega))]

/-- **No label is read down when `Q` is false at every coordinate of the labels of the expression** (as pairs of an
expression and its labels, the two expressions being equal by `dropReads_eq_self`). -/
theorem dropLab_eq_self : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
    (∀ i, i < Expr.arity e → Q i = false) →
      (⟨dropReads Q e, dropLab Q e ℓ⟩ : Σ x : Expr S u v, Expr.Labels G readers x) = ⟨e, ℓ⟩
  | _, _, _, .coupon _, _, _ => rfl
  | _, _, _, .id _, _, _ => rfl
  | Q, _, _, .read a, ℓ, h => by
      change (⟨readOrId (Q 1) a, readOrIdLab (Q 1) a ℓ⟩ : Σ x : Expr S [a] [a], Expr.Labels G readers x) =
        ⟨Expr.read a, ℓ⟩
      rw [h 1 (show 1 < 2 by decide)]
      rfl
  | Q, _, _, .comp f g, ℓ, h => by
      have ha : Expr.arity (Expr.comp f g) = 1 + Expr.arity f + Expr.arity g := rfl
      exact sigmaLabels_comp ℓ.1 (dropLab_eq_self _ f ℓ.2.1 (fun i hi => h _ (by omega)))
        (dropLab_eq_self _ g ℓ.2.2 (fun i hi => h _ (by omega)))
  | Q, _, _, .tensor f g, ℓ, h => by
      have ha : Expr.arity (Expr.tensor f g) = 1 + Expr.arity f + Expr.arity g := rfl
      exact sigmaLabels_tensor ℓ.1 (dropLab_eq_self _ f ℓ.2.1 (fun i hi => h _ (by omega)))
        (dropLab_eq_self _ g ℓ.2.2 (fun i hi => h _ (by omega)))

end DropMap

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` with the readers at `Q` replaced by identities, in the form of Rule 1**
(Lemma 14.50, in the proof of Lemma 14.36): let the term of the disc `.local p (some l) b` expand to `e'`, with a front
of numbered letters. Then `e'` is the composite of the expansions `eΛ` of `l` and `eb` of the body, and for every set
`Q` of coordinates of the labels of `e'`, at every right offset, station, labelling `μ` of the expression
`dropReads Q e'` and numbers `tw` of the front, the value of the disc on `dropReads Q e'` is `Λ_𝐥` on `eΛ` with the
readers at the coordinates of `Q` inside `eΛ` replaced, at the values of the discs of the body on `eb` with the readers
at the coordinates of `Q` inside `eb` replaced. -/
theorem plusDisc_rule1_drop (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v) (pΛ pb : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws l) = some (⟨u, w, eΛ⟩, pΛ) ∧
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨w, v, eb⟩, pb) ∧
      e' = Expr.comp eΛ eb ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q (Expr.comp eΛ eb)))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (dropReads Q (Expr.comp eΛ eb)))
            ((plusRD X R ex).labelsToMirrors (dropReads Q (Expr.comp eΛ eb)) μ) tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + 1)) eΛ))
            ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + 1)) eΛ) μ.2.1) μ.1
            (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
            (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
              ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2) tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
              (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2) tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2))) := by
  change CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
    (.comp (flatten Cat ws l) (flatten Cat ws (b.term (plusKinds Cat ws)))) = _ at he
  obtain ⟨u₀, w, v₀, eΛ, eb, pΛ, pb, hΛ, hb, hE, -⟩ := expandVars_comp_inv he
  cases hE
  refine ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, rfl, fun Q ρ c μ tw hw => ?_⟩
  exact stationRow_c1_rule1 (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex)
    ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + 1)) eΛ)) b
    ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
    (lemma_14_50_full X R ex _ _ hfront) ρ c μ.1
    ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + 1)) eΛ) μ.2.1)
    ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2) tw hw

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` at the labels read down from a labelling of its expansion, with the readers at
`Q` replaced, in the form of Rule 1** (Lemma 14.50): as `plusDisc_rule1_drop`, at the labels `dropLab Q e' μ` of a
labelling `μ` of `e' = comp eΛ eb`, which are read down on the two factors with the shifted coordinates. -/
theorem plusDisc_rule1_dropLab (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v) (pΛ pb : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws l) = some (⟨u, w, eΛ⟩, pΛ) ∧
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨w, v, eb⟩, pb) ∧
      e' = Expr.comp eΛ eb ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ eb))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (dropReads Q (Expr.comp eΛ eb)))
            ((plusRD X R ex).labelsToMirrors (dropReads Q (Expr.comp eΛ eb)) (dropLab Q (Expr.comp eΛ eb) μ))
            tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + 1)) eΛ))
            ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + 1)) eΛ)
              (dropLab (fun i => Q (i + 1)) eΛ μ.2.1)) μ.1
            (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
            (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
              ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)
                (dropLab (fun i => Q (i + (1 + Expr.arity eΛ))) eb μ.2.2)) tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
              (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)
                  (dropLab (fun i => Q (i + (1 + Expr.arity eΛ))) eb μ.2.2)) tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)
                  (dropLab (fun i => Q (i + (1 + Expr.arity eΛ))) eb μ.2.2)))) := by
  obtain ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, he', h⟩ := plusDisc_rule1_drop X R ex Cat ws p l b he hfront
  exact ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, he', fun Q ρ c μ tw hw => h Q ρ c (dropLab Q (Expr.comp eΛ eb) μ) tw hw⟩

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` with the readers at `Q` replaced, in the form of a shape** (the hypothesis
`hval` of the part of the discs at a disc of Rule 1): at the expansion `comp eΛ eb` of the term of the disc, for every
set `Q` of coordinates, at every right offset, station, labelling of `dropReads Q (comp eΛ eb)` and numbers of the
front, when the map `Λ_𝐥` on `eΛ` with the readers at `Q` replaced is a nonzero multiple of the map `M` of a shape, read
along an equality of the numbers of discs inside, and the values of the discs of the body on `eb` with the readers at
`Q` replaced are the values `ys` of the entries of the row, the value of the disc is a nonzero multiple of `M` at
`ys`. -/
theorem plusDisc_c1_hval_drop (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v),
      e' = Expr.comp eΛ eb ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q (Expr.comp eΛ eb)))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) {h₂ : ℕ}
        (hh : h₂ = (c1FrontOf b ((plusRD X R ex).toMirrors
          (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))).holes)
        (M : MultilinearMap (RingHom.id (routeLetters X).K.K) (fun _ : Fin h₂ => (plusML X R ex).PRow)
          (plusML X R ex).PRow) (a : (routeLetters X).K.K) (_ha : a ≠ 0)
        (_hshape : ∀ x, rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + 1)) eΛ))
            ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + 1)) eΛ) μ.2.1) μ.1
            (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
            (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
              ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2) tw hw)
            x =
          a • M (fun j => x (Fin.cast hh j)))
        (ys : Fin h₂ → (plusML X R ex).PRow)
        (_hys : ∀ j, c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb)))
              (c1LocalOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2) tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb))
                ((plusRD X R ex).labelsToMirrors (dropReads (fun i => Q (i + (1 + Expr.arity eΛ))) eb) μ.2.2))
              (Fin.cast hh j) = ys j),
        ∃ k : (routeLetters X).K.K, k ≠ 0 ∧
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (dropReads Q (Expr.comp eΛ eb)))
            ((plusRD X R ex).labelsToMirrors (dropReads Q (Expr.comp eΛ eb)) μ) tw hw c = k • M ys := by
  obtain ⟨w, eΛ, eb, pΛ, pb, -, -, he', h⟩ := plusDisc_rule1_drop X R ex Cat ws p l b he hfront
  exact ⟨w, eΛ, eb, he', fun Q ρ c μ tw hw h₂ hh M a ha hshape ys hys =>
    hval_of_castShape hh _ M a ha hshape _ _ (h Q ρ c μ tw hw) ys hys⟩

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` with the readers at `Q` of its expansion read with mirrors replaced, in the form
of Rule 1** (Lemma 14.50): as `plusDisc_rule1_drop`, with the readers replaced after reading the expansion `e'` with
mirrors (the two readings agree by `toMirrors_dropReads`), at every labelling `μ` of `dropReads Q (toMirrors e')`. -/
theorem plusDisc_rule1_dropM (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v) (pΛ pb : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws l) = some (⟨u, w, eΛ⟩, pΛ) ∧
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨w, v, eb⟩, pb) ∧
      e' = Expr.comp eΛ eb ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) μ tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            (dropReads (fun i => Q (i + 1)) ((plusRD X R ex).toMirrors eΛ)) μ.2.1 μ.1
            (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
              ((plusRD X R ex).toMirrors eb)))
            (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
              ((plusRD X R ex).toMirrors eb)) μ.2.2 tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)))
              (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)) μ.2.2 tw hw)
              (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)) μ.2.2)) := by
  change CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
    (.comp (flatten Cat ws l) (flatten Cat ws (b.term (plusKinds Cat ws)))) = _ at he
  obtain ⟨u₀, w, v₀, eΛ, eb, pΛ, pb, hΛ, hb, hE, -⟩ := expandVars_comp_inv he
  cases hE
  refine ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, rfl, fun Q ρ c μ tw hw => ?_⟩
  exact stationRow_c1_rule1 (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex)
    (dropReads (fun i => Q (i + 1)) ((plusRD X R ex).toMirrors eΛ)) b
    (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ)))) ((plusRD X R ex).toMirrors eb))
    (lemma_14_50_full X R ex _ _ hfront) ρ c μ.1 μ.2.1 μ.2.2 tw hw

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` with the readers at `Q` of its expansion read with mirrors replaced, in the form
of a shape** (the hypothesis `hval` of the part of the discs at a disc of Rule 1): as `plusDisc_c1_hval_drop`, with the
readers replaced after reading the expansion with mirrors. -/
theorem plusDisc_c1_hval_dropM (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v),
      e' = Expr.comp eΛ eb ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) {h₂ : ℕ}
        (hh : h₂ = (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
          ((plusRD X R ex).toMirrors eb))).holes)
        (M : MultilinearMap (RingHom.id (routeLetters X).K.K) (fun _ : Fin h₂ => (plusML X R ex).PRow)
          (plusML X R ex).PRow) (a : (routeLetters X).K.K) (_ha : a ≠ 0)
        (_hshape : ∀ x, rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            (dropReads (fun i => Q (i + 1)) ((plusRD X R ex).toMirrors eΛ)) μ.2.1 μ.1
            (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
              ((plusRD X R ex).toMirrors eb)))
            (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
              ((plusRD X R ex).toMirrors eb)) μ.2.2 tw hw) x =
          a • M (fun j => x (Fin.cast hh j)))
        (ys : Fin h₂ → (plusML X R ex).PRow)
        (_hys : ∀ j, c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)))
              (c1LocalOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)) μ.2.2 tw hw)
              (c1FillingOf b (dropReads (fun i => Q (i + (1 + Expr.arity ((plusRD X R ex).toMirrors eΛ))))
                ((plusRD X R ex).toMirrors eb)) μ.2.2)
              (Fin.cast hh j) = ys j),
        ∃ k : (routeLetters X).K.K, k ≠ 0 ∧
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            (dropReads Q ((plusRD X R ex).toMirrors (Expr.comp eΛ eb))) μ tw hw c = k • M ys := by
  obtain ⟨w, eΛ, eb, pΛ, pb, -, -, he', h⟩ := plusDisc_rule1_dropM X R ex Cat ws p l b he hfront
  exact ⟨w, eΛ, eb, he', fun Q ρ c μ tw hw h₂ hh M a ha hshape ys hys =>
    hval_of_castShape hh _ M a ha hshape _ _ (h Q ρ c μ tw hw) ys hys⟩

end SymPlGH.Paper.Section14Record
