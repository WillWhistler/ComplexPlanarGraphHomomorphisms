module

public import SymPlGH.Even.Direct.Route.RouteIslandLabels
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.Route.RouteTypedTable

/-!
# The entries of the table with the island cores: forced by a law, determined by their datum words

Lemmas 14.13, 14.34 and 14.37 and Section 14; Lemma 14.24 (the typed table reads one typed image at every typed word).

The table of the route with the island cores (`routeCoreTable`), with no chart and no strip entry beside the island
cores, has the properties that the typed table of the island evaluation reads:

* every entry is forced up to its read layers by any law of the coupons that the letter transports through the old
  letters, the COPY coupons of the rail letters, the rail coupons, the genuine cups and caps and the closures onto the
  two rails of a shore satisfy (`routeCoreTable_forcedRBy`);
* two entries at one label on words of equal datum words agree, with their words (`routeCoreTable_datumWords`): an
  entry of an island core sits at words determined by their datum words, its letters being letters of the names; a
  transport is read through the canonical letters and names (`RouteCoupons.sigma_trRead_congr`); COPY through the datum
  letters of its word;
* the only entry on the empty words is COPY of the empty word, the identity (`routeCoreTable_closed`);
* the far word of a strip entry is a word of old letters (`routeCoreTable_strip_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The transport and COPY folds forced by a law -/

section Folds

variable {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop}

section Transport

variable {lo : Letter → Fin n} {cl : ℕ → Fin n} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin S.coupons}
  {tin : ∀ x M, S.input (tp x M) = [lo x, cl M]} {tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x]}
  {Q : Letter → Prop}

/-- **The transport fold through letters of a class is forced by a law** (Lemmas 14.13 and 14.34) that the letter
transports through those letters satisfy at every current. -/
theorem forcedBy_transportFold_of (natural : ∀ x, Q x → ∀ M, good (tp x M)) :
    ∀ (X : Word) (M : ℕ), (∀ x ∈ X, Q x) → ForcedBy good (transportFold lo cl tr tp tin tout X M)
  | [], _, _ => trivial
  | x :: X, M, hX =>
      ⟨⟨trivial, forcedBy_transportFold_of natural X M fun y hy => hX y (List.mem_cons_of_mem x hy)⟩,
        (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (natural x (hX x List.mem_cons_self) _)),
        trivial⟩

/-- **The transport read through letters of a class is forced by a law up to its read layer** (Lemma 14.37). -/
theorem forcedRBy_transportRead_of (natural : ∀ x, Q x → ∀ M, good (tp x M)) (X : Word) (M : ℕ)
    (hX : ∀ x ∈ X, Q x) : ForcedRBy good (transportRead lo cl tr tp tin tout X M) :=
  Or.inl ⟨forcedRBy_of_forcedBy _ (forcedBy_transportFold_of natural X M hX),
    Or.inr (Or.inl ⟨trivial, trivial⟩), trivial⟩

end Transport

section Copy

variable {P : Fin n → Prop} {oneE : ∀ a : Fin n, P a → OExpr S [] [a]}
  {dupE : ∀ a b : Fin n, P a → P b → OExpr S [a] [a, b]}

/-- **COPY on letters satisfying `P` is forced by a law up to its read layers when its leaves are** (Lemma 14.34 and
Section 14). -/
theorem forcedRBy_copyFoldOn (hone : ∀ a ha, ForcedRBy good (oneE a ha))
    (hdup : ∀ a b ha hb, ForcedRBy good (dupE a b ha hb)) :
    ∀ (W : List (Fin n)) (hW : ∀ a ∈ W, P a), ForcedRBy good (copyFoldOn P oneE dupE W hW)
  | [], _ => trivial
  | a :: W, hW => by
      have ha : P a := hW a List.mem_cons_self
      have aux : ∀ (W : List (Fin n)) (hW : ∀ b ∈ W, P b),
          ForcedRBy good (copyFoldAuxOn P oneE dupE a ha W hW) := by
        intro W
        induction W with
        | nil => exact fun _ => hone a ha
        | cons b W ih => exact fun hW => Or.inl ⟨ih _, hdup a b ha _, trivial⟩
      exact aux W _

/-- **A coupon satisfying a law, read at its output, is forced by the law up to its read layer.** -/
theorem forcedRBy_couponRead (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u) (hout : S.output c = v)
    (h : good c) : ForcedRBy good (couponRead c hin hout) :=
  Or.inr (Or.inl ⟨(forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr h), isReadLayer_readsOn _⟩)

end Copy

end Folds

/-! ## Words determined by their datum words -/

section Names

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **Words of letters of the names with equal datum words are equal.** -/
theorem map_lo_injOn (C₀ : EvenDatumCore K' e names dimOf) {Y Y' : Word} (hY : ∀ y ∈ Y, y.1 ∈ names)
    (hY' : ∀ y ∈ Y', y.1 ∈ names) (h : Y.map C₀.lo = Y'.map C₀.lo) : Y = Y' := by
  have key : ∀ Z : Word, (∀ y ∈ Z, y.1 ∈ names) → (Z.map C₀.lo).map untypedLetter = Z := fun Z hZ => by
    rw [List.map_map]
    exact (List.map_congr_left fun y hy => untypedLetter_lo C₀ (hZ y hy)).trans (List.map_id Z)
  rw [← key Y hY, ← key Y' hY', h]

end Names

/-! ## The table of the route -/

section Table

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  {good : Fin (C.datum f conj).signature.coupons → Prop}

/-- **COPY of the datum on a word of rail letters is forced by a law up to its read layers**
(Lemma 14.34 and Section 14)
that
the COPY coupons of the rail letters satisfy. -/
theorem forcedRBy_copyRoute
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (A : ℕ) (W : List (Fin (C.datum f conj).letters)) (hW : ∀ j ∈ W, IsRailOn (κ := κ) A j) :
    ForcedRBy good (H.copyRoute f conj nodup A W hW) := by
  unfold copyRoute
  exact forcedRBy_copyFoldOn (fun j hj => forcedRBy_couponRead _ _ _ (hone j hj.1))
    (fun j j' hj hj' => forcedRBy_couponRead _ _ _ (hdup j j' hj.1 hj'.1 (hj'.2.trans hj.2.symm))) W hW

variable (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (chartAt : ℕ → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **Every entry of the list-`1` table of the route is forced by a law up to its read layers**
(Lemmas 14.13 and 14.34):
when the letter transports through the old letters and the COPY coupons of the rail letters satisfy the law, and the
strip entries are forced by it. -/
theorem routeTable_forcedRBy (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, good (H.tp f conj x M))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeTable f conj nodup rail transportLabel stripAt l u v = some e) : ForcedRBy good e := by
  by_cases h1 : l = transportLabel
  · rw [h1] at he
    obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := H.routeTable_transportGuard f conj nodup rail transportLabel stripAt he
    have hF : ForcedRBy good (H.trRead f conj Y N) :=
      forcedRBy_transportRead_of (Q := fun x => x.1 ∈ T.oldLetters) trN Y N hg.1
    have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
        (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
        (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v'), HEq e' (H.trRead f conj Y N) →
        ForcedRBy good e' := by
      intro u' v' hu hv e' h'
      subst hu hv
      cases h'
      exact hF
    exact key List.map_append rfl e hE
  by_cases h2 : l = T.L.copy
  · subst h2
    simp only [routeTable, h1, ↓reduceIte, copyAt] at he
    by_cases hcp : u = [] ∧ v.all rail = true ∧ ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v
    · simp only [dite_eq_left hcp] at he
      cases he
      rw [forcedRBy_castSource]
      exact H.forcedRBy_copyRoute f conj nodup hone hdup _ _ _
    · simp only [dite_eq_right hcp] at he
      cases he
  by_cases h3 : l = T.strip false
  · subst h3
    simp only [routeTable, h1, h2, ↓reduceIte] at he
    exact stripForced false u v e he
  by_cases h4 : l = T.strip true
  · subst h4
    simp only [routeTable, h1, h2, h3, ↓reduceIte] at he
    exact stripForced true u v e he
  simp only [routeTable, h1, h2, h3, h4, ↓reduceIte] at he
  cases he

/-- **Every entry of the table with the charts is forced by a law up to its read layers** (Lemma 14.34): the entries
of `routeTable` as in `routeTable_forcedRBy`, and the chart entries when they are. -/
theorem routeChartTable_forcedRBy (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, good (H.tp f conj x M))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (chartForced : ∀ l u v e, chartAt l u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v = some e) : ForcedRBy good e := by
  by_cases h : l ∈ T.charts false ∨ l ∈ T.charts true
  · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt h] at he
    exact chartForced l u v e he
  · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt h] at he
    exact H.routeTable_forcedRBy f conj nodup rail transportLabel stripAt trN hone hdup stripForced l u v e he

variable {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}

/-- **Every entry of the island cores is forced by a law up to its read layers** (Lemmas 14.34 and 14.37) that the
rail coupons, the COPY coupons of the rail letters, the genuine cups and caps and the closures onto the two rails of
a shore satisfy: the closure entries have the two rails of their shore as output. -/
theorem coreAt_forcedRBy_rails (hcup : ∀ b, good (datumCup (C.datum f conj) b))
    (hcap : ∀ b, good (datumCap (C.datum f conj) b)) (hrot : ∀ sh z, good (C.tableCoupon f conj (rotIdx sh z)))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (hcl : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → good (C.tableCoupon f conj (H.idx _ h))) :
    ∀ (k : CoreKind) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)),
      H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e → ForcedRBy good e := by
  intro k us vs e he
  cases k with
  | cl sh ch =>
      simp only [coreAt] at he
      unfold clAtOf at he
      split_ifs at he with h
      cases he
      exact (forcedRBy_castTarget _ _).mpr ((forcedRBy_castSource _ _).mpr (hcl sh ch us vs h.1 h.2))
  | cu sh =>
      simp only [coreAt] at he
      split_ifs at he with h hj
      cases he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact forcedRBy_of_forcedBy _ (forcedBy_cuEntry H nodup hone _ hj)
  | dp sh =>
      simp only [coreAt] at he
      split_ifs at he with h hj
      cases he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact forcedRBy_of_forcedBy _ (forcedBy_dpEntry H nodup hdup hcup _ hj)
  | sl sh =>
      simp only [coreAt] at he
      split_ifs at he with h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact slAtOf_forcedRBy hcup hcap hrot sh _ e' he'
  | dl sh =>
      simp only [coreAt] at he
      split_ifs at he with h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [forcedRBy_castSource]
      exact dlAtOf_forcedRBy hcup hcap hrot sh _ e' he'

/-- **Every entry of the table with the island cores is forced by a law up to its read layers**
(Lemmas 14.34 and 14.37):
the island core entries as in `coreAt_forcedRBy_rails`, every other entry as in
`routeChartTable_forcedRBy`. -/
theorem routeCoreTable_forcedRBy (hcup : ∀ b, good (datumCup (C.datum f conj) b))
    (hcap : ∀ b, good (datumCap (C.datum f conj) b)) (hrot : ∀ sh z, good (C.tableCoupon f conj (rotIdx sh z)))
    (hone : ∀ j (hj : IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : IsRail (κ := κ) j) (hj' : IsRail (κ := κ) j')
      (hjj : (nameLetterOf (κ := κ) j').1 = (nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (hcl : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → good (C.tableCoupon f conj (H.idx _ h)))
    (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ M, good (H.tp f conj x M))
    (stripForced : ∀ s u v e, stripAt s u v = some e → ForcedRBy good e)
    (chartForced : ∀ l u v e, chartAt l u v = some e → ForcedRBy good e)
    (l : ℕ) (u v : Word) (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l u
      v = some e) : ForcedRBy good e := by
  cases hk : routeCoreOf T lab l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      exact H.coreAt_forcedRBy_rails f conj nodup hcup hcap hrot hone hdup hcl k u v e he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      exact H.routeChartTable_forcedRBy f conj nodup rail transportLabel stripAt chartAt trN hone hdup stripForced
        chartForced l u v e he

/-! ### The words of the entries -/

omit [StarRing L.K] in
/-- The name of the first letter of a word is read off its datum word. -/
theorem railName_eq_map (v : Word) :
    railName (C := C) v = (((v.map C.lo).head?).map fun j => (nameLetterOf (κ := κ) j).1).getD 0 := by
  unfold railName
  rw [List.head?_map, Option.map_map]
  rfl

/-- COPY of the datum on equal words of rail letters of equal names is one expression, with its words. -/
theorem sigma_copyRoute_congr {A A' : ℕ} {W W' : List (Fin (C.datum f conj).letters)}
    {hW : ∀ j ∈ W, IsRailOn (κ := κ) A j} {hW' : ∀ j ∈ W', IsRailOn (κ := κ) A' j} (hA : A = A') (h : W = W') :
    (⟨_, _, H.copyRoute f conj nodup A W hW⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, H.copyRoute f conj nodup A' W' hW'⟩ := by
  subst hA h
  rfl

/-- **The entries of the list-`1` table of the route at words of equal datum words agree**, with their words
(Section 14): the transports are read through the canonical letters and names, COPY through the datum letters of
its word; there is no strip entry. -/
theorem routeTable_datumWords (hstrip : ∀ s u v, stripAt s u v = none) {l : ℕ} {us vs us₂ vs₂ : Word}
    {e₁ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    {e₂ : OExpr (C.datum f conj).signature (us₂.map C.lo) (vs₂.map C.lo)}
    (he₁ : H.routeTable f conj nodup rail transportLabel stripAt l us vs = some e₁)
    (he₂ : H.routeTable f conj nodup rail transportLabel stripAt l us₂ vs₂ = some e₂)
    (hu : us.map C.lo = us₂.map C.lo) (hv : vs.map C.lo = vs₂.map C.lo) :
    (⟨_, _, e₁⟩ : Σ u v, OExpr (C.datum f conj).signature u v) = ⟨_, _, e₂⟩ := by
  by_cases h1 : l = transportLabel
  · rw [h1] at he₁ he₂
    obtain ⟨Y, N, rfl, rfl, -, hE₁⟩ := H.routeTable_transportGuard f conj nodup rail transportLabel stripAt he₁
    obtain ⟨Y₂, N₂, rfl, rfl, -, hE₂⟩ := H.routeTable_transportGuard f conj nodup rail transportLabel stripAt he₂
    exact (sigma_of_heq List.map_append rfl hE₁).trans
      ((H.sigma_trRead_congr f conj hu).trans (sigma_of_heq List.map_append rfl hE₂).symm)
  by_cases h2 : l = T.L.copy
  · subst h2
    have c₁ := H.routeTable_copy f conj nodup rail transportLabel stripAt h1 he₁
    have c₂ := H.routeTable_copy f conj nodup rail transportLabel stripAt h1 he₂
    unfold copyAt at c₁ c₂
    split_ifs at c₁ with g₁
    split_ifs at c₂ with g₂
    cases c₁
    cases c₂
    rw [sigma_castSource, sigma_castSource]
    exact H.sigma_copyRoute_congr f conj nodup (by rw [railName_eq_map, railName_eq_map, hv]) hv
  by_cases h3 : l = T.strip false
  · subst h3
    simp only [routeTable, h1, h2, ↓reduceIte, hstrip] at he₁
    cases he₁
  by_cases h4 : l = T.strip true
  · subst h4
    simp only [routeTable, h1, h2, h3, ↓reduceIte, hstrip] at he₁
    cases he₁
  simp only [routeTable, h1, h2, h3, h4, ↓reduceIte] at he₁
  cases he₁

/-- **The entries of the island cores sit at words determined by their datum words** (Lemma 14.37): the unit and
the split of the enlarged COPY at fixed words, the strips on far words of old letters, the leaves on words of the
names, the closures onto the two rails of a shore from words of the names. -/
theorem coreAt_words (old : ∀ x ∈ T.oldLetters, x ∈ κ.names)
    (clNames : ∀ sh ch u v, CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T) →
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → ∀ y ∈ u, y.1 ∈ κ.names)
    {k : CoreKind} {us vs us₂ vs₂ : Word} {e₁ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    {e₂ : OExpr (C.datum f conj).signature (us₂.map C.lo) (vs₂.map C.lo)}
    (he₁ : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e₁)
    (he₂ : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us₂ vs₂ = some e₂)
    (hu : us.map C.lo = us₂.map C.lo) (hv : vs.map C.lo = vs₂.map C.lo) : us = us₂ ∧ vs = vs₂ := by
  cases k with
  | cu sh =>
      simp only [coreAt] at he₁ he₂
      split_ifs at he₁ with h₁
      split_ifs at he₂ with h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  | dp sh =>
      simp only [coreAt] at he₁ he₂
      split_ifs at he₁ with h₁
      split_ifs at he₂ with h₂
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  | cl sh ch =>
      simp only [coreAt] at he₁ he₂
      unfold clAtOf at he₁ he₂
      split_ifs at he₁ with h₁
      split_ifs at he₂ with h₂
      exact ⟨map_lo_injOn C (clNames sh ch us vs h₁.1 h₁.2) (clNames sh ch us₂ vs₂ h₂.1 h₂.2) hu,
        h₁.2.trans h₂.2.symm⟩
  | sl sh =>
      simp only [coreAt] at he₁ he₂
      split_ifs at he₁ with h₁
      split_ifs at he₂ with h₂
      obtain ⟨e₁', he₁', -⟩ := Option.map_eq_some_iff.mp he₁
      obtain ⟨e₂', he₂', -⟩ := Option.map_eq_some_iff.mp he₂
      have hlen : vs.length = vs₂.length := by simpa using congrArg List.length hv
      have hY : (farWordOf vs).map C.lo = (farWordOf vs₂).map C.lo := by
        unfold farWordOf
        rw [List.map_take, List.map_take, hv, hlen]
      have hYY : farWordOf vs = farWordOf vs₂ :=
        map_lo_injOn C (fun y hy => old _ (slAtOf_old he₁' y hy)) (fun y hy => old _ (slAtOf_old he₂' y hy)) hY
      refine ⟨h₁.1.trans h₂.1.symm, ?_⟩
      calc vs = farWordOf vs ++ (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (farWordOf vs)) := h₁.2
        _ = farWordOf vs₂ ++ (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (farWordOf vs₂)) := by rw [hYY]
        _ = vs₂ := h₂.2.symm
  | dl sh =>
      simp only [coreAt] at he₁ he₂
      split_ifs at he₁ with h₁
      split_ifs at he₂ with h₂
      obtain ⟨e₁', he₁', -⟩ := Option.map_eq_some_iff.mp he₁
      obtain ⟨e₂', he₂', -⟩ := Option.map_eq_some_iff.mp he₂
      have hvv : vs = vs₂ := map_lo_injOn C (dlAtOf_eq he₁').1 (dlAtOf_eq he₂').1 hv
      exact ⟨by rw [h₁, h₂, hvv], hvv⟩

/-- **The entries of the table with the island cores at words of equal datum words agree**, with their words
Lemmas 14.24, 14.34 and 14.37: with no chart and no strip entry beside the island cores. -/
theorem routeCoreTable_datumWords (old : ∀ x ∈ T.oldLetters, x ∈ κ.names)
    (clNames : ∀ sh ch u v, CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T) →
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → ∀ y ∈ u, y.1 ∈ κ.names)
    (hchart : ∀ l u v, chartAt l u v = none) (hstrip : ∀ s u v, stripAt s u v = none) :
    ∀ l us vs us₂ vs₂ e₁ e₂,
      H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l
        us vs = some e₁ →
      H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l
        us₂ vs₂ = some e₂ →
      us.map C.lo = us₂.map C.lo → vs.map C.lo = vs₂.map C.lo →
        (⟨_, _, e₁⟩ : Σ u v, OExpr (C.datum f conj).signature u v) = ⟨_, _, e₂⟩ := by
  intro l us vs us₂ vs₂ e₁ e₂ he₁ he₂ hu hv
  cases hk : routeCoreOf T lab l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he₁ he₂
      obtain ⟨rfl, rfl⟩ := H.coreAt_words f conj nodup old clNames he₁ he₂ hu hv
      rw [he₁] at he₂
      cases he₂
      rfl
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he₁ he₂
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch, hchart] at he₁
        cases he₁
      rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch] at he₁ he₂
      exact H.routeTable_datumWords f conj nodup rail transportLabel stripAt hstrip he₁ he₂ hu hv

/-- **The only entry of the table with the island cores on the empty words is the identity** (Theorem 14.1): COPY of the
empty word, with no chart and no strip entry beside the island cores. -/
theorem routeCoreTable_closed (hchart : ∀ l u v, chartAt l u v = none) (hstrip : ∀ s u v, stripAt s u v = none) :
    ∀ l e', H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l
      [] [] = some e' → e' = SymPlGH.Evaluation.Odd.Record.Expr.id [] := by
  intro l e' he
  cases hk : routeCoreOf T lab l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      exfalso
      cases k with
      | cu sh => simp [coreAt] at he
      | dp sh => simp [coreAt, enlargedLegWord] at he
      | cl sh ch => simp [coreAt, clAtOf] at he
      | sl sh => simp [coreAt, enlargedLegWord] at he
      | dl sh => simp [coreAt] at he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch, hchart] at he
        cases he
      rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch] at he
      by_cases h1 : l = transportLabel
      · rw [h1] at he
        obtain ⟨Y, N, hu, -, -, -⟩ := H.routeTable_transportGuard f conj nodup rail transportLabel stripAt he
        exact absurd hu.symm (by simp)
      by_cases h2 : l = T.L.copy
      · subst h2
        have c := H.routeTable_copy f conj nodup rail transportLabel stripAt h1 he
        unfold copyAt at c
        split_ifs at c with g
        cases c
        rfl
      by_cases h3 : l = T.strip false
      · subst h3
        simp only [routeTable, h1, h2, ↓reduceIte, hstrip] at he
        cases he
      by_cases h4 : l = T.strip true
      · subst h4
        simp only [routeTable, h1, h2, h3, ↓reduceIte, hstrip] at he
        cases he
      simp only [routeTable, h1, h2, h3, h4, ↓reduceIte] at he
      cases he

end RouteCoupons

/-! ### The far words of the strips -/

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo)))
  (clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)

/-- **The far word of every strip coupon of the table is a word of old letters** (Lemma 14.37: an interval of
an old ribbon). -/
theorem routeCoreTable_strip_old {l : ℕ} {us vs : Word}
    {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (hl : coreStripL coreOf l = true)
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt rail
      transportLabel stripAt coreOf l us vs = some e) :
    ∀ y ∈ RouteCoupons.farWordOf vs, y.1 ∈ T.oldLetters := by
  obtain ⟨s, hs⟩ : ∃ s, coreOf l = some (.sl s) := by
    unfold coreStripL at hl
    split at hl
    · rename_i s' hs'
      exact ⟨s', hs'⟩
    · exact absurd hl (by simp)
  rw [RouteCoupons.routeCoreTable_of_some H f conj nodup chartAt _ dlAt clAt rail transportLabel stripAt coreOf hs]
    at he
  simp only [RouteCoupons.coreAt] at he
  split_ifs at he with h
  obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp he
  exact slAtOf_old he'

end Table

end SymPlGH.Record.Direct
