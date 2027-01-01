module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryProbeHyps
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSelSplit
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbeP

/-!
# The hypotheses of the probe evaluator at the lifts for the keyed handles at the strip values of the typed oracle

Lemma 14.37, read in the labelled frame
of Section 14.

The typed oracle of the route reads every strip by its strip value (`stripVal`): the run of a typed copy of a node and
the run of its genuine dual, each followed by the empty word, at an empty node the empty word first. The hypotheses of
the probe evaluator at the lifts for the handles of the tables then give those for the keyed handles of the local maps
and the leaves and the decorated strip handle (`ProbeHypsL.toRouteDecoSplit`, by `ProbeHypsL.toDecoSplit` and
`stripSel_of_oracleLSplit`), and those at the ports of at most `K` letters at the capped next port
(`ProbeHypsL.toKeyedAtTP`, the strip words related to the ports of the table entries of the strips only). At the walk
of the route this gives the hypotheses for the keyed handles on the table with the kept leaves
(`RouteIslandC.keptProbeHypsL_keyedSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget WordProgram Word DecoProgram
  DecoLetter DecoNode Letter untypeSel refLift moveTyped den_moveTyped stripVal)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Route

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  (readers : Fin R₀.letters → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (un : Fin R.letters → Fin R₀.letters) (hun : ∀ x, R.readerCount x = readers (un x))
  (act : H → R.Perms → R.Perms) (PD : DecoProgram) (D : DecoReading R)

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {ML : MultLines M hsize}

/-- **The hypotheses of the probe evaluator at the lifts for the keyed and decorated handles, at the strip values of
the typed oracle** (Lemma 14.37): as `ProbeHypsL.toRouteDeco`, when the oracle value at every strip coupon is the
strip value (`stripVal`) of a node of the decorated program and a second reference, the node carrying the travelling
word of the coupon (`hQs`), the second reference the genuine dual of the node when the node is nonempty (`hQd`),
with the far and dual letters of the word (`hQl`). -/
theorem ProbeHypsL.toRouteDecoSplit {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
    {hrL : ∀ a, readers a ≤ d} {inProgram outP : CExpr R₀.signature → H} {ws : WordProgram}
    {wp : CExpr R₀.signature → List ℕ} {AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)}
    {P : ProbeTables M hsize Λ val} {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
    {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {closeL localL stripL : ℕ → Bool}
    {isLeafP : CExpr R₀.signature → Bool} {K : ℕ}
    {wt : Λ → ℕ} {couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers}
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a]))}
    {gl : ∀ a Q', Expr.Labels R.Perms readers (gate a Q')}
    {stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))}
    (HP : ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) T.σ AL P (isLocalC closeL localL) (isStripC stripL)
      isLeafP
      (localHL code hr hrL ws wp (decoAlg PD D) X O Q (T.consTL laws mat A act readers) P wt T.σ
        (fun w l => T.word w l) (T.lmatTL laws mat A readers hreaders ML))
      (stripSHL code act inProgram outP ws X AL P T.σ far dualL nextPort stripOf
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl K wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P K wt))
      (leafHL code hr hrL ws wp (decoAlg PD D) X O Q (T.consTL laws mat A act readers) P wt AL
        (T.prowTL laws mat A readers hreaders ML)) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML))
    (KT : ℕ) (hleafK : ∀ c, isLeafP c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → WordCoordsLe wp KT c)
    (wl : Letter → Fin R₀.letters)
    (hQs : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (hQd : ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∀ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
      σ = stripVal (PD.len j) j g b j' g' b' → PD.len j ≠ 0 → j' = j ∧ b' = !b)
    (hQl : ∀ l s t W σ e, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W → Q (.table l s t) σ →
        TSel.letters (((decoAlg PD D).den σ).map (untypeLetter readers un hun)) = W.map far ++ (W.map dualL).reverse)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : R.Perms) (b : Bool), SelWord.letters (DecoSel.den PD D (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PD D (.ref a m b))).map un) (refLift T un PD D a b))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hact1 : ∀ t, act t 1 = 1) :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) T.σ AL P (isLocalC closeL localL) (isStripC stripL)
      isLeafP
      (localHKL code hr hrL ws wp (decoAlg PD D) P X O wt (T.consTL laws mat A act readers) T.σ
        (fun w l => T.word w l) (T.lmatTL laws mat A readers hreaders ML))
      (stripSHDL code act inProgram outP ws X AL P PD D O T.σ far dualL nextPort wl (untypeLetter readers un hun)
        (untypeLetter readers un hun) (refLift T un PD D)
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl K wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P K wt))
      (leafHKL code hr hrL ws wp (decoAlg PD D) P X O wt (T.consTL laws mat A act readers) AL
        (T.prowTL laws mat A readers hreaders ML) KT) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML) :=
  (HP.toKeyedHandles hleafK).toDecoSplit hQs portOK hport gate hX hportX houtP
    (stripSel_of_oracleLSplit T readers hreaders mat A act couponOutL PD D (untypeLetter readers un hun)
      (refLift T un PD D) code hr hrL ws X wp O Q inProgram outP couponLetters far dualL nextPort gate stripOf stripL
      portOK hport hX hportX hwb hwp hgR (fun _ => rfl) hQl hQd
      (moveSel_untype_node T readers hreaders un hun act PD D hS hcons) hinP houtP htop hact1)

end Route

section KeyedAtL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : SymPlGH.Record.Direct.WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
  {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
  {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat}
  {far dualL : Fin R₀.letters → Fin R₀.letters} {wl : Letter → Fin R₀.letters}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {refL : ℕ → Bool → H} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
  {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {KQ : ℕ}

/-- **The hypotheses of the probe evaluator at the lifts for the strip handle at bounded ports and another next port,
along a relation of the strip words and the ports of the strip entries, the oracle reading the strips by reference in
either form** (Lemma 14.37): as `ProbeHypsL.toKeyedAtP₂`, the strip words related to the ports of
their coupons only where the coupon is an entry of the table. -/
theorem ProbeHypsL.toKeyedAtTP {np₁ np₂ : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters))}
    (HL : ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL np₂ wl sF sD refL gateEL idEL idLEL) PH X O Q
      K Cons outSelL ty tySel prowL lmatL)
    (href : StripOracleRefPL ws PD wl stripL stripOf Q) (hK : K ≤ KQ)
    (S' : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hS' : ∀ a W Q', S' (a :: W) Q' → np₁ a Q' = np₂ a Q' ∧ S' W (np₁ a Q'))
    (hgood' : ∀ l s t W e₀, stripL l = true → X.table l (portWordAt ws s) (portWordAt ws t) = some e₀ →
      stripOf l (portWordAt ws s) (portWordAt ws t) = some W → S' W ((portWordAt ws s).map X.letterOf)) :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD D) lift AL P isLocal (isStripC stripL) isLeafP LH
      (stripSHKL code act inProgram outP ws X AL P PD D O lift far dualL np₁ wl sF sD refL gateEL idEL idLEL KQ) PH X O Q K
      Cons outSelL ty tySel prowL lmatL where
  wordBound := HL.wordBound
  localOut := HL.localOut
  localRep := HL.localRep
  leafRep := HL.leafRep
  stripRep := by
    intro f i₁ C i₂ hloc hst hsw E ps hE hKE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC hxC
    cases f with
    | table l s₀ t =>
        have hl₀ : stripL l = true := by
          cases i₁ with
          | identity a₁ =>
              cases i₂ with
              | identity a₂ => exact hst
              | _ => simp [isStripC] at hst
          | _ => simp [isStripC] at hst
        have hlen : ((portWordAt ws s₀).map X.letterOf).length ≤ KQ := by
          rw [← expandVars_comp_table_fst ws hE]
          exact hKE.trans hK
        obtain ⟨j, j', b, b', g, g', hO, hW⟩ := href l s₀ t (O off) hl₀ hfit.1.2
        obtain ⟨e₀, he₀⟩ := expandVars_comp_table_some hE
        have hSW := hgood' l s₀ t _ e₀ hl₀ he₀ hW
        have heq : stripSHKL code act inProgram outP ws X AL P PD D O lift far dualL np₁ wl sF sD refL gateEL idEL idLEL KQ
            (.table l s₀ t) i₁ C i₂ y off ρ h s sv col xC =
            stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL np₂ wl sF sD refL gateEL idEL idLEL
              (.table l s₀ t) i₁ C i₂ y off ρ h s sv col xC := by
          simp only [stripSHKL, hlen, ↓reduceIte]
          unfold stripSHDL
          by_cases hj : PD.len j = 0
          · rcases hO with hO | hO
            · rw [hO]
              simp only
              rw [ite_eq_left hj, ite_eq_left hj]
            · rw [hO, SymPlGH.Record.Direct.stripVal, ite_eq_left hj]
          · have hO' : O off = .cat (.ref j g b) (.ref j' g' b') ∨
                O off = .cat (.cat (.ref j g b) (.lit [])) (.cat (.ref j' g' b') (.lit [])) := by
              rcases hO with hO | hO
              · exact Or.inl hO
              · rw [hO, SymPlGH.Record.Direct.stripVal, ite_eq_right hj]
                exact Or.inr rfl
            rcases hO' with hO | hO <;> rw [hO] <;> simp only <;>
              rw [ite_eq_right hj, ite_eq_right hj, applyVal_stripMemoL, applyVal_stripMemoL] <;>
              exact PortNest.stripELF_congr₂ _ _ _ _ P _ _ xC _ S' hS' _ _ _ _ _ _ _ _ _ hSW
        rw [heq]
        exact HL.stripRep _ i₁ C i₂ hloc hst hsw hE hKE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC
          hxC
    | _ => simp [isStripC] at hst
  bank := HL.bank

end KeyedAtL

end SymPlGH.Evaluation.Odd.Record

/-! ## The keyed handles at the route -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The lifted letters of the route. -/
local notation "TL" => routeLifted TD f conj s

set_option maxHeartbeats 2600000 in
include hact1 in
/-- **The hypotheses of the probe evaluator at the lifts for the keyed handles of the walk of the route, at the strip
values of the typed oracle** (Lemma 14.37): the hypotheses for the handles of the tables on the
table with the kept leaves at the ports of at most `K` letters (`KeptProbeHypsL`), at an instance meeting the
conditions of the walk, give those for the keyed handles of the local maps and of the leaves and for the strip handle
at the ports of at most `K` letters at the capped next port, read with the decorated program and reading `PD`, `DT`,
when
* the word coordinates of the leaves with tied leg words have at most `KT` turn slots (`hleafK`) and those of the
  table nodes are the reader slots of their entries (`hwp`);
* the oracle value at every strip coupon is the strip value (`stripVal`) of a node of the decorated program and a
  second reference, the node carrying the strip word of the coupon read through `wl` (`hQs`), the second reference the
  genuine dual of the node when the node is nonempty (`hQd`), with the far and dual letters of the word (`hQl`);
* the moves of the typed references at the lifts are those of their untyped words (`hS`, `hcons`). -/
theorem keptProbeHypsL_keyedSplit (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
    (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)) (PD : DecoProgram)
    (DT : DecoReading (TD.datum f conj)) (K : ℕ) (hKK : D.K ≤ K) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ)
    (HT : D.KeptProbeHypsL railT readers hact1 ML K P wt (hreaders := hreaders))
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)
    (hrL : ∀ a, readers a ≤ d) (inProgram outP : CExpr (C.datum f conj).signature → Equiv.Perm V) (ws : WordProgram)
    (wp : CExpr (C.datum f conj).signature → List ℕ)
    (AL : LiftSelAlg (C.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((TL).moveSel readers hreaders)) (O : ℕ → (decoAlg PD DT).Sel)
    (Q : CExpr (C.datum f conj).signature → (decoAlg PD DT).Sel → Prop)
    (couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel readers → TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C.datum f conj).signature.output k)
    (hinP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) → inProgram c = wordPerm (TL).σ E.1)
    (houtP : ∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) → outP c = wordPerm (TL).σ E.2.1)
    (htop : ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → ∀ (ρ : Equiv.Perm V)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) (routeMat C f conj) B act
          readers ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
    (huniqL : ∀ (l : ℕ) (s₀ t : ℕ × Bool), (D.closeL l || D.localL l) = true → ∀ (ρ : Equiv.Perm V)
      (y : List (Fin d)) (off : ℕ) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws (.table l s₀ t) = some (E, ps) →
      ∀ ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp (decoAlg PD DT) (XK) O Q ((TL).consTL laws (routeMat C f conj) B act readers)
          ρ (.table l s₀ t) y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp (decoAlg PD DT) (XK) O Q ((TL).consTL laws (routeMat C f conj) B act readers)
          ρ (.table l s₀ t) y off E ps ℓ' → ℓ = ℓ')
    (huniqF : ∀ c : CExpr (C.datum f conj).signature, isLeafC D.leafL c = true → ∀ (ρ : Equiv.Perm V)
      (y : List (Fin d)) (off : ℕ) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) →
      ∀ ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp (decoAlg PD DT) (XK) O Q ((TL).consTL laws (routeMat C f conj) B act readers)
          ρ c y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp (decoAlg PD DT) (XK) O Q ((TL).consTL laws (routeMat C f conj) B act readers)
          ρ c y off E ps ℓ' → ℓ = ℓ')
    (KT : ℕ) (hleafK : ∀ c, isLeafC D.leafL c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) → WordCoordsLe wp KT c)
    (hwp : ∀ l s t e, (XK).table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (wl : Letter → Fin (C.datum f conj).letters)
    (hQs : ∀ l s t σ, D.stripL l = true → Q (.table l s t) σ → ∃ (j j' : ℕ) (b b' : Bool)
      (g g' : (TD.datum f conj).Perms), σ = stripVal (PD.len j) j g b j' g' b' ∧
        D.stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b))
    (hQd : ∀ l s t σ, D.stripL l = true → Q (.table l s t) σ → ∀ (j j' : ℕ) (b b' : Bool)
      (g g' : (TD.datum f conj).Perms), σ = stripVal (PD.len j) j g b j' g' b' → PD.len j ≠ 0 → j' = j ∧ b' = !b)
    (hQl : ∀ l s t W σ e, D.stripL l = true → (XK).table l (portWordAt ws s) (portWordAt ws t) = some e →
      D.stripOf l (portWordAt ws s) (portWordAt ws t) = some W → Q (.table l s t) σ →
        TSel.letters (((decoAlg PD DT).den σ).map (untypeLetter readers un hun)) =
          W.map D.far ++ (W.map D.dualL).reverse)
    (hS : (TL).ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : (TD.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den PD DT (.ref a m b)) =
      (TL).word ((SelWord.letters (DecoSel.den PD DT (.ref a m b))).map un) (refLift (TL) un PD DT a b)) :
    ProbeHypsL code hr hrL outP ws wp (decoAlg PD DT) (TL).σ AL P (isLocalC D.closeL D.localL) (isStripC D.stripL)
      (isLeafC D.leafL)
      (localHKL code hr hrL ws wp (decoAlg PD DT) P (XK) O wt ((TL).consTL laws (routeMat C f conj) B act readers)
        (TL).σ (fun w l => (TL).word w l) ((TL).lmatTL laws (routeMat C f conj) B readers hreaders ML))
      (stripSHKL code act inProgram outP ws (XK) AL P PD DT O (TL).σ D.far D.dualL (nextCapL D.nextPort K) wl
        (untypeLetter readers un hun) (untypeLetter readers un hun) (refLift (TL) un PD DT)
        (gateHL (TL) (routeMat C f conj) B readers hreaders ML P D.far D.dualL D.nextPort D.gate
          (D.gateLabelsL readers hact1) K wt)
        (idProbeHL (TL) (routeMat C f conj) B readers hreaders ML P wt)
        (idLHL (TL) (routeMat C f conj) B readers hreaders ML P K wt) K)
      (leafHKL code hr hrL ws wp (decoAlg PD DT) P (XK) O wt ((TL).consTL laws (routeMat C f conj) B act readers) AL
        ((TL).prowTL laws (routeMat C f conj) B readers hreaders ML) KT)
      (XK) O Q K ((TL).consTL laws (routeMat C f conj) B act readers) ((TL).outSelL readers hreaders couponOutL)
      (fun w l => (TL).word w l) (fun tw l => (TL).selWord readers hreaders tw l)
      ((TL).prowTL laws (routeMat C f conj) B readers hreaders ML)
      ((TL).lmatTL laws (routeMat C f conj) B readers hreaders ML) := by
  have H1 := (HT code hr hrL inProgram outP ws wp (decoAlg PD DT) AL O Q couponOutL couponLetters hinP houtP htop hwb
    huniqL huniqF).toRouteDecoSplit (TL) readers hreaders un hun act PD DT KT hleafK wl hQs hQd hQl hS hcons
    couponLetters D.LegOK D.hport_route (D.hX_route railT) (D.hportX_route railT) hwb hwp
    (fun a Q' => readSlots_of_forcedBy _ (D.gateForced a Q')) hinP houtP htop hact1
  refine H1.toKeyedAtTP (stripOf := D.stripOf) (fun l s t σ hl hQ => ?_) le_rfl
    (fun W Q' => D.LegOK W Q' ∧ Q'.length ≤ K) ?_ ?_
  · obtain ⟨j, j', b, b', g, g', hσ, hW⟩ := hQs l s t σ hl hQ
    exact ⟨j, j', b, b', g, g', Or.inr hσ, hW⟩
  · rintro a W Q' ⟨hl, hQ⟩
    have h := D.hport_route a W Q' hl
    have hn : (D.nextPort a Q').length ≤ K := by rw [h.2]; exact hQ
    have e₁ := nextCapL_of_le D.nextPort hQ hn
    rw [e₁]
    exact ⟨rfl, h.1, hn⟩
  · intro l s₀ t W e₀ hl he hW
    have h := D.hportX_route railT l _ _ e₀ W hl he hW
    exact ⟨h, (D.K_leg _ h.1).trans hKK⟩

end RouteIslandC

end Route

end SymPlGH.Record.Direct
