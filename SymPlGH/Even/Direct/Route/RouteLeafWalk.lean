module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles
public import SymPlGH.Even.Direct.TD.TDWalkOutputs
public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The condition of the walk at the typed datum at the nodes of a text of the route

Lemma 14.37, read in the labelled frame of
Section 13.

The walk at the typed datum reads a node of a text of the route at a part of the tuple, an offset of the oracle and a
right lift (`routeQt`): the node expands over the expansion with unread rail caps and carries a labelling consistent at
the lift agreeing with its part of the tuple at its variables and with the turns read from the oracle at its word
coordinates, and at a word node other than a cap the oracle value has the typed letters and the shape of the node
(`TurnLettersT`, `OracleShapeT`).

* At the root this condition holds at every node (`routeQt_nodesFit`) when the root carries such a labelling, the
  oracle fits the root and the oracle values of the word nodes other than the caps have their typed letters and shapes:
  a composite passes its labelling to its arms, a tensor product to its first arm at the left lift of the output of its
  second arm (the consistency at the lifts, `LiftConsistentNode`), with the parts of the tuple and of the turns. With
  a condition `Qs` of the oracle values at every word node from the root (`routeQtS`, `nodesFit_wordNodes`) it holds
  at every node outside and inside the island cores (`routeQt_root`, by `nodesFitB_of_nodesFit`).
* Under it the leaves output the typed letters of their output words on inputs with those of their input words
  (`routeQt_leaf`): the explicit outputs are typed from the left lifts of their output words, and the word nodes other
  than the caps output the output selections of their typed images (`den_memoHoutS_typedImage`).
* The handle at the lifts of the nodes (`tdHoutLR`) reads every leaf on its input retyped where it is stale, the strips
  on their oracle values. Where the strips keep their outputs on their oracle values at the typed input words of their
  entries, its outputs are the output selections at the lifts (`tdHoutLR_den_outSelL`, from `tdHoutL_den_outSelL`) and
  have the typed letters of the output words from their left lifts (`leafTypedO_tdHoutLR`, from `routeQt_leaf`), the
  table nodes having the input words of their entries (`routeExpand_table_in`). With the permutations of the input and
  output words (`inPC_expandVars`, `outPC_expandVars`) these are the laws of the walk at the typed datum on the
  relifting algebra, with the outputs retyped at the left lifts of their letters (`rtR`), under every condition
  stronger than the condition of the walk, outside and inside the island cores (`routeQt_tdWalkLaws`).
* At a leaf where the condition of the walk along the output holds (`TDWalkC'`) the handle outputs the output selection
  at the lifts of the expansion (`routeQt_hout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (isIslandC : CExpr S → Bool)
/-- **A condition at every node gives the conditions outside and inside the island cores**: `Q` at every node
outside the island cores, and `Q'` at every node of every island core occurring in the expression where `Q` at
every node of the core gives `Q'` there. -/
theorem nodesFitB_of_nodesFit {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      (∀ J, COccurs J c → isIslandC J = true → ∀ y' off' ρ', NodesFit outP Q J y' off' ρ' →
        NodesFit outP Q' J y' off' ρ') →
      NodesFit outP Q c y off ρ → NodesFitB outP isIslandC Q Q' c y off ρ
  | .comp f g, _, _, _, hc, h =>
      ⟨h.1, fun hi => hc _ .refl hi _ _ _ h, fun _ =>
        ⟨nodesFitB_of_nodesFit f _ _ _ (fun J hJ => hc J (.compL hJ)) h.2.1,
          nodesFitB_of_nodesFit g _ _ _ (fun J hJ => hc J (.compR hJ)) h.2.2⟩⟩
  | .tensor f g, _, _, _, hc, h =>
      ⟨h.1, nodesFitB_of_nodesFit f _ _ _ (fun J hJ => hc J (.tens_l hJ)) h.2.1,
        nodesFitB_of_nodesFit g _ _ _ (fun J hJ => hc J (.tens_r hJ)) h.2.2⟩
  | .occ _, _, _, _, _, h => h
  | .read _, _, _, _, _, h => h
  | .select _, _, _, _, _, h => h
  | .table _ _ _, _, _, _, _, h => h
  | .identity _, _, _, _, _, h => h
  | .cup _, _, _, _, _, h => h
  | .cap _, _, _, _, _, h => h


end Fit

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (rail : Letter → Bool) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (A : H → Matrix RT.Reg RT.Reg L.K) (lo' : Letter → Fin RT.letters) (tl : Letter → H → Letter)
  (hrL : ∀ a, readers a ≤ d) (wp : CExpr R₀.signature → List ℕ)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The condition of the walk at the typed datum at a node of a text of the route** (Section 13 and Lemma 14.37) at
a part of the tuple, an offset of the oracle and a right lift: the node expands over the expansion with unread rail
caps and carries a labelling consistent at the lift whose labels at its variables are the part of the tuple and whose
labels at its word coordinates are the turns read from the oracle; at a word node other than a cap the oracle value
has the typed letters and the shape of the node. -/
def routeQt (Or Ir : ℕ → DecoSel RT RT.Perms) (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) :
    Prop :=
  (∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
    CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws s = some (E, ps) ∧
    ∃ ℓ : Expr.Labels RT.Perms readers E.2.2,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ ∧
      Agrees code hrL E.2.2 ℓ ps y ∧
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp s)
        (oracleTurns hr (decoAlg PT DT) Or s off)) ∧
  (IsWordNode s → (∀ q, s ≠ .cap q) →
    TurnLettersT T lo₀ tl ws lo' PT DT s ρ (Or off) ∧
      OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) Ir s ρ off (Or off))

/-- **The oracle values of the word nodes other than the caps have the typed letters and the shapes of their
nodes**, at the right lift and the offset of every word node of an expression read at a right lift. -/
abbrev RouteOracleTyped (Or Ir : ℕ → DecoSel RT RT.Perms) : H → CExpr R₀.signature → ℕ → Prop :=
  WordNodesFit T (datumExpansionAt lo₀ hd₀ rail table₀) ws (fun ρ J off => (∀ q, J ≠ .cap q) →
    TurnLettersT T lo₀ tl ws lo' PT DT J ρ (Or off) ∧
      OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) Ir J ρ off (Or off))

/-- **The condition of the walk with a condition `Qs` of the oracle values at the word nodes** (Lemma 14.37):
the condition of the walk at the node, and `Qs` at the right lift and the offset of a word node. -/
def routeQtS (Or Ir : ℕ → DecoSel RT RT.Perms) (Qs : H → CExpr R₀.signature → ℕ → Prop) (s : CExpr R₀.signature)
    (y : List (Fin d)) (off : ℕ) (ρ : H) : Prop :=
  routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws) (mat := mat) Or Ir
    s y off ρ ∧ (IsWordNode s → Qs ρ s off)

omit [Fintype H] in
/-- **A condition at every node and a condition at every word node give their conjunction at every node**, read at
the right lifts of the expression (the first arm of a tensor product at the left lift of the output of the second). -/
theorem nodesFit_wordNodes {Q : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    {Qs : H → CExpr R₀.signature → ℕ → Prop} :
    ∀ (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H),
      NodesFit (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws) Q c y off ρ →
      WordNodesFit T (datumExpansionAt lo₀ hd₀ rail table₀) ws Qs ρ c off →
      NodesFit (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
        (fun s y off ρ => Q s y off ρ ∧ (IsWordNode s → Qs ρ s off)) c y off ρ
  | .comp f g, _, _, _, h, hw =>
      ⟨⟨h.1, fun h' => h'.elim⟩, nodesFit_wordNodes f _ _ _ h.2.1 hw.1, nodesFit_wordNodes g _ _ _ h.2.2 hw.2⟩
  | .tensor f g, _, _, _, h, hw =>
      ⟨⟨h.1, fun h' => h'.elim⟩, nodesFit_wordNodes f _ _ _ h.2.1 hw.1, nodesFit_wordNodes g _ _ _ h.2.2 hw.2⟩
  | .table _ _ _, _, _, _, h, hw => ⟨h, fun _ => hw⟩
  | .identity _, _, _, _, h, hw => ⟨h, fun _ => hw⟩
  | .cup _, _, _, _, h, hw => ⟨h, fun _ => hw⟩
  | .cap _, _, _, _, h, hw => ⟨h, fun _ => hw⟩
  | .occ _, _, _, _, h, _ => ⟨h, fun h' => h'.elim⟩
  | .read _, _, _, _, h, _ => ⟨h, fun h' => h'.elim⟩
  | .select _, _, _, _, h, _ => ⟨h, fun h' => h'.elim⟩

omit [Fintype H] in
/-- **The condition of the walk holds at every node of an expression** (Section 12) carrying a labelling
consistent at the lift agreeing with the tuple and with the turns read from a fitting oracle, when the oracle values of
its word nodes other than the caps have their typed letters and shapes: a composite passes its labelling, its tuple,
its offsets and its right lift to its arms, a tensor product passes to its first arm the right lift after the output
of its second arm (`LiftConsistentNode`). -/
theorem routeQt_nodesFit
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps) →
        ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (Or Ir : ℕ → DecoSel RT RT.Perms) {Qw : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop} :
    ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws s = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Qw s off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp s)
        (oracleTurns hr (decoAlg PT DT) Or s off) →
      RouteOracleTyped T PT DT lo₀ hd₀ rail table₀ ws trLabel lo' tl Or Ir ρ s off →
      NodesFit (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
        (routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws)
          (mat := mat) Or Ir) s y off ρ
  | .occ _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, _ =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun h => h.elim⟩
  | .read _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, _ =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun h => h.elim⟩
  | .select _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, _ =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun h => h.elim⟩
  | .table _ _ _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, hO =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun _ hnc => hO hnc⟩
  | .identity _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, hO =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun _ hnc => hO hnc⟩
  | .cup _, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, hO =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun _ hnc => hO hnc⟩
  | .cap q, _, _, hE, _, ℓ, _, _, hc, hy, _, hw, _ =>
      ⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun _ hnc => absurd rfl (hnc q)⟩
  | .comp f g, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, hO => by
      have hE₀ := hE
      simp only [CExpr.expandVars] at hE₀
      split at hE₀
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE₀ with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE₀
        obtain ⟨rfl, rfl⟩ := hE₀
        have hcf := hc.1
        have hcg := hc.2.1
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec _ ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have nf : nVars f = pf.length := CExpr.length_varKinds _ ws f hf
        refine ⟨⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun h => h.elim⟩, ?_, ?_⟩
        · rw [nf]
          exact routeQt_nodesFit hwb Or Ir f hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf hO.1
        · rw [nf]
          exact routeQt_nodesFit hwb Or Ir g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg hO.2
      · exact absurd hE₀ (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, hO => by
      have hE₀ := hE
      simp only [CExpr.expandVars] at hE₀
      split at hE₀
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE₀
        obtain ⟨rfl, rfl⟩ := hE₀
        have hcf := hc.1
        have hcg := hc.2.1
        obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec _ ws f hf).2 hy
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
        have nf : nVars f = pf.length := CExpr.length_varKinds _ ws f hf
        have hρ : permLift (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws g) ρ = leftLift T.σ v' ρ := by
          rw [outPC_expandVars T _ ws g hg]
          rfl
        have hO₁ := hO.1
        refine ⟨⟨⟨_, _, hE, ℓ, hc, hy, hw⟩, fun h => h.elim⟩, ?_, ?_⟩
        · rw [nf, hρ]
          have hOf : RouteOracleTyped T PT DT lo₀ hd₀ rail table₀ ws trLabel lo' tl Or Ir (leftLift T.σ v' ρ) f
              off := by
            rw [← hρ]
            exact hO₁
          exact routeQt_nodesFit hwb Or Ir f hf (leftLift T.σ v' ρ) ℓ.2.1 _ off hcf hyf hfit.1 hwf hOf
        · rw [nf]
          exact routeQt_nodesFit hwb Or Ir g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg hO.2
      · exact absurd hE₀ (by simp)

omit [Fintype H] in
/-- **The expansion of a table node has the input word of its entry** over the expansion with unread rail caps. -/
theorem routeExpand_table_in : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws c = some (E, ps) → ∀ l a b, c = .table l a b →
      E.1 = (portWordAt ws a).map lo₀ := by
  intro c E ps hE l a b hc
  subst hc
  simp only [CExpr.expandVars, datumExpansionAt, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e', -, hEe, -⟩ := hE
  subst hEe
  rfl

/-- **The laws of the walk at the typed datum at the condition of the route** (Section 13 and Lemma 14.37), on the
relifting algebra with the handle at the lifts of the nodes `tdHoutLR` retyping its outputs at the left lifts of their
letters (`rtR`), and the condition of the walk outside and inside the island cores: every node where the condition
holds expands, the permutations of the nodes are those of their port words (`inPC_expandVars`, `outPC_expandVars`),
and the leaves output the letters at the lifts of their output words on inputs with the letters at the lifts of their
input words (`den_rtR`, `tdHoutLR_den_outSelL` with `tdHoutL_den_outSelL`). -/
theorem routeQt_tdWalkLaws
(hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo₀ x)) (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup RT (lo' (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted T.σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e),
        ForcedR RT laws (LiftedLetters.typedImage I ρ e hU))
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated PT) i (!fb) =
          typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' PT lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (loW : Letter → Fin R₀.letters) (P : DecoProgram)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (stripL : ℕ → Bool)
    {Qr : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    (hQr : ∀ s y off ρ, Qr s y off ρ → routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl
      hrL wp (laws := laws) (mat := mat) Or Ir s y off ρ)
    (hstrip : ∀ s y off ρ, Qr s y off ρ → ∀ σ : (AL).Sel, ∀ l a b, s = .table l a b → l ≠ trLabel →
      stripL l = true → ∀ e (hU : Expr.Untwisted T.σ e) ℓ, table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
      SelWord.letters (DecoSel.den PT DT σ.1) =
        T.word ((portWordAt ws a).map lo₀) (leftLift T.σ ((portWordAt ws a).map lo₀) ρ) →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
        DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
          (DecoSel.den PT DT σ.1))) =
          outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ.1))

    {Qt : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop} (hQt : ∀ s y off ρ, Qt s y off ρ → Qr s y off ρ) :
    TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD (datumExpansionAt lo₀ hd₀ rail table₀) ws
      (EvenProg.inPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (fun s y off ρ σ => rtR T readers hreaders un hun act PT DT hunlo hS hcons loW P ρ
        (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          couponOutL code loW P stripL Or Ir s y off ρ σ))
      Qt Qr := by
  have hL : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel), Qr s y off ρ → ((AL).den τ).map Sigma.fst = E.1 →
        ((AL).den (rtR T readers hreaders un hun act PT DT hunlo hS hcons loW P ρ
          (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
            hr couponOutL code loW P stripL Or Ir s y off ρ τ))).map Sigma.fst = E.2.1 := by
    intro s hs E ps hE y off ρ τ hq hτ
    obtain ⟨⟨E', ps', hE', ℓ, hc, hy, hw⟩, hO⟩ := hQr _ _ _ _ hq
    rw [hE] at hE'
    simp only [Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    rw [den_rtR T readers hreaders un hun act PT DT hunlo hS hcons loW P hact hrtD,
      tdHoutLR_den_outSelL T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr couponOutL code loW P hact hrtD hrtL stripL Or Ir y off ρ ℓ
      (tdHoutL_den_outSelL T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ hd₀ rail table₀ ws couponOut cl
        tr trLabel hr couponOutL code A hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural
        keeps htrans hrL Or Ir wp hwp s hs hE ρ ℓ y off hc hy hw hO)
      (fun l a b hg => routeExpand_table_in lo₀ hd₀ rail table₀ ws s hE l a b hg)
      (hstrip s y off ρ hq) τ hτ]
    exact T.letters_outSelL (hreaders := hreaders) hcoL ρ E.2.2 ℓ _ hτ
  refine ⟨fun _ _ _ _ h => ?_, fun c _ _ hc => inPC_expandVars T _ ws c hc,
    fun c _ _ hc => outPC_expandVars T _ ws c hc,
    fun s hs _ _ hE y off ρ τ hQ hτ => hL s hs hE y off ρ τ (hQt _ _ _ _ hQ) hτ, fun _ _ _ _ h => ?_, hL⟩
  · obtain ⟨⟨E, ps, hE, -⟩, -⟩ := hQr _ _ _ _ (hQt _ _ _ _ h)
    exact ⟨E, ps, hE⟩
  · obtain ⟨⟨E, ps, hE, -⟩, -⟩ := hQr _ _ _ _ h
    exact ⟨E, ps, hE⟩

/-- **At a leaf where the condition of the walk along the output holds the handle at the lifts of the nodes outputs
the output selection at the lifts of the expansion** (the field `hout` of the walk of a text of the route; Section 13
and Lemma 14.37): the condition of the walk at the leaf, from the condition along the output (`TDWalkC'`), and the
letters at the lifts of its input give the output (`tdHoutLR_den_outSelL` with `tdHoutL_den_outSelL`). -/
theorem routeQt_hout
(hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo₀ x)) (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup RT (lo' (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (hcoL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted T.σ e)
    (forcedT : ∀ l, l ≠ trLabel → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e),
        ForcedR RT laws (LiftedLetters.typedImage I ρ e hU))
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [lo N y, lo (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated PT) i (!fb) =
          typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' PT lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (loW : Letter → Fin R₀.letters) (P : DecoProgram)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT loW P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (stripL : ℕ → Bool)
    {Qr : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}
    (hQr : ∀ s y off ρ, Qr s y off ρ → routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl
      hrL wp (laws := laws) (mat := mat) Or Ir s y off ρ)
    (hstrip : ∀ s y off ρ, Qr s y off ρ → ∀ σ : (AL).Sel, ∀ l a b, s = .table l a b → l ≠ trLabel →
      stripL l = true → ∀ e (hU : Expr.Untwisted T.σ e) ℓ, table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
      SelWord.letters (DecoSel.den PT DT σ.1) =
        T.word ((portWordAt ws a).map lo₀) (leftLift T.σ ((portWordAt ws a).map lo₀) ρ) →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
        DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ
          (DecoSel.den PT DT σ.1))) =
          outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ.1))

    {Qw : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop} :
    ∀ g : CExpr R₀.signature, IsLeafC g → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps' : List ℕ},
      CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀) ws g = some (E, ps') →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y → OracleFits wp (decoAlg PT DT) Or Qw g off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws (datumExpansionAt lo₀ hd₀ rail table₀) wp g)
        (oracleTurns hr (decoAlg PT DT) Or g off) →
      ∀ σ : (AL).Sel, ((AL).den σ).map Sigma.fst = E.1 →
      TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD (datumExpansionAt lo₀ hd₀ rail table₀) ws
        (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws)
        Qr g y off ρ σ →
      (AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
          trLabel hr couponOutL code loW P stripL Or Ir g y off ρ σ) =
        T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den σ) := by
  intro g hg E ps' hE ρ ℓ y off hc hy _ hyw σ hσ hJ
  have hq := NodesFit.here (EvenProg.outPC T (datumExpansionAt lo₀ hd₀ rail table₀) ws) g y off ρ hJ.1
  have hQ := hQr g y off ρ hq
  exact tdHoutLR_den_outSelL T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
    trLabel hr couponOutL code loW P hact hrtD hrtL stripL Or Ir y off ρ ℓ
    (tdHoutL_den_outSelL T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ hd₀ rail table₀ ws couponOut cl
      tr trLabel hr couponOutL code A hd' hlo hmate hdual hcup couponLetters hco hcoL hA1 hact htabU forcedT natural
      keeps htrans hrL Or Ir wp hwp g hg hE ρ ℓ y off hc hy hyw hQ.2)
    (fun l a b hgt => routeExpand_table_in lo₀ hd₀ rail table₀ ws g hE l a b hgt)
    (hstrip g y off ρ hq) σ hσ

end Walk

end SymPlGH.Record.Direct
