module

public import SymPlGH.Even.Direct.Route.RouteHLeafML
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEvalR
public import SymPlGH.Even.Direct.LiftSelRelift

/-!
# The flow condition of the walk at the relift is fit for its leaves

Lemma 14.37, at the lifts of the letters
(Section 13).

The facts of the evaluator at the lifts ask the leaves at the island-aware flow condition of the walk (`FlowLI`) with
the island-aware condition on the occurrences (`CExpr.OccReadOI`). At the relifting algebra (`liftSelRelift`), whose
move retypes the moved term from the lift of the move, that flow condition is fit for the leaves
(`RouteLeafFlowML`) with the move of the relifting algebra (`routeLeafFlowML_of`): at a leaf every reached node is
good (`VisitOKLI`), so the leaf has line letters on its port words and, the condition on the occurrences holding, keeps
the selected parts; its rows at consistent labels are in the lines by the bank of the flow; at a word node the
condition `C` of the walk at the blocks is the flow itself, and the letters at the lifts of the input word on the input
(`LetIn`) give the typed letters of the input word on the moved input (`liftSelRelift_letters_move`). The flow may
carry the nodes the walk reaches from a text (`RouteWalkNode`, as in `EntryEvalFacts.ofFlowLIR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => (couponOutLOf T readers hreaders un hun I couponOut)

/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c



section Leaf

variable (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (rail : Letter → Bool)
  (P₀ : DecoProgram) (tl : Letter → H → Letter)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (carriesC : Fin R₀.signature.coupons → Bool)
  (isIslandC : CExpr R₀.signature → Bool) (inProgram outP : CExpr R₀.signature → H)
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
      (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (Qw : CExpr R₀.signature → H → ℕ → Prop) (Cw : CExpr R₀.signature → H → ℕ → RT.Perms → (decoAlg P D).Sel → Prop)
  (closeL localL stripL leafL : ℕ → Bool)

/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀

/-- The word program of the route. -/
local notation "WS" => eraseDecorated P₀

variable (mv : RT.Perms → H → (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)
  (hmvd : ∀ g l σ, (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den (mv g l σ) =
    T.moveSel readers hreaders g l ((liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).den σ))

set_option quotPrecheck false in
/-- The typed terms with the move `mv`. -/
local notation "AM" => LiftSelAlg.withMove (AL) mv hmvd

variable (lo₁ : Letter → Fin R₀.letters) (P₁ : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den P D (retypeRef T readers hreaders un hun act P D lo₁ P₁ l σ)) =
      untypeSel readers un hun (DecoSel.den P D σ))

set_option quotPrecheck false in
/-- The relifting algebra: the move retypes the moved term from the lift of the move. -/
local notation "AR" => liftSelRelift T readers hreaders un hun act P D hunlo hS hcons lo₁ P₁ hrtD

set_option quotPrecheck false in
/-- The line words at the lifts: the letters of the port words are lines at every lift. -/
local notation "LINE" => fun (_ : H) {u v : List (Fin R₀.letters)}
  (_ : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v) =>
    (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)

set_option quotPrecheck false in
/-- The selected parts kept at the lifts. -/
local notation "KEEPS" => fun (_ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) => T.KeepsSelL readers hreaders OUTL laws mat A act e

set_option quotPrecheck false in
/-- The island-aware flow condition of the walk at the relift, with the conditions `C` and `C'`. -/
local notation "FLI" C:max C':max => FlowLI code act inProgram outP WS (AR) HoutL carriesC isIslandC XR LINE KEEPS C C' T.σ

/-- **The island-aware flow condition of the walk at the relift is fit for its leaves** (Section 13 and Lemma 14.37),
with the move of the relifting algebra and the condition on the occurrences: at a leaf the reached nodes are good, so
with the condition on the occurrences the leaf keeps the selected parts and has line letters on its port words; its
rows at consistent labels are in the lines by the bank `hbank`; at a word node the condition `C` at the blocks gives
the facts of the word handle (`hCw`), the condition `Cw` of the word handle on the moved input (`hCin`) and the
letters at the lifts of the input word on the input (`hCL`), whose move has the typed letters of the input word
(`liftSelRelift_letters_move`, with `hrtL`). The flow may carry the nodes of the walk it
reaches from a text (`RouteWalkNode`), as in `EntryEvalFacts.ofFlowLIR`. -/
theorem routeLeafFlowML_of (text : CExpr R₀.signature)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AR).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AR).Sel → Prop)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den P D (retypeRef T readers hreaders un hun act P D lo₁ P₁ l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den P D σ)).map Sigma.fst) l)
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (hbank : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars XR WS c = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (AR).Sel), (FLI C C') c y off ρ h s σ →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2)
        (tu tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (eu : tu.map Sigma.fst = E.1)
        (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
        T.KeepsSelL readers hreaders OUTL laws mat A act E.2.2 →
        tv = T.outSelL readers hreaders OUTL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) tu) →
          InLines Tb.rep (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ h s tu tv eu ev col))
    (hCw : ∀ c y off ρ h s σ, IsWordNode c → C c y off ρ h s σ → WordBlockFacts M T XR WS lo₀ hd₀ table₀ Qw c ρ off)
    (hCin : ∀ c y off ρ h s σ, IsWordNode c → C c y off ρ h s σ →
      Cw c ρ off 1 ((AR).move h (permLift (inProgram c) ρ) σ).1)
    (hCL : ∀ c y off ρ h s σ, IsWordNode c → C c y off ρ h s σ → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars XR WS c = some (E, ps) → ((AR).den σ).map Sigma.fst = E.1) :
    RouteLeafFlowML Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons I couponOut W A lo₀ hd₀ table₀ rail P₀
      carriesC isIslandC inProgram Qw Cw (AR).move
      (fun c y off ρ h s σ => CExpr.OccReadOI carriesC isIslandC c ∧
        (RouteWalkNode carriesC isIslandC text c ∧ (FLI C C') c y off ρ h s σ)) := by
  have hwC : ∀ (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H)
      (σ : (AR).Sel), IsWordNode c → (FLI C C') c y off ρ h s σ → C c y off ρ h s σ := by
    intro c y off ρ h s σ hw hf
    cases c <;> first | exact hf.1 | exact False.elim hw
  exact
    { lines := fun c _ _ _ _ _ _ _ hf {_} {_} hE => by
        have hn := nodeOKLI_of_visitOKLI WS carriesC isIslandC XR LINE KEEPS hf.2.2.2 hE 1
        exact ⟨hn.2 hf.1, fun l a ha => hn.1.1 a ha l, fun l a ha => hn.1.2 a ha l⟩
      bank := fun c y off ρ h s σ _ hf {_} {_} hE ℓ tu tv eu ev col hc htv =>
        hbank c hE y off ρ h s σ hf.2.2 ℓ tu tv eu ev col hc
          ((nodeOKLI_of_visitOKLI WS carriesC isIslandC XR LINE KEEPS hf.2.2.2 hE ρ).2 hf.1) htv
      word := fun c y off ρ h s σ hw hf => hCw c y off ρ h s σ hw (hwC c y off ρ h s σ hw hf.2.2)
      input := fun c y off ρ h s σ hw hf => hCin c y off ρ h s σ hw (hwC c y off ρ h s σ hw hf.2.2)
      wordIn := fun c y off ρ h s σ hw hf {E} {_} hE =>
        (liftSelRelift_letters_move T readers hreaders un hun act P D hunlo hS hcons lo₁ P₁ hrtD hrtL _ _ σ).trans
          (by
            rw [hinP c hE]
            exact congrArg (fun u => T.word u (leftLift T.σ E.1 ρ))
              (hCL c y off ρ h s σ hw (hwC c y off ρ h s σ hw hf.2.2) hE)) }

end Leaf

end Leaves

end SymPlGH.Record.Direct
