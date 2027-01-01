module

public import SymPlGH.Even.Direct.Typed.TypedStrandGraph
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFlows
public import SymPlGH.Even.Direct.Route.RouteTableDischarge
public import SymPlGH.Evaluation.Odd.Record.StateTransportFold

/-!
# The links of the tables of a typed node

Lemma 13.25 (the typed table: the typed images of the entries at the typed words of their words);
Lemmas 14.24, 14.34 and 14.37.

A table satisfies its links when its entry, compared with its words, has them (`tableAgree_of_sigmaEntry`). So the
typed node of an expression satisfies the links of its tables when every table node of the expression does at the
typed ports of every right lift (`tablesOK_typedCExpr`); over the typed table of the island cores, whose entry at the
typed ports of a kept entry is its typed image (`tdTable_typedPorts`), this is the links of the typed images of the
entries (`tablesOK_typedCExpr_tdX`). The table nodes then keep the number of their turn slots at the typed ports
(`tableTurnsTyped_tdX`), and so do the caps of the expansions with unread rail caps (`capTurnsTyped_datumExpansionAt`,
from `length_turnCoords_cap_datumExpansionAt`). The origins and links of the tables of the route read only the lengths
of the port words, so they are the same at the typed ports (`routeTabOrig_typedPort`, `routeTabSteps_typedPort`).

A transport read relative to the current has the links of a transport (`entryLinks_transportReadS`): its new current
at the slot of its reader, its travelling letters at their inputs, when every letter transport is a natural coupon
keeping the slot of its travelling letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  trW foldWord length_foldWord transportLeafS transportFoldS transportReadS boundedRead PosSrc EntryLinks EntrySrcOK)

section ReadLinks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}

/-- The transport read reads one slot, at its new current. -/
theorem readSlots_transportReadS (X : Word) (N : ℕ) (hF : Forced R laws (transportFoldS lo cl tr tp tin tout X N)) :
    (readSlots (transportReadS lo cl tr tp tin tout X N)).length = 1 := by
  simp [transportReadS, readSlots, boundedRead, readSlots_forced _ hF]

variable (couponOut) in
/-- **The transport read has the links of a transport** (Lemmas 14.24 and 14.37): the new current at
the slot of its reader, every travelling letter at its input, no link; when every letter transport keeps the slot of
its travelling letter, and the letter transports at the letters of the word, the letters of `Q`, are natural
coupons. -/
theorem entryLinks_transportReadS (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (carries : Fin R.signature.coupons → Bool) (keeps : TransportKeepsS couponOut lo cl tp) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N)) (X : Word) (hX : ∀ x ∈ X, Q x) (N : ℕ) :
    EntryLinks laws couponOut carries (transportReadS lo cl tr tp tin tout X N)
      (.turn 0 :: (List.range (foldWord lo tr X N).length).map .inp) [] := by
  have hF : Forced R laws (transportFoldS lo cl tr tp tin tout X N) :=
    forced_transportFoldS_of (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout) natural X N hX
  refine ⟨by simp, fun o ho => ?_, by simp, fun ℓ σ hσ hc _ => ⟨fun k hk hne => ?_, by simp⟩⟩
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · show 0 < (readSlots (transportReadS lo cl tr tp tin tout X N)).length
      rw [readSlots_transportReadS X N hF]
      omega
    · show j < (foldWord lo tr X N ++ [cl N]).length
      simp only [List.length_append, List.length_singleton]
      omega
  · obtain ⟨sx, m, rfl, hsx, hm⟩ := SymPlGH.Record.Direct.SelWord.split_last hσ
    have hlx : sx.length = (foldWord lo tr X N).length := by
      have := congrArg List.length hsx
      simpa [SelWord.letters] using this
    rw [outSel_transportReadS]
    rcases k with _ | j
    · have hv : readVals (transportReadS lo cl tr tp tin tout X N) ℓ =
          readVals (boundedRead (S := R.signature) (cl (trW tr X N))) ℓ.2.2.2.1 := by
        have e1 : readVals (transportReadS lo cl tr tp tin tout X N) ℓ =
            readVals (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1 ++
              readVals (boundedRead (S := R.signature) (cl (trW tr X N))) ℓ.2.2.2.1 := rfl
        rw [e1, readVals_forced _ hF, List.nil_append]
      simp only [List.getD_cons_zero, PosSrc.valE, hv]
      rfl
    · have hj : j < (foldWord lo tr X N).length := by simpa using hk
      have hd := outSel_transportFoldS_drop_of (Q := Q) couponLetters keeps
        (fun X' N' hX' => forced_transportFoldS_of (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout)
          natural X' N' hX') X N hX ℓ.2.1 hc.1 sx m hsx hm
      have horig : (PosSrc.turn 0 :: (List.range (foldWord lo tr X N).length).map PosSrc.inp).getD (j + 1)
          .occOut = .inp j := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [horig, hd]
      simp only [PosSrc.valE, RecordDatum.posOf, List.getElem?_cons_succ, List.getElem?_append_left (hlx ▸ hj)]

end ReadLinks

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An entry with no origin and no link has its links.** -/
theorem entryLinks_replicate_occOut (laws : R.Laws)
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
    {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (n : ℕ) (hn : n = v.length) :
    EntryLinks laws couponOut carries e (List.replicate n .occOut) [] := by
  subst hn
  refine ⟨by simp, fun o ho => by rw [List.eq_of_mem_replicate ho]; trivial, by simp, fun ℓ σ _ _ _ =>
    ⟨fun k hk hne => absurd ?_ hne, by simp⟩⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate]

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Generic

section RouteLinks

end RouteLinks

section Typed

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X' : CompressedExpansion R.signature)
  (letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries' : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

variable (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

end Typed

section Caps

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The turn coordinates of a table node with an entry are the reader slots of the entry. -/
theorem turnCoords_table_of {X : CompressedExpansion R.signature} {ws : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]} {l : ℕ}
    {s t : ℕ × Bool} {e : OExpr R.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) :
    turnCoords X letterCup ws (.table l s t) = readSlots e := by
  simp only [turnCoords, he]

end Caps


section CapPairs

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}

end CapPairs

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)

end Island
end SymPlGH.Record.Direct
