module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveCoupon
public import SymPlGH.Even.Direct.Lifted.LiftedLiveInstance
public import SymPlGH.Even.Direct.Lifted.LiftedCutSlots
public import SymPlGH.Even.Direct.Lifted.LiftedCutReturns
public import SymPlGH.Even.Direct.NodeCover

/-!
# The live vertices of a terminal state at the lifts

Lemma 14.34, read at the lifts. The expression of
a coupon vertex with its reads is its occurrence with the reads of the strand starts of the state
(`nodeExprReadsC_coupon`), that of an owner its recipe with compiled caps with these reads (`nodeExprReadsC_owner`).
So a coupon vertex is live by `liveOK_couponL`. An owner is live off the cut pairs of its circles
(`liveOK_ownerVertexL`, from `liveOK_withReadsFL`): its carried positions are those of its recipe, the readers of its
cuts and the returns of its circles (`passCarried_cover`), with those of its reads; at a compatible reading the
variable of every cut holds the slot of its return (`retSlots_ownerL`). At the typed datum the return is carried at a
reading whose variable holds the oracle value at the return slot (`hretO_td`, from `RetOracleL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation}

section Exprs

variable {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)

/-- **The expression of a coupon vertex with its reads** is its occurrence with the reads of the strand starts. -/
theorem nodeExprReadsC_coupon (capOf : MacroState → ℕ → CExpr R.signature) (p : MacroState) (v : MacroVertex) (l : ℕ)
    (k : Fin R.signature.coupons) (hl : v.1 = .inl l) (hL1 : NT.listOne l = false)
    (hk : NT.occNode l (rowWord (compressWords progOf addrOf p) (addrOf p) v.2) = some k) :
    nodeExprReadsC X NT T progOf addrOf raOf capOf p v =
      withReads (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false)))
        (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
        (occExpr k) := by
  rw [nodeExprReadsC, nodeExprC_coupon NT T progOf addrOf raOf p v l k hl hL1 hk]

/-- **The expression of an owner with its reads** is its recipe with compiled caps with the reads of the strand
starts. -/
theorem nodeExprReadsC_owner (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (p : MacroState) (v : MacroVertex)
    (recipe : Recipe) (hrec : v.1 = .inr recipe) :
    nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p v =
      withReads (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false)))
        (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 (startPieces progOf addrOf p)
        (recipeC NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) recipe) := by
  rw [nodeExprReadsC, nodeExprC_owner NT T progOf addrOf raOf cutsAtOf p v recipe hrec]

end Exprs

section OwnerL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (rail : Letter → Bool)

/-- **An owner vertex is live at the lifts off the cut pairs of its circles** (Lemma 14.34): a node in order at the
lifts off the return slots of the cuts of its recipe, at the carried positions of its recipe but the returns and those
of its reads `RD`, whose expression is its recipe with compiled caps with its reads and whose carried positions are
those of its recipe and of its reads; with the hypotheses of `liveOK_withReadsFL` on its readings, carried positions,
admissible values, strands and read runs, every cut variable linked off the pairs to the slot of its return (`hlinkR`),
and at every return the oracle carrying it (`hretO`). The variable of every cut holds the
slot of its return at a compatible reading by `retSlots_ownerL`. -/
theorem liveOK_ownerVertexL (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    (recipe : Recipe) (RD : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (ρ : H)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws (recipeC NT ws ra cutsAt recipe) = (rowWord ws addr row).map X.letterOf)
    (x : NodeWG R₀.signature R₀) (mk : StartMarks)
    (hx : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx3 : x.2.2.2 = passCarried NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD)
    (hE : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ ((passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 []).map Prod.snd)
      (passCarriedR NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD) row x)
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe) (hW : WordsOK NT ws ra cutsAt segsAt P X carries recipe)
    (hin : inLen ws (recipeC NT ws ra cutsAt recipe) = 0) (hmk : MarksOK X ws letterCup x.1 mk)
    (htyp : LetTyped X ws (recipeC NT ws ra cutsAt recipe))
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt recipe))
    (hrank : NodeRankAbsR ent rr segs rd row x.2.1)
    (hRdR : ∀ ρ leaf (y : List (Fin d)), Rd ρ leaf x.1 y → ReadsRange x.1 y)
    (hRdOcc : ∀ ρ leaf (y y' : List (Fin d)), Rd ρ leaf x.1 y → Rd ρ leaf x.1 y' →
      ∀ i : ℕ, (CExpr.varKinds x.1)[i]? = some none → y[i]? = y'[i]?)
    (hOr : ∀ ρ leaf fr (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      ∃ y₀ : List (Fin d), Rd ρ leaf x.1 y₀ ∧
        (∀ e ∈ passCarriedR NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD,
          Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) ∧
        ∀ i, (∀ e ∈ passCarriedR NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD, e.2.2 ≠ i) → y₀[i]? = y[i]?)
    (hCrC : ∀ ρ (y y' : List (Fin d)) j i g, slotVal y i = slotVal y' i → Cr ρ x.1 y j i g → Cr ρ x.1 y' j i g)
    (hwig : ∀ ρ leaf fr J (g : RT.Perms), Adm ρ x.1 leaf fr →
      Adm ρ x.1 leaf (Function.update fr J (mr.ι g * fr J)))
    (hGl : ∀ ρ leaf fr, Adm ρ x.1 leaf fr →
      (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).map (fun s => RT.readerCount s.1) =
        (outLettersC X ws x.1).map R₀.readerCount)
    (starts : List ℕ)
    (hstarts : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y t y₀ : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      StartPrem X ws letterCup D₀ mk x.1 y t → Rd ρ leaf x.1 y₀ →
      (∀ e ∈ passCarriedR NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD,
        Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      (∀ i, (∀ e ∈ passCarriedR NT ws ra cutsAt segsAt cw cv P recipe 0 0 [] ++ RD, e.2.2 ≠ i) → y₀[i]? = y[i]?) →
      ∀ v ∈ starts, slotVal y v = slotVal y₀ v)
    (hconn : ConnAnchoredF X ws letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 []).map Prod.snd)
      (recipeC NT ws ra cutsAt recipe) (rowTags P segs ent rr row) starts)
    (hvars : ∀ e ∈ x.2.2.2, e.2.2 < nVars (recipeC NT ws ra cutsAt recipe) →
      ∃ a, ((∃ m, m < (rowTags P segs ent rr row).length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 []).map Prod.snd)
        (recipeC NT ws ra cutsAt recipe)) (.inl (.var e.2.2)) a)
    (hW' : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length)
    (hrd : ∀ q ∈ row, ∀ i < (segs q.1).length, (ent q).getD i false = true → (rd q).getD i false = true →
      ∃ st ∈ pieces, readPort endOf st = q ∧
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
          (((portSegsW segs q).take i).map fun s => P.len s.1).sum ∧
        P.len ((portSegsW segs q).getD i (0, false)).1 = 1 ∧
        ∀ v, (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (nVars (recipeC NT ws ra cutsAt recipe)) pieces → v ∈ starts)
    (hretO : ∀ p ∈ passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 [], ∀ (ρ : H) (leaf fr : ℕ → mr.M)
      (y : List (Fin d)), Adm ρ x.1 leaf fr →
      slotVal y p.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) p.2 →
        Cr ρ x.1 y p.1.2.1 p.1.2.2 (p.1.1.eval leaf fr))
    (hlinkR : ∀ p ∈ passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 [],
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 []).map Prod.snd)
        (recipeC NT ws ra cutsAt recipe)) (.inl (.var p.1.2.2)) (.inl (.turn p.2))) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ row x mk := by
  refine liveOK_withReadsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
    P D₀ mr Adm wv pl segs addr ent rd rr Rd Cr couponLettersL _ _
    (passCuts NT ws ra cutsAt segsAt cw cv X letterCup recipe 0 0 0 []) letter endOf e0 row hnd he0 pieces _ hpieces
    hout x mk hx hE (fun e he => ?_) hin hmk htyp htabs hrank hRdR hRdOcc hOr hCrC hwig hGl starts hstarts hconn hvars
    hW' hrd (fun q hq ρ leaf y t hR ht hc => ?_) hretO hlinkR
  · rw [hx3, List.mem_append] at he
    rcases he with he | he
    · rcases passCarried_cover NT ws ra cutsAt segsAt cw cv P X letterCup recipe 0 0 0 [] e he with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr h
    · exact Or.inl (List.mem_append_right _ he)
  · have hRR := hRdR ρ leaf y hR
    rw [hx] at hRR ht hc
    exact retSlots_ownerL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
      (fun i => (y[i]?).getD (code 1)) [] NT ra cutsAt segsAt cw cv rail P hact1 couponLettersL hws hrl hcutRail
      recipe letter endOf e0 addr row pieces hcr hW hin htyp htabs q hq ρ y t hRR.1 hRR.2
      (fun i hi => by
        have hiy : i < y.length := by
          rw [hRR.1]; exact (List.getElem?_eq_some_iff.mp hi).1
        simp [List.getElem?_eq_getElem hiy])
      ht (LiftedLetters.strandCompatibleCFL_of T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
        [] ρ _ 0 y t [] hc) List.not_mem_nil

end OwnerL

section RetTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (outP : CExpr R₀.signature → H)
  (Adm : H → CExpr R₀.signature → (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) →
    (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)

end RetTD

end SymPlGH.Record.Direct
