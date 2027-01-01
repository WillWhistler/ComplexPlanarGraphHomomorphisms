module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerEnds
public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerValue
public import SymPlGH.Even.Direct.TypingStarts

/-!
# The inner starts of an owner are typed by its values

Lemma 14.34 (of several starts of a strand one is chosen and its slot transported), Lemmas 14.35 and 14.37, at the
typed datum (Lemma 14.37).

An inner start of an owner recipe (`OwnerInner`) is the anchor of the cut strand of an end, off the places of the target
at which a strand enters: an end off the rails at which a strand starts its letter inside an occurrence of an output
letter or at a current end of a transport, or the first end of a cut of a circle. The value of the owner there is the
unit, so the end is typed by its value at every reading of the node at which the starts of the owner are marks
(`endTyped_ownerInner`). The starts of an owner are typing starts of its node (`ownStarts_typingMarks`), its start
marks those of its marks (`startMarks_sub_ownerMarksF`). The sort of a lifted letter does not change under the dual
(`letterSort_lo_sigma_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **An inner start of an owner recipe** (Lemma 14.34): the anchor of the cut strand of an end, off the places of the
target at which a strand enters; an end off the rails at which a strand starts its letter inside an occurrence of an
output letter or at a current end of a transport, or the first end of a cut of a circle. -/
def OwnerInner (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (tl : ℕ) (lab : ℕ → List LabelSeg) (r : Recipe) (a : (ℕ × ℕ) × Bool) : Prop :=
  (∃ e, ownerAnchor ws0 listOne tsrc rail lab r e = a ∧
      Expr.CutLinked ws0 listOne tsrc (Expr.ownerCut ws0 listOne tsrc rail r) r a e) ∧
    ¬ (a ∈ Expr.tgtEnds ws0 r ∧ Expr.endOut lab a = false) ∧
    ((Expr.AnchorEnd ws0 listOne tl r a ∧ Expr.endOut lab a = false ∧ rail (Expr.letterOf ws0 a.1) = false) ∨
      ∃ x ∈ Expr.circleCutsOf ws0 listOne tsrc rail r, a = (x, false))

section Marks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]

/-- **The start marks of an owner are marks of its node** (Lemma 14.34): its marks begin with them. -/
theorem startMarks_sub_ownerMarksF (NT : NodeTables R.signature) (progOf : MacroState → DecoProgram)
    (addrOf raOf : MacroState → ℕ → ℕ) (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
    (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (p : MacroState) (v : MacroVertex)
    (recipe : Recipe) :
    startMarks (compressDeco progOf addrOf p)
        (passCarriedR NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p)
          (cwDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v)
          (cvDecoOf NT progOf addrOf raOf cutsAtOf segsAt memOf p v) (compressDeco progOf addrOf p) recipe 0 0 [])
        (recipeStartF NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p) (segsAt p) recipe 0) ⊆
      (ownerMarksF NT progOf addrOf raOf cutsAtOf segsAt memOf p v recipe).1 :=
  fun _ hm => List.mem_append_left _ hm

end Marks

section Inner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {cw cv : ℕ → List AccTerm}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin R₀.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail : Letter → Bool}
  {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
  {ws0 : WordProgram} {listOne : ℕ → Bool} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
  {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg}

/-- **The starts of an owner are typing starts of its node** (Lemma 14.34): its start marks, marks of the node, lie
below the variables of its expression. -/
theorem ownStarts_typingMarks (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    (fresh : ℕ × ℕ → Bool) {n : ℕ} (hn : nVars (recipeC NT ws ra cutsAt r) ≤ n) {mk : StartMarks}
    (hmk : startMarks P (passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 []) (recipeStartF NT ws ra cutsAt segs r 0) ⊆
      mk.1) :
    ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true → (carriedLabel P e, e.2.2) ∈ (typingMarks fresh n mk).1 := by
  intro e he hs
  have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws r 0 0 [] F.words F.atoms
    (by simp [F.src]) e (passCarriedR_sub NT ws ra cutsAt segs cw cv P r 0 0 [] e he)
  rw [mem_typingMarks]
  exact ⟨hmk ((mem_startMarks P).mpr ⟨e, he, hs, rfl⟩), Or.inl (by omega)⟩

/-- **An inner start of an owner is typed by its value** Lemmas 14.34, 14.35 and 14.37: the value
of the owner there is the unit, at every reading of the node at which the starts of the owner are marks, the segments
of its letters being letter nodes and every circle cut a cut of its cap. -/
theorem endTyped_ownerInner
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a) {p : MacroState}
    {v : MacroVertex} {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK p.1.1
      listOne transportLabel coreOf chartL (ownerLab listOne (letterSrcAt transportLabel coreOf) p v) r)
    (hnode : ∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), ∃ q, P.node σ.1 = .letter q)
    (hcutC : ∀ x ∈ Expr.circleCutsOf p.1.1 listOne (letterSrcAt transportLabel coreOf) rail r,
      x.2 ∈ (cutsAt x.1).map Prod.fst)
    {mk : StartMarks}
    (hmk : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true → (carriedLabel P e, e.2.2) ∈ mk.1)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    ∀ (ρ : H) (leaf fr : ℕ → H),
      ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) ρ →
      ∀ a, OwnerInner p.1.1 listOne (letterSrcAt transportLabel coreOf) rail transportLabel
          (ownerLab listOne (letterSrcAt transportLabel coreOf) p v) r a →
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ
          ((ownerVal listOne (letterSrcAt transportLabel coreOf) rail NT ws ra cutsAt segs p
            (anchorValue listOne (letterSrcAt transportLabel coreOf) rail NT p v r) v r a).eval leaf fr) a := by
  intro ρ leaf fr hreads a ha
  obtain ⟨⟨e, hae, hlink⟩, hnot, hcase⟩ := ha
  rw [ownerVal_anchor_eq_one hae hlink hnot]
  exact endTyped_inner hdual hws hrl F hnode hcutC ρ
    (fun j hj => getElem?_varLifts_withReads T X ws e0 addr letter endOf row pieces _ ρ hj) hreads hmk hcase

end Inner

end SymPlGH.Record.Direct
