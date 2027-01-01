module

public import SymPlGH.Even.Direct.TermRouteLaws
public import SymPlGH.Even.Direct.TermCombRoot

/-!
# The tables of the terms of the word nodes at the route are preserved

Lemma 14.36 (in its proof, a relabelled table is the pullback of a native support and is
preserved), with Lemma 14.37 and the quotient lemma of Lemma 12.4, at the typed datum, read at the lifts
(Lemma 13.25).

Every comb of the blocks of the word nodes is the comb of the input or the output term of a word node, which satisfies
`TermAt` (`termAt_in`, `termAt_out`). When at every word node the positions of the reader layers of its input and
output selected words, typed from the left lifts of its two words, have codes combining under the operation (the form
of `routeVisit_posCodeIn` and `routeVisit_posCodeOut`), every comb has its data at its root (`combAtRoot_of_termAt`),
and so the tables of all the entries of the terms are preserved (`termTabs_preserved_route`, from
`termTabs_preserved_of_combs`): the hypothesis `hpres` of the facts of the fold at the term tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, 𝔻 x (z₀ x))
  (hall : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd)

set_option quotPrecheck false in
/-- The atoms of the tokens at the reference tuple. -/
local notation "PB" => fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p

set_option quotPrecheck false in
/-- The token positions. -/
local notation "NT" => fun x => (rangeTP.run x).length

set_option quotPrecheck false in
/-- The word nodes. -/
local notation "WD" => fun x p => wordP.run (x, p)

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)

variable {laws : RT.Laws} {M : MoritaLines RT laws}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine (T.lo l a))

variable (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < RT.readerCount a)

set_option quotPrecheck false in
/-- The entries of the terms of the word nodes. -/
local notation "ES" x:max => termEntries (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x

set_option quotPrecheck false in
/-- The word of an entry at a tuple. -/
local notation "TW" x:max => termWordOf (ES x) (typedDecoProgram T lo tl (P x))
  (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (fun g => g.left)
  (slotOfLab slotVal hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x))
  (memOfLab hτ pairVal (labelsLab W K (FS) x) (labelsRds W K (FS) x))

include htab hlens hr hz0 hD0 hall hmemP hlineE hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The tables of the terms of the word nodes at the route are preserved** (for Lemma 14.36; the hypothesis
`hpres` of the facts of the fold at the term tables): when the operation preserves the domain, the class condition is
preserved on the typed words of line letters from a block satisfying the condition (`routeWordClassTestR`), and every
word node has facts at which the codes of the reader layers of its input and output selected words combine
(`termNodes_reads_of_visits`, from `routeVisit_posCodeIn` and `routeVisit_posCodeOut`). -/
theorem termTabs_preserved_route [RT.PrincipalReaders] (x : Context) (VC : WordClasses T M)
    (ok : H → Fin M.blocks → Bool)
    (hDom : PreservesRelation op (𝔻 x))
    (htestR : ∀ (W' : List (Fin R₀.letters)) (ρ' : H) (c : Fin M.blocks) (Kc : Fin VC.classes), ok ρ' c = true →
      (∀ y ∈ T.word W' (leftLift T.σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin (T.word W' (leftLift T.σ W' ρ')).length → Fin q =>
        ∃ pos, t = posCode hq (T.word W' (leftLift T.σ W' ρ')) pos ∧
          (M.leftOf (selectedAt (T.word W' (leftLift T.σ W' ρ')) pos) c).bind
            (VC.classOf (leftLift T.σ W' ρ')) = some Kc)
    (S : CouponSignature R₀.letters) (hpos : ∀ a, 0 < readers a)
    (hposN : ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd ∧
      ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z))) nd.E.1 (leftLift T.σ nd.E.1 nd.ρ) ∧
        ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z))) nd.E.2.1 (leftLift T.σ nd.E.2.1 nd.ρ)) :
    ∀ u < (ES x).length, ∀ c Kc, ok (termEntry (ES x) u).2.1 c = true →
      PreservesRelation op fun z => 𝔻 x z ∧
        (M.leftOf ((TW x) u z) c).bind (VC.classOf (termEntry (ES x) u).2.2) = some Kc := by
  refine termTabs_preserved_of_combs VC (wordTermBlocks (NT) (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x)
    (typedDecoProgram T lo tl (P x))
    (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (fun g => g.left)
    (slotOfLab slotVal hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x))
    (memOfLab hτ pairVal (labelsLab W K (FS) x) (labelsRds W K (FS) x)) (𝔻 x) ok hDom hq htestR ?_
  intro b ρ as hb hne
  have hcI := combIn_of_blockComb _ hb
  obtain ⟨p, k, hp, hk, rfl, hc⟩ := hb
  have hpN : p < (rangeTP.run x).length := by simpa [wordTermBlocks] using hp
  rw [getD_wordTermBlocks _ _ _ _ x hpN] at hk
  by_cases hw : wordP.run (x, p) = true
  swap
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hk
  simp only [hw, ↓reduceIte, Option.some.injEq] at hk
  subst hk
  obtain ⟨nd, hf, hrIn, hrOut⟩ := hposN p hpN hw
  have hPB := termPb_node lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP z0P htab z₀
    hz0 hD0 hf
  have hρ : (wordTokenBlock (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x p).1 = nd.ρ := by
    simp only [wordTokenBlock, hPB]
  rw [hρ] at hcI ⊢
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have has : (wordTokenBlock (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x p).2.1 =
        preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p)
          (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.1 nd.ρ) (nd.σin (z₀ x))) := by
      simp only [wordTokenBlock, hPB]
    rw [has] at hcI hne ⊢
    refine combAtRoot_of_termAt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x)
      (𝔻 x) (tabP.run x) (lensP.run x) slotVal pairVal gs hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x) dflt
      (htab x) (hlens x) hlo hdual hmate hunlo hsd
      (termAt_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
        slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hpN hw hf)
      hgs hslot hpair hcI (fun h => hne (by rw [h]; rfl)) (fun a ha l => ?_)
      ⟨_, combPositions_of_posOfReads T S hreaders hpos hq op (𝔻 x) _ nd.E.1 _ (fun z hz => hf.letIn z hz)
        hrIn⟩
    refine hlineE x p hpN hw nd hf a (List.mem_append_left _ ?_) l
    rw [← hf.letIn _ (hD0 x)]
    exact ha
  · have has : (wordTokenBlock (WD) (PB) (fun x => (kTermProgram arity W K FL).run x) x p).2.2 =
        preEntries ((kTermProgram arity W K FL).run x + atomBase (WD) (PB) x p + ((PB) x p).2.1.length)
          (atomsFrom T untyped (tabP.run x) (lensP.run x) (leftLift T.σ nd.E.2.1 nd.ρ) (nd.σout (z₀ x))) := by
      simp only [wordTokenBlock, hPB]
    rw [has] at hcI hne ⊢
    refine combAtRoot_of_termAt lo tl loT hτ untyped hcount hun (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) (κ x)
      (𝔻 x) (tabP.run x) (lensP.run x) slotVal pairVal gs hrc (labelsLab W K (FS) x) (labelsRds W K (FS) x) dflt
      (htab x) (hlens x) hlo hdual hmate hunlo hsd
      (termAt_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP z0P
        slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0 hall pairVal gs W K FL RS hmemP hpN hw hf)
      hgs hslot hpair hcI (fun h => hne (by rw [h]; rfl)) (fun a ha l => ?_)
      ⟨_, combPositions_of_posOfReads T S hreaders hpos hq op (𝔻 x) _ nd.E.2.1 _ (fun z hz => hf.letOut z hz)
        hrOut⟩
    refine hlineE x p hpN hw nd hf a (List.mem_append_right _ ?_) l
    rw [← hf.letOut _ (hD0 x)]
    exact ha

end Route

end SymPlGH.Record.Direct
