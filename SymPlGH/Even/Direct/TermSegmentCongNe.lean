module

public import SymPlGH.Even.Direct.TermSegmentCong
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# The labels of the segment of the terms at a reference tuple of the nonempty domains

Lemma 14.36, with the quotient lemma of Lemma 12.4.

The segment of the terms reads its atoms at a reference tuple `z₀ x`. A domain may be empty, and then every label is a
label congruence on it. So the reference tuple need lie in the domain only where the domain has a point
(`hD0 : ∀ x z, 𝔻 x z → 𝔻 x (z₀ x)`), and the facts of the word nodes are needed only there: the labels of the
segment are label congruences (`termSegment_congruent_ne`), by `termSegment_congruent` on the contexts with a
nonempty domain (`Program.restrictInput`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)

/-- **A label is a label congruence on an empty domain.** -/
theorem labelCongruence_of_empty {D Q : Type} {N : ℕ} {op : D → D → D → D} {S : (Fin N → D) → Prop}
    (h : ¬∃ z, S z) (l : (Fin N → D) → Q) : SymPlGH.Core.LabelCongruence op S l :=
  fun a _ _ _ _ _ ha => absurd ⟨a, ha⟩ h

section Segment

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
  (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x z, 𝔻 x z → 𝔻 x (z₀ x))

set_option quotPrecheck false in
/-- The atoms of the tokens at the reference tuple. -/
local notation "PB" => fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram (gs.map pairVal) dflt


include htab hlens hr hz0 hD0 hmemP hlo hdual hmate hunlo hsd hgs hslot hpair in
/-- **The labels of the readings of the segment of the terms are label congruences** (for Lemma 12.4), when
the reference tuple lies in every nonempty domain and the facts of the word nodes are given at the contexts with a
nonempty domain: `termSegment_congruent` on those contexts, and no condition on an empty domain. -/
theorem termSegment_congruent_ne [RT.PrincipalReaders] (hDom : ∀ x, PreservesRelation op (𝔻 x))
    (S : CouponSignature R₀.letters)
    (hpos : ∀ a, 0 < readers a)
    (hposN : ∀ x, (∃ z, 𝔻 x z) → ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd ∧
      ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σin z))) nd.E.1 (leftLift T.σ nd.E.1 nd.ρ) ∧
        ReadsCombine T S hreaders hpos hq op (𝔻 x) (fun z => untypeSel readers untyped hun
          (DecoSel.den (typedDecoProgram T lo tl (P x)) (tdReading (D₀ x z) loT untyped hcount
            (fun h => (pv x z h).left) (P x) act (κ x)) (nd.σout z))) nd.E.2.1 (leftLift T.σ nd.E.2.1 nd.ρ)) :
    (TS).Congruent op 𝔻 := by
  intro x lv hlv
  by_cases hne : ∃ z, 𝔻 x z
  swap
  · exact labelCongruence_of_empty hne _
  let pr : Context → Prop := fun x => ∃ z, 𝔻 x z
  let valP : Program {x // pr x} Context (BitEncoding.restrict bits pr) bits :=
    (Program.identity bits).restrictInput
  let visP' := visP.comp (((valP.comp ((projectFirst _ _).comp (projectFirst _ _))).fanout
    ((projectSecond _ _).comp (projectFirst _ _))).fanout (projectSecond _ _))
  have hr' : ∀ x : {x // pr x}, rangeTP.restrictInput.run x = List.range (rangeTP.restrictInput.run x).length :=
    fun x => hr x.1
  have hrds : (termSegment T readers hreaders untyped hun slotVal (fun x : {x // pr x} => arity x.1)
      rangeTP.restrictInput wordP.restrictFirstInput visP' z0P.restrictInput tabP.restrictInput lensP.restrictInput
      memLabProgram.restrictFirstInput (gs.map pairVal) dflt).rdsProgram.run ⟨x, hne⟩ = (TS).rdsProgram.run x := by
    rw [termSegment_rdsP_run (hr := hr'), termSegment_rdsP_run (hr := hr)]
    rfl
  have hlab : (termSegment T readers hreaders untyped hun slotVal (fun x : {x // pr x} => arity x.1)
      rangeTP.restrictInput wordP.restrictFirstInput visP' z0P.restrictInput tabP.restrictInput lensP.restrictInput
      memLabProgram.restrictFirstInput (gs.map pairVal) dflt).lab ⟨x, hne⟩ lv.1 = (TS).lab x lv.1 := by
    funext a
    rw [termSegment_lab, termSegment_lab]
    rfl
  have h := termSegment_congruent (bits := BitEncoding.restrict bits pr) lo tl loT hτ untyped hcount hun
    (fun x => arity x.1) (fun x => st x.1) (fun x => tw x.1) (fun x => P x.1) (fun x => Γ x.1) hq hop
    (fun x => pv x.1) (fun x => D₀ x.1) (fun x => κ x.1) (fun x => 𝔻 x.1) visP' tabP.restrictInput
    lensP.restrictInput rangeTP.restrictInput wordP.restrictFirstInput z0P.restrictInput slotVal
    memLabProgram.restrictFirstInput dflt (fun x => htab x.1) (fun x => hlens x.1) (fun x => hr x.1)
    (fun x => z₀ x.1) (fun x => hz0 x.1) (fun x => hD0 x.1 _ x.2.choose_spec) pairVal gs
    (fun x => hmemP x.1) hlo hdual hmate hunlo hsd hgs hslot hpair (fun x => hDom x.1) S hpos
    (fun x p hp hw => by
      obtain ⟨nd, hf, h₁, h₂⟩ := hposN x.1 x.2 p hp hw
      exact ⟨⟨nd.ρ, nd.E, nd.σin, nd.σout⟩, ⟨hf.vis, hf.noDupIn, hf.noDupOut, hf.letIn, hf.letOut, hf.parIn,
        hf.parOut⟩, h₁, h₂⟩) ⟨x, hne⟩ lv (hrds ▸ hlv)
  rw [hlab] at h
  exact h

end Segment

end SymPlGH.Record.Direct
