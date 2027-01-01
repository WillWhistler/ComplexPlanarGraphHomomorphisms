module

public import SymPlGH.Paper.Section14SupportsLabelWire

/-!
# The permitted lists of the route are preserved (Lemma 14.53)

Lemma 14.53 proves that (a) the set `𝒮_Λ` of the permitted lists of a leaf is the support of the table of a
diagram of the scheme, and (b) so is, for every wire of the family, the set of the triples `(g, x, g(x))`; both are
therefore preserved. This file states the conclusion of (a) at the typed datum of the route, the same datum and
hypotheses as for the conclusion of (b) (`routeTD_actionGraph_preserved_labelWire`).

* `routeTD_permitted_preserved`: **`𝒮_Λ` is preserved**: every operation preserving the supports of the members
  of the family of the labelled frame preserves the slot blocks of the permitted lists of every coupon at every
  class (each list written as the tuple of its values);
* `routeTD_permitted_and_actionGraph_preserved`: **both are preserved**, (a) and (b) together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PermittedSupports

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping}

/-- **Lemma 14.53, the conclusion of (a): the permitted lists of the route are preserved.** At the typed datum of
the route, every operation preserving the supports of the members of the family of the labelled frame preserves
the slot blocks of the permitted lists of every coupon at every class. -/
theorem routeTD_permitted_preserved (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (laws : ((routeTD X R).datum f conj).Laws)
    (A : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      readers a)
    (ML : MoritaLines ((routeTD X R).datum f conj) laws)
    (laws₀ : ((routeDatumAt X R).datum f conj).Laws) {q' d : ℕ}
    (hq : ((routeTD X R).datum f conj).slotWidth ≤ q')
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X R).datum f conj).Perms →
      ((routeTD X R).datum f conj).Perms}
    (hA : TwistLaws ((routeTD X R).datum f conj) A act)
    (hT : TwistsLetters A (routeLifted (routeTD X R) f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (H : TypedCouponsOf (routeTD X R) s (routeDatumAt X R)) (code : ((routeTD X R).datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, ((routeTD X R).datum f conj).readerCount b ≤ d)
    {op : Fin q' → Fin q' → Fin q' → Fin q'}
    (hop : ∀ m (F : (Fin m → Fin q') → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots ((routeTD X R).datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (routeSignature (routeDatumAt X R) f conj).coupons)
    (β : (routeLifted (routeTD X R) f conj s).ExtClass ML) :
    PreservesRelation op (SlotBlockRel ((routeTD X R).datum f conj) hq
      ((routeLifted (routeTD X R) f conj s).permitted ML (routeMat (routeDatumAt X R) f conj) A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β)) :=
  routePermitted_preserved (routeTD X R) (routeDatumAt X R) f conj s laws A readers hreaders ML laws₀ hq hA hT
    mate hA1 hf₀ hf (RingHom.id _) (fun _ => rfl) H code hrd hop k β

/-- **Lemma 14.53: both are preserved.** At the typed datum of the route, at Morita lines whose lines are the
orientations of the typed names and total on the right, every operation preserving the supports of the members of
the family of the labelled frame preserves (a) the slot blocks of the permitted lists `𝒮_Λ` of every coupon at
every class and (b) the action graph of these permitted lists at every sort. -/
theorem routeTD_permitted_and_actionGraph_preserved (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (laws : ((routeTD X R).datum f conj).Laws)
    (A : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      readers a)
    (ML : MoritaLines ((routeTD X R).datum f conj) laws)
    (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))
    (hcol : ∀ x, ML.isLine x → ∀ i c, ∃ b, 0 < ML.mult x i b c)
    (laws₀ : ((routeDatumAt X R).datum f conj).Laws) {q' d : ℕ}
    (hq : ((routeTD X R).datum f conj).slotWidth ≤ q')
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((routeTD X R).datum f conj).Perms →
      ((routeTD X R).datum f conj).Perms}
    (hA : TwistLaws ((routeTD X R).datum f conj) A act)
    (hT : TwistsLetters A (routeLifted (routeTD X R) f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (H : TypedCouponsOf (routeTD X R) s (routeDatumAt X R)) (code : ((routeTD X R).datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, ((routeTD X R).datum f conj).readerCount b ≤ d)
    (hdim : ∀ a, 0 < (routeLifted (routeTD X R) f conj s).dim a)
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ x, Fin (((routeTD X R).datum f conj).slots x))}
    (hτ : SlotTwist (routeLifted (routeTD X R) f conj s) A act readers hreaders τ)
    {op : Fin q' → Fin q' → Fin q' → Fin q'}
    (hop : ∀ m (F : (Fin m → Fin q') → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots ((routeTD X R).datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (routeSignature (routeDatumAt X R) f conj).coupons)
    (β : (routeLifted (routeTD X R) f conj s).ExtClass ML) :
    PreservesRelation op (SlotBlockRel ((routeTD X R).datum f conj) hq
      ((routeLifted (routeTD X R) f conj s).permitted ML (routeMat (routeDatumAt X R) f conj) A readers
        ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β)) ∧
    ∀ x : ((routeTD X R).datum f conj).sorts,
      PreservesRelation op (ActionGraphRel ((routeTD X R).datum f conj) hq τ
        ((routeLifted (routeTD X R) f conj s).permitted ML (routeMat (routeDatumAt X R) f conj) A readers
          ((routeLifted (routeTD X R) f conj s).liftedReader readers hreaders) k β)
        (nodeTwist (routeLifted (routeTD X R) f conj s).σ ((routeSignature (routeDatumAt X R) f conj).input k)
          ((routeSignature (routeDatumAt X R) f conj).output k) β.lift) x) :=
  ⟨routeTD_permitted_preserved f conj s laws A readers hreaders ML laws₀ hq hA hT mate hA1 hf₀ hf H code hrd hop k β,
    fun x => routeTD_actionGraph_preserved_labelWire f conj s laws A readers hreaders ML hML hcol laws₀ hq hA hT mate
      hA1 hf₀ hf H code hrd hdim hτ hop k β x⟩


end SymPlGH.Paper.PermittedSupports
