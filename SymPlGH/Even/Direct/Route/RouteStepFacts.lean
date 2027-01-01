module

public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Replay.ReplayLiveLift
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst

/-!
# The facts of the steps of the elimination at the route

Lemmas 14.34, 14.36 and 14.37, read at the typed datum (Lemma 14.24). The twists of a slot twist fix
the identity slot permutation (`act_one_of_slotTwist`). The two ends of every
ribbon of a decorated replay carry mirrored tags (`tagsMirror_deco`, from the opposite entering flags and the equal
ranks of the two ends). The address after the program of the respelled state of the route reads the empty word
(`routeDeco_emptyPort`). The untyped letter of the typed datum letter of a dual letter of the route is the dual of the
untyped letter of the typed datum letter, so the reading of the typed datum gives a dual letter the start of the
letter when the decorated reading `D₀` does (`routeTD_startDual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Twist

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **A twist fixes the identity slot permutation**: it acts on the slot permutations by automorphisms. -/
theorem act_one_of_slotTwist (hτ : SlotTwist T A act readers hreaders τ) (t : H) : act t 1 = 1 :=
  map_one (actAut hτ.act hτ.mul t)

end Twist

section Mirror

/-- **The two ends of every ribbon of a decorated replay carry mirrored tags**: their entering flags are opposite and
their ranks equal at the same segment, read in opposite orders. -/
theorem tagsMirror_deco (Dd : ReplayDeco) (p : MacroState) :
    TagsMirror (Dd.prog p) (Dd.segsOf p) (Dd.entOf p) (Dd.rrOf p) :=
  tagsMirror_of (Dd.prog p) (Dd.segsOf p) (Dd.entOf p) (Dd.rrOf p) (Dd.entOf_dual p) (Dd.rrOf_dual p)

end Mirror

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The address after the program of the respelled state of the route reads the empty word**: every label starts
inside the derived program. -/
theorem routeDeco_emptyPort (p : MacroState) :
    portWordAt ((routeDeco X p).words (respellState p)) (((routeDeco X p).progOf (respellState p)).length, false) =
      [] :=
  portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1

/-- **The reading of the typed datum of the route gives a dual letter the start of the letter**
(Lemmas 14.34 and 14.37),
when the decorated reading `D₀` gives the dual letters of the route the starts of the letters: the
untyped letter of the typed datum letter of a dual letter is the dual letter of the untyped letter. -/
theorem routeTD_startDual {D₀ : DecoReading (routeRd X)}
    (hD : ∀ lab x, (D₀.start lab ((routeEx X).letterOf (dualLetter x))).val =
      (D₀.start lab ((routeEx X).letterOf x)).val)
    (hcount : ∀ a, (routeRd X).readerCount (routeUntyped X (routeTyping X) a) = (routeTDatum X).readerCount a)
    {H : Type} [Group H] [Fintype H] (vals : ℕ → (routeTDatum X).Perms) (Pd : DecoProgram)
    (act : H → (routeTDatum X).Perms → (routeTDatum X).Perms) (κ : ℕ → H) (lab : ℕ × ℕ) (y : Letter) :
    ((tdReading D₀ (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X)) hcount vals Pd act κ).start lab
      ((routeTD X (routeTyping X)).lo (dualLetter y)) : ℕ) =
      (tdReading D₀ (routeTD X (routeTyping X)).lo (routeUntyped X (routeTyping X)) hcount vals Pd act κ).start lab
        ((routeTD X (routeTyping X)).lo y) := by
  show (D₀.start lab (routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo (dualLetter y)))).val =
    (D₀.start lab (routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))).val
  rw [EvenDatumCore.lo_dual]
  unfold routeUntyped
  rw [untypedLetter_dualAt]
  exact hD lab ((Nat.unpair (untypedLetter ((routeTD X (routeTyping X)).lo y)).1).1,
    (untypedLetter ((routeTD X (routeTyping X)).lo y)).2)

end Route

end SymPlGH.Record.Direct
