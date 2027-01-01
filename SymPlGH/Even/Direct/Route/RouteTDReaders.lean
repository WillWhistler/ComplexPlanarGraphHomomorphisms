module

public import SymPlGH.Even.Direct.Route.RouteTypedDatum
public import SymPlGH.Even.Direct.Route.RouteDatumAt

/-!
# The readers of the typed letters of the route

Lemma 14.24: a typed letter has the carrier of its untyped letter, and its
reader is the balanced action on that carrier, so the typed copies of a letter have the readers of the letter at every
lift. At the route the reader count of a letter of a datum is the number of slots of the code reading it, which is the
number of points of that code (`full`); both frames are the local family of the route, whose codes have the points of
their physical codes. The code reading a typed name is the code reading its name relabelled by the lift, with the same
physical code (`forget_typed_sort`), and the code reading a name of the datum of the route is the code
read off its letter (`routeNameCarriers_sort`). So the typed copies of a letter of the datum of the route
(`routeDatumAt`) have its reader count at every lift in the typed datum of the route (`routeTD`)
(`routeTD_readerCount_lifted`).

The reading of the typed decorated program reads a typed letter through its untyped letter (`routeUntyped`): the
letter of the datum of the route carrying the name of its typed name in its orientation. It has the reader count of the
typed letter (`routeUntyped_readerCount`), and it undoes the lift of a letter (`routeUntyped_lo`), the names of the
route being distinct.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

/-! ## The codes reading the names -/

section Sorts

/-- The carriers of a name moved along an equality of dimensions are read by the same codes. -/
theorem NameCarriers.castDim_sort {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n n' : ℕ} (h : n = n')
    (N : NameCarriers F n) (o : Bool) : (NameCarriers.castDim h N).sort o = N.sort o := by
  subst h
  rfl

/-- **A letter of the datum of the names is the letter of its own name**, when the names are distinct. -/
theorem EvenDatumCore.lo_untypedLetter {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C₀ : EvenDatumCore K' e names dimOf) (hnd : names.Nodup) (a : Fin (2 * names.length)) :
    C₀.lo (untypedLetter a) = a := by
  have hi : C₀.nameIdx names[nameOf a] = nameOf a := by
    have h : names.idxOf names[nameOf a] = (nameOf a).val :=
      List.Nodup.idxOf_getElem hnd (nameOf a).val (nameOf a).isLt
    have hlt : names.idxOf names[nameOf a] < names.length := by
      rw [h]
      exact (nameOf a).isLt
    unfold EvenDatumCore.nameIdx
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext h
  change nameLetter (C₀.nameIdx names[nameOf a]) (orientOf a) = a
  rw [hi]
  exact nameLetter_nameOf a

end Sorts

/-! ## The readers at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **A name of the route is read by the code read off its letter** (Lemmas 13.23 and 14.24): an old letter by the
code reading the letter of its key, the strand `A_R` by the pointed code of the shore R, `A_L` and the host by that of
the shore L. -/
theorem routeNameCarriers_sort (i : Fin (routeKeyData X R).names.length) (o : Bool) :
    (routeNameCarriers X R i).sort o = routeNameSort X (routeKeyData X R).names[i] := by
  unfold routeNameCarriers
  split_ifs with h hR
  · rw [NameCarriers.castDim_sort, routeNameSort_old X h]
    generalize (routeLetters X).keyOf (routeKeyData X R).names[i] = k
    rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;> rfl
  · rw [routeNameSort_strandR X h hR]
    rfl
  · rw [routeNameSort_strandL X h hR]
    rfl

/-- **The code reading a typed name of the route has the physical code of the code reading its name.** -/
theorem routeTD_forget_letterSort (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)
    (o : Bool) :
    LocalCode.forget ((routeTD X R).letterSort i o) = LocalCode.forget
      (routeNameSort X (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1) := by
  show LocalCode.forget (((routeLabelledName X R _
    (name_mem_of_mem_typedNames _ (List.getElem_mem _))).typed _).sort o) = _
  exact forget_typed_sort _ _ o

/-- **The name of a typed letter of a letter of the route is the name of the letter.** -/
theorem name_routeLifted_lo (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X R).names.length)) :
    (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[
      nameOf ((routeLifted (routeTD X R) f conj s).lo l a)]).1 = (routeKeyData X R).names[nameOf a] := by
  change (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[
    nameOf ((routeTD X R).lo (typedLetter s (untypedLetter a) l))]).1 = _
  have hu := untypedLetter_lo (routeTD X R) (x := typedLetter s (untypedLetter a) l)
    (typedName_mem _ (List.getElem_mem _) _)
  have h1 := congrArg (fun x : Letter => (Nat.unpair x.1).1) hu
  simpa [untypedLetter, typedLetter] using h1

/-- **The typed copies of a letter of the route have the readers of the letter at every lift** (Section 13). -/
theorem routeTD_readerCount_lifted (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
    (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length)) :
    ((routeTD X R).datum f conj).readerCount ((routeLifted (routeTD X R) f conj s).lo l a) =
      ((routeDatumAt X R).datum f conj).readerCount a := by
  show (routeTD X R).family.slotCount (routeTD X R).sort ((routeTD X R).letterSort _ _) =
    (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _)
  rw [(routeTD X R).full, (routeDatumAt X R).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((routeTD X R).letterSort _ _)) =
    (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf a)).sort (orientOf a)))
  rw [routeTD_forget_letterSort, name_routeLifted_lo, routeNameCarriers_sort]

/-- **The untyped letter of a typed letter of the route**: the letter of the datum of the route carrying the name of
its typed name, in its orientation. -/
def routeUntyped (b : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) :
    Fin (2 * (routeKeyData X R).names.length) :=
  (routeDatumAt X R).lo ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2)

/-- **A typed letter of the route has the readers of its untyped letter.** -/
theorem routeUntyped_readerCount (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (b : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) :
    ((routeDatumAt X R).datum f conj).readerCount (routeUntyped X R b) =
      ((routeTD X R).datum f conj).readerCount b := by
  have hmem : (Nat.unpair (untypedLetter b).1).1 ∈ (routeKeyData X R).names :=
    name_mem_of_mem_typedNames _ (List.getElem_mem _)
  have hname : (routeKeyData X R).names[nameOf (routeUntyped X R b)] = (Nat.unpair (untypedLetter b).1).1 :=
    congrArg Prod.fst (untypedLetter_lo (routeDatumAt X R) (x := ((Nat.unpair (untypedLetter b).1).1,
      (untypedLetter b).2)) hmem)
  show (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _) =
    (routeTD X R).family.slotCount (routeTD X R).sort ((routeTD X R).letterSort _ _)
  rw [(routeTD X R).full, (routeDatumAt X R).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf (routeUntyped X R b))).sort _)) =
    (routeCodes X).X (LocalCode.forget ((routeTD X R).letterSort _ _))
  rw [routeTD_forget_letterSort, routeNameCarriers_sort, hname]
  rfl

/-- **The untyped letter of the typed letter of a letter of the route at a lift is the letter.** -/
theorem routeUntyped_lo (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X R).names.length)) :
    routeUntyped X R ((routeLifted (routeTD X R) f conj s).lo l a) = a := by
  have hn := name_routeLifted_lo X R f conj s l a
  have ho : orientOf ((routeLifted (routeTD X R) f conj s).lo l a) = orientOf a := by
    change orientOf ((routeTD X R).lo (typedLetter s (untypedLetter a) l)) = _
    simp [EvenDatumCore.lo, typedLetter, untypedLetter]
  have h : ((Nat.unpair (untypedLetter ((routeLifted (routeTD X R) f conj s).lo l a)).1).1,
      (untypedLetter ((routeLifted (routeTD X R) f conj s).lo l a)).2) = untypedLetter a := by
    simp only [untypedLetter]
    rw [hn, ho]
  unfold routeUntyped
  rw [h]
  exact EvenDatumCore.lo_untypedLetter (routeDatumAt X R) (routeNames_nodup X R) a

end Route

end SymPlGH.Record.Direct
