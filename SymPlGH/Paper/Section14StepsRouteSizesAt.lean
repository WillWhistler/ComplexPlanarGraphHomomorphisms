module

public import SymPlGH.Paper.Section14StepsRouteSizes
public import SymPlGH.Paper.Section14StepsRouteNumberedAt

/-!
# The factors of the system have as many numbers as their dimension (Lemma 14.38(a) for the system)

At the typed datum of the route, a factor (a line letter: the carrier `W` of a tag, or a current, a pad or a
field current of a bank) has the dimension of the code that reads it, hence as many numbers as its
dimension (`routeTDatum_letterDim_eq_readerCount`). With the counting of the numbered parts this gives the
sizes of the matchings:

* `route_matching_sizes` (**Lemma 14.38(a)** for the factors of the system): the matching of every numbered
  part of a factor keeps the sizes of the simple blocks, `δ_{λ(γ')} = δ_{γ'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.StepsRouteNumbered SymPlGH.Paper.StepsRouteSizes
open scoped Matrix

/-- A unitary between two finite types identifies their cardinalities. -/
theorem card_eq_of_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) : Fintype.card m = Fintype.card n := by
  have h : ((Fintype.card m : ℕ) : ℂ) = ((Fintype.card n : ℕ) : ℂ) := by
    rw [← Matrix.trace_one (n := m) (R := ℂ), ← Matrix.trace_one (n := n) (R := ℂ), ← coiso, ← iso,
      Matrix.trace_mul_comm]
  exact_mod_cast h

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The code reading a key has as many points as the coordinates of the segment of the key. -/
theorem card_routeKeySort (k : EntranceTableKey D period phasePeriod DL DR) :
    Fintype.card ((routeCodes X).X (LocalCode.forget (routeKeySort C k))) =
      Fintype.card (entranceTableSegment D DL DR C k).Index := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;> exact Fintype.card_congr' rfl

/-- **A key has the dimension of the code that reads it.** -/
theorem card_routeKeySort_eq_dim (k : EntranceTableKey D period phasePeriod DL DR) :
    Fintype.card ((routeCodes X).X (LocalCode.forget (routeKeySort C k))) =
      (routeLetters X).dim (tableLetterIndex D DL DR k) := by
  rw [card_routeKeySort X k, ← card_eq_of_unitary _ (letterChange_iso (routeLetters X) k)
    (letterChange_coiso (routeLetters X) k), Fintype.card_fin]

/-- **An old letter of the route has the dimension of the code that reads it.** -/
theorem card_routeNameSort_eq_dim (R : RouteTyping) {n : ℕ} (h : n ∈ (routeTable X R).oldLetters) :
    Fintype.card ((routeCodes X).X (LocalCode.forget (routeNameSort X n))) = (routeTable X R).alphabet.dim n := by
  rw [routeNameSort_old X h, card_routeKeySort_eq_dim, routeName_dim_key X R h]

/-- **A typed line letter of the route has the dimension of its code**, at the letters of the typed names. -/
theorem typed_letterDim_eq_readerCount
    (j : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names).length))
    (hj : (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X)) (nameOf j)).isLine (orientOf j)) :
    (routeTDatum X).letterDim j = (routeTDatum X).readerCount j := by
  have hn : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names)[nameOf j]).1 ∈
      (routeKeyData X (routeTyping X)).names :=
    name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)
  have hj' : (routeLabelledName X (routeTyping X) _ hn).isLine (orientOf j) := by
    have e := LabelledName.typed_isLine (routeLabelledName X (routeTyping X) _ hn)
      (typedLift (ClassVariant D DL DR C)
        (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names)[nameOf j]).2)
    change (((routeLabelledName X (routeTyping X) _ hn).typed _).isLine (orientOf j)) at hj
    rw [e] at hj
    exact hj
  have hold := (routeLabelledName_isLine_iff X (routeTyping X) _ hn (orientOf j)).mp hj'
  change typedDimOf (routeTable X (routeTyping X)).alphabet.dim
      (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names)[nameOf j] =
    (routeTD X (routeTyping X)).family.slotCount (routeTD X (routeTyping X)).sort
      ((typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
        (routeLabelledName X (routeTyping X)) (nameOf j)).sort (orientOf j))
  refine Eq.trans ?_ ((routeTD X (routeTyping X)).full _).symm
  change _ = Fintype.card ((routeCodes X).X (LocalCode.forget (((routeLabelledName X (routeTyping X) _ hn).typed _).sort
    (orientOf j))))
  rw [forget_typed_sort, card_routeNameSort_eq_dim X (routeTyping X) hold]
  rfl

/-- **A factor of the system has as many numbers as its dimension**: at the typed datum of the route, a line
letter has the dimension of the code that reads it, and the numbers of that code are its points. -/
theorem routeTDatum_letterDim_eq_readerCount (j : Fin (routeTDatum X).letters) (hj : (routeML X).isLine j) :
    (routeTDatum X).letterDim j = (routeTDatum X).readerCount j := by
  rw [routeML_isLine X] at hj
  exact typed_letterDim_eq_readerCount X j hj

/-- **Lemma 14.38(a) for the factors of the system**: the matching of every numbered part of a factor keeps
the sizes of the simple blocks: `δ_{λ(γ')} = δ_{γ'}`. -/
theorem route_matching_sizes (a : Fin (routeTDatum X).letters) (hl : (routeML X).isLine a)
    (i : Fin ((routeTDatum X).readerCount a)) (c : Fin (routeML X).blocks) :
    (routeML X).size (routeMatching X ⟨a, i⟩ c) = (routeML X).size c :=
  sizes_of_matchings (routeML X) a (routeTDatum_letterDim_eq_readerCount X a hl)
    (fun i => routeMatching X ⟨a, i⟩) (fun i b c => routeMatching_spec X ⟨a, i⟩ hl b c) i c

end Route

end SymPlGH.Record.Direct
