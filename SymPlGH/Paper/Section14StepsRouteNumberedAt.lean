module

public import SymPlGH.Paper.Section14StepsRouteNumbered
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteDualLines
public import SymPlGH.Even.Direct.Route.RouteOwnerTablesL
public import SymPlGH.Even.Direct.Route.RouteTableLeafL

/-!
# Numbered parts, strings and duals of the factors of the system (Lemmas 14.32, 14.33, 14.38(c))

At the Morita lines of the typed datum of the route (`routeML`), whose line letters are the factors of
the system with a numbering adjoined:

* `route_numberedParts` (**Lemma 14.32**): every numbered part of a factor matches the simple blocks on its
  left bijectively with those on its right: `mult a i b c = [b = e c]`;
* `routeML_dualLines`: the dual letter at the same number has the transposed lines (from the snake
  identities of the cups and caps of the letters);
* `route_dualParts` (**Lemma 14.33, the duals**): the dual of a numbered part, at the number of its letter,
  has the inverse matching;
* `route_strings` (**Lemma 14.33, strings**): a string of numbered parts is single with the composite
  matching;
* `route_dualStrings` (**Lemma 14.38(c)**): the dual of a pure numbered string, the string of the duals of
  its letters in the reverse order, each with the number of its letter, has the inverse bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.StepsRouteNumbered

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Lemma 14.32 for the factors of the system**: at the Morita lines of the route, the numbered part of a
factor (a line letter) at every number matches the simple blocks on its left bijectively with those on its
right, each pair with multiplicity one. -/
theorem route_numberedParts (a : Fin (routeTDatum X).letters) (hl : (routeML X).isLine a)
    (i : Fin ((routeTDatum X).readerCount a)) :
    ∃ e : Equiv.Perm (Fin (routeML X).blocks), ∀ b c, (routeML X).mult a i b c = if b = e c then 1 else 0 :=
  line_matching (routeML X) a hl i (routeML_col X a hl i) (routeML_row X a hl i)

/-- **The transposed lines of the duals at the route**, from the snake identities of its cups and caps. -/
theorem routeML_dualLines : (routeML X).DualLines :=
  routeDualLines (routeTD X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (routeLetters X).conj_emb
    (routeTD_laws X (routeTyping X)) (routeWL X) (routeTD_readerCount_pos X (routeML X)) (routeML_row X)

/-- The dual of a line letter of the route is a line letter. -/
theorem routeML_isLine_dual (a : Fin (routeTDatum X).letters) (hl : (routeML X).isLine a) :
    (routeML X).isLine ((routeTDatum X).dual a) :=
  routeTD_isLine_dual_of (routeML X) (routeML_isLine X) a hl

/-- The number of the dual letter corresponding to a number of a letter. -/
def dualNumber (a : Fin (routeTDatum X).letters) (i : Fin ((routeTDatum X).readerCount a)) :
    Fin ((routeTDatum X).readerCount ((routeTDatum X).dual a)) :=
  Fin.cast (routeTDatum_readerCount_dual X a).symm i

/-- **Lemma 14.33, the duals, for the factors of the system**: if the numbered part of a factor at the
number `i` has the matching `e`, the dual of the numbered part, at the same number of the dual letter,
has the inverse matching. -/
theorem route_dualParts (a : Fin (routeTDatum X).letters) (hl : (routeML X).isLine a)
    (i : Fin ((routeTDatum X).readerCount a)) (e : Equiv.Perm (Fin (routeML X).blocks))
    (he : ∀ b c, (routeML X).mult a i b c = if b = e c then 1 else 0) :
    ∀ b c, (routeML X).mult ((routeTDatum X).dual a) (dualNumber X a i) b c = if b = e⁻¹ c then 1 else 0 :=
  lines_dual_matching (routeML X) (routeML_dualLines X) a i (dualNumber X a i) rfl hl (routeML_isLine_dual X a hl) e he

/-- The matching of a numbered part of a factor, and the identity at a letter that is not a line. -/
def routeMatching (s : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) :
    Equiv.Perm (Fin (routeML X).blocks) :=
  haveI := Classical.propDecidable ((routeML X).isLine s.1)
  if h : (routeML X).isLine s.1 then (route_numberedParts X s.1 h s.2).choose else 1

theorem routeMatching_spec (s : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (h : (routeML X).isLine s.1) :
    ∀ b c, (routeML X).mult s.1 s.2 b c = if b = routeMatching X s c then 1 else 0 := by
  unfold routeMatching
  simp only [h, dite_true]
  exact (route_numberedParts X s.1 h s.2).choose_spec

theorem matching_unique {M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))}
    {a : Fin (routeTDatum X).letters} {i : Fin ((routeTDatum X).readerCount a)} {e e' : Equiv.Perm (Fin M.blocks)}
    (he : ∀ b c, M.mult a i b c = if b = e c then 1 else 0)
    (he' : ∀ b c, M.mult a i b c = if b = e' c then 1 else 0) : e = e' := by
  ext c
  have h := he (e c) c
  rw [he' (e c) c, if_pos rfl] at h
  split_ifs at h with h1
  exact congrArg Fin.val h1

/-- **Lemma 14.33, strings, for the factors of the system**: a string of numbered parts of factors is
single, with the composite of their matchings. -/
theorem route_strings (sw : SelWord (routeTDatum X)) (hl : ∀ s ∈ sw, (routeML X).isLine s.1)
    (b c : Fin (routeML X).blocks) :
    Fintype.card ((routeML X).MIdx sw b c) = if b = wordPerm (routeML X) (routeMatching X) sw c then 1 else 0 :=
  card_MIdx (routeML X) (routeMatching X) sw (fun s hs => routeMatching_spec X s (hl s hs)) b c

/-- The dual of a numbered letter: the dual letter, with the number of the letter. -/
def dualSel (s : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) :
    Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a) :=
  ⟨(routeTDatum X).dual s.1, dualNumber X s.1 s.2⟩

theorem routeMatching_dual (s : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (h : (routeML X).isLine s.1) : routeMatching X (dualSel X s) = (routeMatching X s)⁻¹ :=
  matching_unique X (routeMatching_spec X (dualSel X s) (routeML_isLine_dual X s.1 h))
    (route_dualParts X s.1 h s.2 _ (routeMatching_spec X s h))

/-- **Lemma 14.38(c) for the factors of the system**: the dual of a pure numbered string, the string of
the duals of its letters in the reverse order, each with the number of its letter, has the inverse of the
composite matching. -/
theorem route_dualStrings (sw : SelWord (routeTDatum X)) (hl : ∀ s ∈ sw, (routeML X).isLine s.1)
    (b c : Fin (routeML X).blocks) :
    Fintype.card ((routeML X).MIdx (sw.reverse.map (dualSel X)) b c) =
      if b = (wordPerm (routeML X) (routeMatching X) sw)⁻¹ c then 1 else 0 :=
  card_MIdx_dual (routeML X) (routeMatching X) (dualSel X) sw (fun s hs => routeMatching_spec X s (hl s hs))
    (fun s hs => routeMatching_spec X (dualSel X s) (routeML_isLine_dual X s.1 (hl s hs)))
    (fun s hs => routeMatching_dual X s (hl s hs)) b c

end Route

end SymPlGH.Record.Direct
