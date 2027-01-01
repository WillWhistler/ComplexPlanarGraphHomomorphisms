module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffLeaf
public import SymPlGH.Paper.Section14PlusDiscC1HidCover
public import SymPlGH.Paper.Section14PlusCrossDualDrop

/-!
# The reader slots of an expansion, from the postfix tokens (proof of Lemma 14.36)

The reader slots of an expansion (`readSlots`) are those of its readers and of the letters of its selections and, at
every table, cup and cap, the reader slots of its expansion shifted by its coordinate (`ecReaders`,
`readSlots_eq_ecReaders`). At `D⁺` these depend only on the lengths of the words (`plusLR`, `plusLR_valid`): one slot
in a table (the read colour), the reader layer after the genuine cup, the reader layer before the genuine cap. A label
is of reader kind exactly at a reader slot (`kindAt_reader_of_mem_readSlots`, with `mem_readSlots_of_kindAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CoreProg (wordLens)

/-! ## Reader slots from the annotated tokens -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (lr : CToken → List ℕ)

/-- The reader slots of an annotated token: the slot of a reader, the reader of a letter of a selection, those `lr` of
a table, a cup or a cap, shifted by its coordinate. -/
def ecReaderOf (e : CToken × ℕ) : List ℕ :=
  if e.1.1 = 1 then [e.2 + 1] else if e.1.1 = 7 then [e.2]
  else if e.1.1 = 2 ∨ e.1.1 = 4 ∨ e.1.1 = 5 then (lr e.1).map (· + e.2) else []

/-- **The reader slots**, in the order of the tokens. -/
def ecReaders (l : List (CToken × ℕ)) : List ℕ := l.flatMap (ecReaderOf lr)

theorem ecReaders_append (a b : List (CToken × ℕ)) : ecReaders lr (a ++ b) = ecReaders lr a ++ ecReaders lr b :=
  List.flatMap_append

theorem ecReaderOf_sh (k : ℕ) (e : CToken × ℕ) : ecReaderOf lr (ecSh k e) = (ecReaderOf lr e).map (· + k) := by
  unfold ecReaderOf ecSh
  split_ifs <;> simp [List.map_map, Function.comp_def] <;> omega

theorem ecReaders_map_sh (k : ℕ) (l : List (CToken × ℕ)) :
    ecReaders lr (l.map (ecSh k)) = (ecReaders lr l).map (· + k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [List.map_cons, ecReaders, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ecReaderOf_sh, ih]

theorem ecReaders_ecSelAt : ∀ (k : ℕ) (ls : List (Fin n)), ecReaders lr (ecSelAt k ls) = ecVars (ecSelAt k ls)
  | _, [] => rfl
  | k, a :: ls => by
      have ih := ecReaders_ecSelAt (k + 1) ls
      have e1 : ecReaders lr (ecSelAt k (a :: ls)) = [3 * k + 2] ++ ecReaders lr (ecSelAt (k + 1) ls) := rfl
      have e2 : ecVars (ecSelAt k (a :: ls)) = [3 * k + 2] ++ ecVars (ecSelAt (k + 1) ls) := rfl
      rw [e1, e2, ih]

/-- The hypothesis on the reader slots of the tables, the cups and the caps. -/
def EcLeafR (X : CompressedExpansion S) (ws : WordProgram) : Prop :=
  (∀ l s t E ps, CExpr.expandVars X ws (.table l s t) = some (E, ps) → readSlots E.2.2 = lr (2, l, s, t)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cup w) = some (E, ps) → readSlots E.2.2 = lr (cupTok w)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cap w) = some (E, ps) → readSlots E.2.2 = lr (capTok w))

variable {lr} {lw : CToken → ℕ}

/-- **The reader slots of an expansion are those of the annotated tokens.** -/
theorem readSlots_eq_ecReaders {X : CompressedExpansion S} {ws : WordProgram} (hw : EcLeafW lw X ws)
    (hr : EcLeafR lr X ws) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      readSlots E.2.2 = ecReaders lr (ecAnn lw c)
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      rw [hr.1 l s t E ps h]
      simp [ecAnn, ecReaders, ecReaderOf]
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .cup w, E, ps, h => by
      rw [hr.2.1 w E ps h]
      simp [ecAnn, ecReaders, ecReaderOf, cupTok]
  | .cap w, E, ps, h => by
      rw [hr.2.2 w E ps h]
      simp [ecAnn, ecReaders, ecReaderOf, capTok]
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      show readSlots (readsOn ls) = ecReaders lr ([((6, 0, (0, false), (0, false)), 0)] ++ ecSel ls)
      rw [readSlots_readsOn, ecReaders_append, ecReaders_ecSelAt, readsSlots_eq_ecSel]
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg] at h
      split_ifs at h with hv
      subst hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a1 := arity_eq_ecAr hw f hf
      have r1 := readSlots_eq_ecReaders hw hr f hf
      have r2 := readSlots_eq_ecReaders hw hr g hg
      simp only at a1 r1 r2
      simp only [readSlots, readSlots_castSource, a1, r1, r2, ecAnn, ecReaders_append, ecReaders_map_sh]
      exact (List.append_nil _).symm
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a1 := arity_eq_ecAr hw f hf
      have r1 := readSlots_eq_ecReaders hw hr f hf
      have r2 := readSlots_eq_ecReaders hw hr g hg
      simp only at a1 r1 r2
      simp only [readSlots, a1, r1, r2, ecAnn, ecReaders_append, ecReaders_map_sh]
      exact (List.append_nil _).symm

end Generic

/-! ## A label of reader kind exactly at a reader slot -/

section Kinds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n}

/-- **A reader slot is of reader kind.** -/
theorem kindAt_reader_of_mem_readSlots : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ),
    j ∈ readSlots e → ∃ x, TL.kindAt ρ e j = .reader x
  | _, _, _, .coupon _, j, h => by simp [readSlots] at h
  | _, _, _, .id _, j, h => by simp [readSlots] at h
  | ρ, _, _, .read a, j, h => by
      simp only [readSlots, List.mem_singleton] at h
      subst h
      exact ⟨_, rfl⟩
  | ρ, _, _, .comp f g, j, h => by
      simp only [readSlots, List.mem_append, List.mem_map] at h
      rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [TL.kindAt_comp_left ρ f g i (readSlots_lt f i hi)]
        exact kindAt_reader_of_mem_readSlots ρ f i hi
      · rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega,
          TL.kindAt_comp_right ρ f g _ (by omega), Nat.add_sub_cancel]
        exact kindAt_reader_of_mem_readSlots ρ g i hi
  | ρ, _, _, .tensor (v' := v') f g, j, h => by
      simp only [readSlots, List.mem_append, List.mem_map] at h
      rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [TL.kindAt_tensor_left ρ f g i (readSlots_lt f i hi)]
        exact kindAt_reader_of_mem_readSlots _ f i hi
      · rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega,
          TL.kindAt_tensor_right ρ f g _ (by omega), Nat.add_sub_cancel]
        exact kindAt_reader_of_mem_readSlots ρ g i hi

/-- **A label is of reader kind exactly at a reader slot.** -/
theorem kindAt_reader_iff (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) :
    (∃ x, TL.kindAt ρ e j = .reader x) ↔ j ∈ readSlots e :=
  ⟨fun ⟨x, hx⟩ => mem_readSlots_of_kindAt TL ρ e j x hx, kindAt_reader_of_mem_readSlots TL ρ e j⟩

end Kinds

/-! ## The reader slots of the leaves of `D⁺` -/

section Leaves

theorem readsSlots_range {n : ℕ} : ∀ l : List (Fin n), readsSlots l = (List.range l.length).map fun k => 3 * k + 2
  | [] => rfl
  | a :: l => by
      rw [readsSlots, readsSlots_range l]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      cases i with
      | zero => simp
      | succ i => simp; try omega

section Read

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

theorem readSlots_wordCup_lc : ∀ w : Word, readSlots (wordCup lo (letterCupOf lo hd) w) = []
  | [] => rfl
  | a :: w => by
      rw [wordCup, readSlots_castTarget]
      simp only [readSlots, letterCupOf, readSlots_castTarget, readSlots_castSource, readSlots_wordCup_lc w]
      rfl

theorem readSlots_wordCap_lc : ∀ w : Word, readSlots (wordCap lo (letterCapOf lo hd) w) = []
  | [] => rfl
  | a :: w => by
      rw [wordCap, readSlots_castSource]
      simp only [readSlots, letterCapOf, readSlots_castTarget, readSlots_castSource, readSlots_wordCap_lc w]
      rfl

theorem readSlots_readCup_lc (w : Word) :
    readSlots (readCup lo (letterCupOf lo hd) w) =
      (List.range (2 * w.length)).map fun k => 3 * k + 6 * w.length + 4 := by
  rw [readCup, readSlots, readSlots_wordCup_lc, readSlots_readsOn, readsSlots_range, coAr_wordCup]
  simp only [List.map_nil, List.nil_append, List.map_map, List.length_map, List.length_append,
    WordNode.dualWord, List.length_reverse]
  rw [show w.length + w.length = 2 * w.length by omega]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  omega

theorem readSlots_readCap_lc (w : Word) :
    readSlots (readCap lo (letterCapOf lo hd) w) = (List.range (2 * w.length)).map fun k => 3 * k + 3 := by
  rw [readCap, readSlots, readSlots_wordCap_lc, readSlots_readsOn, readsSlots_range]
  simp only [List.map_nil, List.append_nil, List.map_map, List.length_map, List.length_append,
    WordNode.dualWord, List.length_reverse]
  rw [show w.length + w.length = 2 * w.length by omega]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]

end Read

section Transport

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

theorem readSlots_transportFold_ec (Y : Word) (M : ℕ) : readSlots (transportFold lo cl tr tp tin tout Y M) = [] := by
  induction Y with
  | nil => rfl
  | cons x Y ih =>
    simp [transportFold, readSlots, transportLeaf_eq, readSlots_castTarget, readSlots_castSource, ih]

theorem readSlots_transportRead_ec (Y : Word) (M : ℕ) :
    readSlots (transportRead lo cl tr tp tin tout Y M) = [6 * Y.length + 6] := by
  simp only [transportRead, boundedRead, readSlots, readSlots_transportFold_ec, coAr_transportFold]
  simp [Expr.arity]
  try omega

theorem readSlots_transportTableAt_ec (old : List ℕ) (rail : Letter → Bool)
    (hin : ∀ x M, S.input (tp x M) = [lo x, lo (M, false)])
    (hout : ∀ x M, S.output (tp x M) = [lo (tr x M, false), lo x])
    {u v : Word} {e : OExpr S (u.map lo) (v.map lo)}
    (he : transportTableAt lo tr old rail tp hin hout u v = some e) :
    readSlots e = [6 * (u.length - 1) + 6] := by
  unfold transportTableAt at he
  split_ifs at he with ht
  cases he
  rw [readSlots_castTarget, readSlots_castSource, readSlots_transportRead_ec]
  have hl := congrArg List.length ht.choose_spec.1.1
  simp only [List.length_append, List.length_singleton] at hl
  congr 2
  omega

end Transport

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

theorem readSlots_crossOneR_ec (s c inv : Bool) (y : Letter)
    {e : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y]}
    (he : crossOneR X R ex s c inv y = some e) : readSlots e = [] := by
  unfold crossOneR at he
  split_ifs at he
  cases he
  simp only [keyExpr, readSlots_castSource, readSlots_castTarget, readSlots]

theorem readSlots_crossReadR_ec (s : Bool) (Y : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))}
    (he : crossReadR X R ex s Y = some e) : readSlots e = [6 * Y.length + 6] := by
  unfold crossReadR at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  simp only [readSlots, boundedRead, SymPlGH.Paper.Section14Record.readSlots_crossWordR_nil X R ex s false false Y he',
    coAr_crossWordR X R ex s false false Y he']
  simp [Expr.arity]
  try omega

theorem readSlots_table_ec (l : ℕ) (u v : Word)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) : readSlots e = [6 * (u.length - 1) + 6] := by
  rcases (plusTableT_cases X R ex he).2 with hc | ⟨_, ht⟩
  · obtain ⟨s, Y, rfl, rfl, -, e', h', heq⟩ := crossTable_shape X R ex hc
    rw [eq_of_heq heq, readSlots_crossReadR_ec X R ex s Y h']
    simp
  · exact readSlots_transportTableAt_ec (plusLo X R ex) (routeTr (routeKeyData X R)) (plusTrCoupon X R ex)
      (routeTable X R).oldLetters ((routeKeyData X R).transportRail (fun _ => false))
      (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex) ht

/-- **The reader slots of the tables, the cups and the caps of `D⁺`** from the lengths of the words. -/
def plusLR (lens : List ℕ) (t : CToken) : List ℕ :=
  if t.1 = 2 then [6 * (lens.getD t.2.2.1.1 0 - 1) + 6]
  else if t.1 = 4 then (List.range (2 * lens.getD t.2.2.1.1 0)).map fun k => 3 * k + 6 * lens.getD t.2.2.1.1 0 + 4
  else (List.range (2 * lens.getD t.2.2.1.1 0)).map fun k => 3 * k + 3

theorem plusLR_valid (ws : WordProgram) : EcLeafR (plusLR (wordLens ws)) (plusX X R ex) ws := by
  refine ⟨?_, ?_, ?_⟩
  · intro l s t E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact (readSlots_table_ec X R ex l _ _ h).trans (by simp [plusLR, sLength_portWordAt])
  · intro p E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    simp only [plusX, datumExpansionAt] at h
    obtain rfl := Option.some.inj h
    refine (readSlots_readCup_lc (R := plusRD X R ex) (plusLo X R ex)
      ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)) (portWordAt ws p)).trans ?_
    simp [plusLR, sLength_portWordAt, cupTok]
  · intro p E ps he
    rw [CExpr.expandVars, Option.map_eq_some_iff] at he
    obtain ⟨e, h, h'⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    simp only [plusX, datumExpansionAt, wordCapAt_noRail] at h
    obtain rfl := Option.some.inj h
    refine (readSlots_readCap_lc (R := plusRD X R ex) (plusLo X R ex)
      ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)) (portWordAt ws p)).trans ?_
    simp [plusLR, sLength_portWordAt, capTok]

end Leaves

end SymPlGH.Paper.Section14Composite
