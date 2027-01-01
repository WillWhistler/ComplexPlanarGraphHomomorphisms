module

public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle
public import SymPlGH.Even.Direct.LetterFitEntries
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The readers at the colour turns read colour letters (proof of Lemma 14.36, the colour summands)

Every turn coordinate of a closed expansion of `D⁺` is the slot of a reader of its expansion, and the letter carrying the
turn is the letter that reader reads, up to the dual: at a read cup the letters of its target, at a read cap those of
its source, at a table the first letter of its target (the reader of a crossing or a transport). The colour bit of a
letter and of its dual agree (`colF_flip`). So the reader at a coordinate of a colour turn reads a colour letter
(`plusColourCoords_kind`): the kind of the label at the coordinate is the successor of a colour letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

/-! ## The kinds of the labels of a composite -/

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem forall₂_getElem?_some {α β : Type} {Rl : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rl l₁ l₂ → ∀ {k : ℕ} {x : α}, l₁[k]? = some x →
      ∃ y, l₂[k]? = some y ∧ Rl x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hxy _, 0, _, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨_, rfl, hxy⟩
  | _, _, .cons _ h, k + 1, _, hx => by
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact forall₂_getElem?_some h hx

/-- **The kind of the label at a reader slot is the successor of the letter its reader reads.** -/
theorem kindIdx_of_readSlots_getElem? {u v : List (Fin n)} (e : OExpr S u v) {k j : ℕ}
    (h : (readSlots e)[k]? = some j) :
    ∃ a, (Expr.readLetters e)[k]? = some a ∧ (Expr.kindIdx e).getD j 0 = a.succ :=
  forall₂_getElem?_some (kindIdx_readSlots e) h

theorem kindIdx_comp_left {u v w : List (Fin n)} (e : Expr S u v) (e' : Expr S v w) {j : ℕ}
    (hj : j < Expr.arity e) : (Expr.kindIdx (Expr.comp e e')).getD (j + 1) 0 = (Expr.kindIdx e).getD j 0 := by
  change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e')).getD (j + 1) 0 = _
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hj)]

theorem kindIdx_comp_right {u v w : List (Fin n)} (e : Expr S u v) (e' : Expr S v w) (j : ℕ) :
    (Expr.kindIdx (Expr.comp e e')).getD (j + (1 + Expr.arity e)) 0 = (Expr.kindIdx e').getD j 0 := by
  change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e')).getD (j + (1 + Expr.arity e)) 0 = _
  rw [show j + (1 + Expr.arity e) = (j + Expr.arity e) + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx, Nat.add_sub_cancel]

theorem kindIdx_tensor_left {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') {j : ℕ}
    (hj : j < Expr.arity e) : (Expr.kindIdx (Expr.tensor e e')).getD (j + 1) 0 = (Expr.kindIdx e).getD j 0 := by
  change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e')).getD (j + 1) 0 = _
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hj)]

theorem kindIdx_tensor_right {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (j : ℕ) :
    (Expr.kindIdx (Expr.tensor e e')).getD (j + (1 + Expr.arity e)) 0 = (Expr.kindIdx e').getD j 0 := by
  change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e')).getD (j + (1 + Expr.arity e)) 0 = _
  rw [show j + (1 + Expr.arity e) = (j + Expr.arity e) + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx, Nat.add_sub_cancel]

end Generic

/-! ## The colour turns of `D⁺` -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

variable {X R ex} (Cat : PlusCatalogue (plusDataAt X R ex)) (r : Record)

/-- The program of the expansion of the record. -/
local notation "𝐰" => Cat.plusProgram r.program
/-- The turn coordinates of an expression over the program of the expansion. -/
local notation "𝐖𝐂" => wordCoords (Cat.plusProgram r.program) (plusX X R ex) (plusWp X R ex (Cat.plusProgram r.program))

variable {Cat r}

/-- **At a read cup, the letter carrying a turn is the letter read at its coordinate.** -/
theorem plusTurn_kind_cup (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {Lv : List (ℕ × CExpr (plusRD X R ex).signature)} (hnd : (Lv.map Prod.fst).Nodup) (w : ℕ × Bool) (tb o : ℕ)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) 𝐰 (.cup w) = some (E, ps)) (hc : (o, CExpr.cup w) ∈ Lv) (x : ℕ × ℕ) (m : ℕ)
    (hx : (x, m) ∈ turnLetters (plusX X R ex) 𝐰 (𝐜𝐮) plusTabTurns (.cup w) tb o) :
    tb ≤ m ∧ m < tb + (𝐖𝐂 (.cup w)).length ∧ ∀ j, (𝐖𝐂 (.cup w))[m - tb]? = some j →
      ∃ a, (Expr.kindIdx E.2.2).getD j 0 = a.succ ∧ (colAt Cat r.program Lv x = true → colF Cat a = true) := by
  have hwc : 𝐖𝐂 (.cup w) = readSlots E.2.2 := plusWp_eq_readSlots X R ex 𝐰 (.cup w) trivial hE
  have hrl : Expr.readLetters E.2.2 = (portWordAt 𝐰 w ++ WordNode.dualWord (portWordAt 𝐰 w)).map (plusLo X R ex) := by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, he, rfl, -⟩ := hE
    have he' : readCup (plusLo X R ex) (𝐜𝐮) (portWordAt 𝐰 w) = e := Option.some.inj he
    subst he'
    exact readLetters_readCup _ (readSlots_letterCupOf _ _) _
  have hlen : (readSlots E.2.2).length = (Expr.readLetters E.2.2).length := (kindIdx_readSlots E.2.2).length_eq
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
  obtain ⟨k, hk, rfl, rfl⟩ := hx
  have hkl : k < (runTgt 𝐰 (CExpr.cup (S := (plusRD X R ex).signature) w) o).length := hk
  have hrt : (runTgt 𝐰 (CExpr.cup (S := (plusRD X R ex).signature) w) o).length =
      (Expr.readLetters E.2.2).length := by
    rw [hrl]
    simp [runTgt, span_length_lettersAt, length_dualWord]
  refine ⟨by omega, by rw [hwc, hlen, ← hrt]; omega, fun j hj => ?_⟩
  rw [hwc, show tb + k - tb = k by omega] at hj
  obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? E.2.2 hj
  refine ⟨a, hka, fun _ => ?_⟩
  have hs := (slots_cup hinj hl hnd w o hc).2.2.2.1 k
    ((runTgt 𝐰 (CExpr.cup (S := (plusRD X R ex).signature) w) o).getD k letDflt).1
    ((runTgt 𝐰 (CExpr.cup (S := (plusRD X R ex).signature) w) o).getD k letDflt).2
    (by rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem?_eq_getElem hkl)
  obtain ⟨ℓ, hℓ, hcol⟩ := hs
  have hℓ' : (Expr.readLetters E.2.2)[k]? = some ℓ := by rw [hrl]; exact hℓ
  obtain rfl : a = ℓ := Option.some.inj (ha.symm.trans hℓ')
  rw [hcol]
  assumption

/-- **At a read cap, the letter carrying a turn is the letter read at its coordinate.** -/
theorem plusTurn_kind_cap (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {Lv : List (ℕ × CExpr (plusRD X R ex).signature)} (hnd : (Lv.map Prod.fst).Nodup) (w : ℕ × Bool) (tb o : ℕ)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) 𝐰 (.cap w) = some (E, ps)) (hc : (o, CExpr.cap w) ∈ Lv) (x : ℕ × ℕ) (m : ℕ)
    (hx : (x, m) ∈ turnLetters (plusX X R ex) 𝐰 (𝐜𝐮) plusTabTurns (.cap w) tb o) :
    tb ≤ m ∧ m < tb + (𝐖𝐂 (.cap w)).length ∧ ∀ j, (𝐖𝐂 (.cap w))[m - tb]? = some j →
      ∃ a, (Expr.kindIdx E.2.2).getD j 0 = a.succ ∧ (colAt Cat r.program Lv x = true → colF Cat a = true) := by
  have hwc : 𝐖𝐂 (.cap w) = readSlots E.2.2 := plusWp_eq_readSlots X R ex 𝐰 (.cap w) trivial hE
  have hrl : Expr.readLetters E.2.2 = (WordNode.dualWord (portWordAt 𝐰 w) ++ portWordAt 𝐰 w).map (plusLo X R ex) := by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, he, rfl, -⟩ := hE
    have he' : wordCapAt (plusLo X R ex) (letterCapOf (R := plusRD X R ex) (plusLo X R ex)
        ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K))) (fun _ => false) (portWordAt 𝐰 w) = e := Option.some.inj he
    subst he'
    rw [wordCapAt_noRail]
    exact readLetters_readCap _ (readSlots_letterCapOf _ _) _
  have hlen : (readSlots E.2.2).length = (Expr.readLetters E.2.2).length := (kindIdx_readSlots E.2.2).length_eq
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
  obtain ⟨k, hk, rfl, rfl⟩ := hx
  have hkl : k < (runSrc 𝐰 (CExpr.cap (S := (plusRD X R ex).signature) w) o).length := hk
  have hrt : (runSrc 𝐰 (CExpr.cap (S := (plusRD X R ex).signature) w) o).length =
      (Expr.readLetters E.2.2).length := by
    rw [hrl]
    simp [runSrc, span_length_lettersAt, length_dualWord]
  refine ⟨by omega, by rw [hwc, hlen, ← hrt]; omega, fun j hj => ?_⟩
  rw [hwc, show tb + k - tb = k by omega] at hj
  obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? E.2.2 hj
  refine ⟨a, hka, fun _ => ?_⟩
  have hs := (slots_cap hinj hl hnd w o hc).2.2.1 k
    ((runSrc 𝐰 (CExpr.cap (S := (plusRD X R ex).signature) w) o).getD k letDflt).1
    ((runSrc 𝐰 (CExpr.cap (S := (plusRD X R ex).signature) w) o).getD k letDflt).2
    (by rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem?_eq_getElem hkl)
  obtain ⟨ℓ, hℓ, hcol⟩ := hs
  have hℓ' : (Expr.readLetters E.2.2)[k]? = some ℓ := by rw [hrl]; exact hℓ
  obtain rfl : a = ℓ := Option.some.inj (ha.symm.trans hℓ')
  rw [hcol]
  assumption

/-- **At a table, the letter carrying its turn is the letter read at its coordinate**: the first letter of its
target, read by the reader of the crossing or of the transport. -/
theorem plusTurn_kind_table {Lv : List (ℕ × CExpr (plusRD X R ex).signature)} (hnd : (Lv.map Prod.fst).Nodup)
    (l : ℕ) (s t : ℕ × Bool) (tb o : ℕ) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) 𝐰 (.table l s t) = some (E, ps)) (hc : (o, CExpr.table l s t) ∈ Lv)
    (x : ℕ × ℕ) (m : ℕ) (hx : (x, m) ∈ turnLetters (plusX X R ex) 𝐰 (𝐜𝐮) plusTabTurns (.table l s t) tb o) :
    tb ≤ m ∧ m < tb + (𝐖𝐂 (.table l s t)).length ∧ ∀ j, (𝐖𝐂 (.table l s t))[m - tb]? = some j →
      ∃ a, (Expr.kindIdx E.2.2).getD j 0 = a.succ ∧ (colAt Cat r.program Lv x = true → colF Cat a = true) := by
  have hwc : 𝐖𝐂 (.table l s t) = readSlots E.2.2 := plusWp_eq_readSlots X R ex 𝐰 (.table l s t) trivial hE
  have hrl : Expr.readLetters E.2.2 = [plusLo X R ex ((portWordAt 𝐰 t).headD (0, false))] := by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, he, rfl, -⟩ := hE
    have h1 := plusTableT_readLetters X R ex l _ _ he
    split_ifs at h1 with hl'
    · exact h1
    · exact absurd (plusTableT_cases X R ex he).1 hl'
  have hlen : (readSlots E.2.2).length = (Expr.readLetters E.2.2).length := (kindIdx_readSlots E.2.2).length_eq
  simp only [turnLetters, plusTabTurns, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  refine ⟨by omega, by rw [hwc, hlen, hrl]; simp, fun j hj => ?_⟩
  rw [hwc, Nat.sub_self] at hj
  obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? E.2.2 hj
  refine ⟨a, hka, fun hcol => ?_⟩
  rw [hrl] at ha
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  have hleaf : leafLetterF Cat r.program (CExpr.table l s t) ((portWordAt 𝐰 s).length + 0) =
      ((portWordAt 𝐰 t)[0]?).map (plusLo X R ex) := by
    show (if (portWordAt 𝐰 s).length + 0 < (portWordAt 𝐰 s).length then _ else _) = _
    split_ifs with hlt
    · omega
    · rw [Nat.add_zero, Nat.sub_self]
      rfl
  have hcol' : colAt Cat r.program Lv (o, (portWordAt 𝐰 s).length + 0) = true := hcol
  have h2 : colAt Cat r.program Lv (o, (portWordAt 𝐰 s).length + 0) =
      ((leafLetterF Cat r.program (CExpr.table l s t) ((portWordAt 𝐰 s).length + 0)).map (colF Cat)).getD false :=
    colAt_of_mem (Cat := Cat) (ws := r.program) hnd hc ((portWordAt 𝐰 s).length + 0)
  rw [hleaf] at h2
  rw [h2] at hcol'
  revert hcol'
  cases portWordAt 𝐰 t with
  | nil => intro hcol; cases hcol
  | cons b W => intro hcol; exact hcol

/-- **The letter carrying a turn coordinate is the letter read at the coordinate**, up to its dual, with the same
colour bit: at every subexpression with its leaves from `o` and its turn slots from `tb`. -/
theorem plusTurn_kind (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {Lv : List (ℕ × CExpr (plusRD X R ex).signature)} (hnd : (Lv.map Prod.fst).Nodup) :
    ∀ (c : CExpr (plusRD X R ex).signature) (tb o : ℕ) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
      {ps : List ℕ}, CExpr.expandVars (plusX X R ex) 𝐰 c = some (E, ps) → (∀ e ∈ leavesFrom c o, e ∈ Lv) →
      ∀ (x : ℕ × ℕ) (m : ℕ), (x, m) ∈ turnLetters (plusX X R ex) 𝐰 (𝐜𝐮) plusTabTurns c tb o →
        tb ≤ m ∧ m < tb + (𝐖𝐂 c).length ∧ ∀ j, (𝐖𝐂 c)[m - tb]? = some j →
          ∃ a, (Expr.kindIdx E.2.2).getD j 0 = a.succ ∧ (colAt Cat r.program Lv x = true → colF Cat a = true)
  | .comp f g, tb, o, E, ps, hE, hL, x, m, hx => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have hLf : ∀ y ∈ leavesFrom f o, y ∈ Lv := fun y hy => hL y (List.mem_append_left _ hy)
      have hLg : ∀ y ∈ leavesFrom g (o + leafCount f), y ∈ Lv := fun y hy => hL y (List.mem_append_right _ hy)
      have hwc : 𝐖𝐂 (.comp f g) = (𝐖𝐂 f).map (· + 1) ++ (𝐖𝐂 g).map (· + (1 + arityC 𝐰 (plusX X R ex) f)) := rfl
      have har : arityC 𝐰 (plusX X R ex) f = Expr.arity e := arityC_eq 𝐰 hf
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hge, hlt, hj⟩ := plusTurn_kind hinj hl hnd f tb o hf hLf x m hx
        refine ⟨hge, by rw [hwc]; simp only [List.length_append, List.length_map]; omega, fun j hjm => ?_⟩
        rw [hwc, List.getElem?_append_left (by simp only [List.length_map]; omega), List.getElem?_map] at hjm
        cases hj' : (𝐖𝐂 f)[m - tb]? with
        | none => rw [hj'] at hjm; cases hjm
        | some j' =>
            rw [hj', Option.map_some, Option.some.injEq] at hjm
            subst hjm
            obtain ⟨a, ha, hc⟩ := hj j' hj'
            have hlt' : j' < Expr.arity e :=
              readSlots_lt e j' (plusWordCoords_sub_readSlots X R ex 𝐰 f hf j' (List.mem_of_getElem? hj'))
            exact ⟨a, by rw [kindIdx_comp_left e e' hlt']; exact ha, hc⟩
      · obtain ⟨hge, hlt, hj⟩ := plusTurn_kind hinj hl hnd g _ _ hg hLg x m hx
        have hn : nTurns (plusX X R ex) 𝐰 (𝐜𝐮) f = (𝐖𝐂 f).length := rfl
        rw [hn] at hge hlt hj
        refine ⟨by omega, by rw [hwc]; simp only [List.length_append, List.length_map]; omega, fun j hjm => ?_⟩
        rw [hwc, List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_map,
          List.length_map, show m - tb - (𝐖𝐂 f).length = m - (tb + (𝐖𝐂 f).length) by omega] at hjm
        cases hj' : (𝐖𝐂 g)[m - (tb + (𝐖𝐂 f).length)]? with
        | none => rw [hj'] at hjm; cases hjm
        | some j' =>
            rw [hj', Option.map_some, Option.some.injEq] at hjm
            subst hjm
            obtain ⟨a, ha, hc⟩ := hj j' hj'
            exact ⟨a, by rw [har, kindIdx_comp_right e e' j']; exact ha, hc⟩
  | .tensor f g, tb, o, E, ps, hE, hL, x, m, hx => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      have hLf : ∀ y ∈ leavesFrom f o, y ∈ Lv := fun y hy => hL y (List.mem_append_left _ hy)
      have hLg : ∀ y ∈ leavesFrom g (o + leafCount f), y ∈ Lv := fun y hy => hL y (List.mem_append_right _ hy)
      have hwc : 𝐖𝐂 (.tensor f g) = (𝐖𝐂 f).map (· + 1) ++ (𝐖𝐂 g).map (· + (1 + arityC 𝐰 (plusX X R ex) f)) := rfl
      have har : arityC 𝐰 (plusX X R ex) f = Expr.arity e := arityC_eq 𝐰 hf
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hge, hlt, hj⟩ := plusTurn_kind hinj hl hnd f tb o hf hLf x m hx
        refine ⟨hge, by rw [hwc]; simp only [List.length_append, List.length_map]; omega, fun j hjm => ?_⟩
        rw [hwc, List.getElem?_append_left (by simp only [List.length_map]; omega), List.getElem?_map] at hjm
        cases hj' : (𝐖𝐂 f)[m - tb]? with
        | none => rw [hj'] at hjm; cases hjm
        | some j' =>
            rw [hj', Option.map_some, Option.some.injEq] at hjm
            subst hjm
            obtain ⟨a, ha, hc⟩ := hj j' hj'
            have hlt' : j' < Expr.arity e :=
              readSlots_lt e j' (plusWordCoords_sub_readSlots X R ex 𝐰 f hf j' (List.mem_of_getElem? hj'))
            exact ⟨a, by rw [kindIdx_tensor_left e e' hlt']; exact ha, hc⟩
      · obtain ⟨hge, hlt, hj⟩ := plusTurn_kind hinj hl hnd g _ _ hg hLg x m hx
        have hn : nTurns (plusX X R ex) 𝐰 (𝐜𝐮) f = (𝐖𝐂 f).length := rfl
        rw [hn] at hge hlt hj
        refine ⟨by omega, by rw [hwc]; simp only [List.length_append, List.length_map]; omega, fun j hjm => ?_⟩
        rw [hwc, List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_map,
          List.length_map, show m - tb - (𝐖𝐂 f).length = m - (tb + (𝐖𝐂 f).length) by omega] at hjm
        cases hj' : (𝐖𝐂 g)[m - (tb + (𝐖𝐂 f).length)]? with
        | none => rw [hj'] at hjm; cases hjm
        | some j' =>
            rw [hj', Option.map_some, Option.some.injEq] at hjm
            subst hjm
            obtain ⟨a, ha, hc⟩ := hj j' hj'
            exact ⟨a, by rw [har, kindIdx_tensor_right e e' j']; exact ha, hc⟩
  | .cup w, tb, o, E, ps, hE, hL, x, m, hx =>
      plusTurn_kind_cup hinj hl hnd w tb o hE (hL _ (List.mem_singleton_self _)) x m hx
  | .cap w, tb, o, E, ps, hE, hL, x, m, hx =>
      plusTurn_kind_cap hinj hl hnd w tb o hE (hL _ (List.mem_singleton_self _)) x m hx
  | .table l s t, tb, o, E, ps, hE, hL, x, m, hx =>
      plusTurn_kind_table hnd l s t tb o hE (hL _ (List.mem_singleton_self _)) x m hx
  | .identity _, _, _, _, _, _, _, _, _, hx => by simp [turnLetters] at hx
  | .occ _, _, _, _, _, _, _, _, _, hx => by simp [turnLetters] at hx
  | .read _, _, _, _, _, _, _, _, _, hx => by simp [turnLetters] at hx
  | .select _, _, _, _, _, _, _, _, _, hx => by simp [turnLetters] at hx

/-- **The reader at a coordinate of a colour turn reads a colour letter** (Lemma 14.36, the colour summands): at a
closed expansion of `D⁺` over the program of the expansion of a record, the kind of the label at a coordinate of
`plusColourCoords` is the successor of a colour letter. -/
theorem plusColourCoords_kind (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {c : CExpr (plusRD X R ex).signature} {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) 𝐰 c = some (E, ps)) {j : ℕ}
    (h : plusColourCoords X R ex Cat r.program 𝐰 c j = true) :
    ∃ a, (Expr.kindIdx E.2.2).getD j 0 = a.succ ∧ colF Cat a = true := by
  obtain ⟨x₁, m, hx, hcol, hm⟩ := of_decide_eq_true h
  obtain ⟨-, -, hj⟩ := plusTurn_kind hinj hl (leavesFrom_nodup c 0) c 0 0 hE (fun e he => he) x₁ m hx
  obtain ⟨a, ha, hc⟩ := hj j (by rw [Nat.sub_zero]; exact hm)
  exact ⟨a, ha, hc hcol⟩

end Plus

end SymPlGH.Paper.Section14Record
