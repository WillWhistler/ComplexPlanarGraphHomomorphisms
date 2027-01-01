module

public import SymPlGH.Paper.Section14PlusC1LocalTurns
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnWindow
public import SymPlGH.Paper.Section14RecordPlusRunsOffset
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly

/-!
# The turns of a local tensor in the window of the text (proof of Lemma 14.36)

The turns of a compressed subexpression `f` of `c` at the path `p` are turns of `c`: the turn `i` of `f`, with the turn
coordinate `y` and the carrier `x`, is the turn `z + i` of `c` with the coordinate `offAt E p + y` and the carrier
`(b + x.1, x.2)`, `z` the number of the turns before `p` and `b` the first leaf of `f` (`c1TurnWin_fwd`), and the colour
bit of the carrier is that of `x` in `f` (`c1TurnWin_colAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CoreProg (wordLens)

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves of a compressed subexpression are leaves of the expression**, from its first leaf. -/
theorem compressedSub_leaves : ∀ (c : CExpr S) (p : List Step) (o : ℕ) {w : CExpr S}, compressedSub c p = some w →
    ∀ e ∈ leavesFrom w (compressedBase c p o), e ∈ leavesFrom c o
  | c, [], o, w, h => by
      simp only [compressedSub, Option.some.injEq] at h
      subst h
      intro e he; simpa [compressedBase] using he
  | .comp f g, .compL :: p, o, w, h => fun e he =>
      List.mem_append_left _ (compressedSub_leaves f p o h e he)
  | .comp f g, .compR :: p, o, w, h => fun e he =>
      List.mem_append_right _ (compressedSub_leaves g p (o + leafCount f) h e he)
  | .tensor f g, .tens_l :: p, o, w, h => fun e he =>
      List.mem_append_left _ (compressedSub_leaves f p o h e he)
  | .tensor f g, .tens_r :: p, o, w, h => fun e he =>
      List.mem_append_right _ (compressedSub_leaves g p (o + leafCount f) h e he)
  | .comp _ _, .tens_l :: _, _, _, h | .comp _ _, .tens_r :: _, _, _, h
  | .tensor _ _, .compL :: _, _, _, h | .tensor _ _, .compR :: _, _, _, h => by simp [compressedSub] at h
  | .occ _, _ :: _, _, _, h | .read _, _ :: _, _, _, h | .select _, _ :: _, _, _, h
  | .table _ _ _, _ :: _, _, _, h | .identity _, _ :: _, _, _, h | .cup _, _ :: _, _, _, h
  | .cap _, _ :: _, _, _, h => by simp [compressedSub] at h

theorem leafCarT_offset (lens : List ℕ) (o a : ℕ) (t : CToken) (u v : ℕ) :
    leafCarT lens (a + o, t, u, v) = (leafCarT lens (a, t, u, v)).map fun x => (x.1 + o, x.2) := by
  unfold leafCarT
  split_ifs <;> simp [List.map_reverse, List.map_map, Function.comp_def]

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

/-- **The carriers from a leaf `o` are those from the leaf `0`, moved by `o`.** -/
theorem hidCarriers_offset (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (o : ℕ) :
    hidCarriers X R ex ws c o = (hidCarriers X R ex ws c 0).map fun x => (x.1 + o, x.2) := by
  rw [hidCarriers_leaves, hidCarriers_leaves, leavesFrom_offset c o, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨n1, n2⟩ := not_comp_of_mem_leavesFrom c 0 (o' := e.1) (e := e.2) he
  rw [hidCarriers_tok (e.1 + o) 0 0 e.2 n1 n2, hidCarriers_tok e.1 0 0 e.2 n1 n2, leafCarT_offset]

/-- **The turns of a compressed subexpression are turns of the expression**: the turn `i` of `f` at the path `p` is
the turn `z + i` of `c`, at the coordinate `offAt E p + y` for its coordinate `y` in `f`, carried by its carrier in
`f` moved to the first leaf of `f`. -/
theorem c1TurnWin_fwd (ws : WordProgram) {c f : CExpr (plusRD X R ex).signature} {p : List Step}
    {E Ef : Σ u v, OExpr (plusRD X R ex).signature u v} {ps pf : List ℕ}
    (hp : compressedSub c p = some f) (he : CExpr.expandVars (plusX X R ex) ws c = some (E, ps))
    (hf : CExpr.expandVars (plusX X R ex) ws f = some (Ef, pf)) {i : ℕ}
    (hi : i < (wordCoords ws (plusX X R ex) (plusWp X R ex ws) f).length) :
    ∃ y x, (wordCoords ws (plusX X R ex) (plusWp X R ex ws) f)[i]? = some y ∧
      (hidCarriers X R ex ws f 0)[i]? = some x ∧
      (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)[compressedTurnBase (nTurns (plusX X R ex) ws (𝐜𝐮)) c p + i]? =
        some (offAt E.2.2 p + y) ∧
      ((compressedBase c p 0 + x.1, x.2), compressedTurnBase (nTurns (plusX X R ex) ws (𝐜𝐮)) c p + i) ∈
        turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 := by
  obtain ⟨h1, h2⟩ := turnLetters_carriers (X := X) (R := R) (ex := ex) (ws := ws) f 0 0 hf
  have hi' : i < (hidCarriers X R ex ws f 0).length := by rw [h2]; exact hi
  refine ⟨_, _, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', ?_, ?_⟩
  · exact compressedSub_wordCoord hp he (List.getElem?_eq_getElem hi)
  · have h := compressedSub_turnLetter (X := plusX X R ex) (ws := ws) (cu := 𝐜𝐮) (tab := plusTabTurns) hp
      (m := i) (j := ((hidCarriers X R ex ws f 0)[i]).1) (k := ((hidCarriers X R ex ws f 0)[i]).2) (fun tb o => by
        obtain ⟨h3, -⟩ := turnLetters_carriers (X := X) (R := R) (ex := ex) (ws := ws) f tb o hf
        rw [h3, hidCarriers_offset]
        refine List.mem_iff_getElem.mpr ⟨i, by simpa using hi', ?_⟩
        simp [Nat.add_comm]) 0 0
    simpa using h

theorem leafCarT_fst (lens : List ℕ) (q : LInfo) : ∀ y ∈ leafCarT lens q, y.1 = q.1 := by
  intro y hy
  unfold leafCarT at hy
  split_ifs at hy <;> simp at hy <;> aesop

/-- A carrier lies at a leaf. -/
theorem hidCarriers_leaf (ws : WordProgram) (f : CExpr (plusRD X R ex).signature) {x : ℕ × ℕ}
    (hx : x ∈ hidCarriers X R ex ws f 0) : ∃ e ∈ leavesFrom f 0, e.1 = x.1 := by
  rw [hidCarriers_leaves] at hx
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  obtain ⟨n1, n2⟩ := not_comp_of_mem_leavesFrom f 0 (o' := e.1) (e := e.2) he
  rw [hidCarriers_tok e.1 0 0 e.2 n1 n2] at hxe
  exact ⟨e, he, (leafCarT_fst _ _ x hxe).symm⟩

/-- **The colour bit of a carrier of a turn of a compressed subexpression is its colour bit in the subexpression.** -/
theorem c1TurnWin_colAt (Cat : PlusCatalogue (plusDataAt X R ex)) (wsr ws : WordProgram)
    {c f : CExpr (plusRD X R ex).signature} {p : List Step} (hp : compressedSub c p = some f) {x : ℕ × ℕ}
    (hx : x ∈ hidCarriers X R ex ws f 0) :
    colAt Cat wsr (leavesFrom c 0) (compressedBase c p 0 + x.1, x.2) = colAt Cat wsr (leavesFrom f 0) x := by
  obtain ⟨e, he, hex⟩ := hidCarriers_leaf X R ex ws f hx
  have he' : (compressedBase c p 0 + e.1, e.2) ∈ leavesFrom c 0 := by
    refine compressedSub_leaves c p 0 hp _ ?_
    rw [leavesFrom_offset f]
    exact List.mem_map.mpr ⟨e, he, by simp [Nat.add_comm]⟩
  have h1 := colAt_of_mem (Cat := Cat) (ws := wsr) (leavesFrom_nodup c 0) he' x.2
  have h2 := colAt_of_mem (Cat := Cat) (ws := wsr) (leavesFrom_nodup f 0) he x.2
  have hxe : x = (e.1, x.2) := Prod.ext hex.symm rfl
  conv_rhs => rw [hxe]
  rw [← hex]
  exact h1.trans h2.symm

end Generic

/-! ## The list of the hidden readers and the list of the hidden turns -/

section Order

variable {α : Type}

/-- The turns off the colour, in the order of the turns. -/
def c1OffCol (col : ℕ × ℕ → Bool) (LT : List (ℕ × (ℕ × ℕ))) : List (ℕ × (ℕ × ℕ)) := LT.filter fun e => !col e.2

/-- **The local coordinates of the hidden readers kept**: the coordinates of the turns off the colour. -/
def c1HidL (col : ℕ × ℕ → Bool) (LT : List (ℕ × (ℕ × ℕ))) : List ℕ := (c1OffCol col LT).map Prod.fst

/-- **The keys of the hidden turns**, one for every turn off the colour, in the same order. -/
def c1Q1L (col : ℕ × ℕ → Bool) (kf : ℕ × ℕ → α) (LT : List (ℕ × (ℕ × ℕ))) : List α :=
  (c1OffCol col LT).map fun e => kf e.2

/-- **The key at the place of a hidden reader is the key of its turn** (the order of the hidden turns is the order of
their coordinates): at a turn off the colour with the coordinate `y` and the carrier `z`, when the coordinates are
distinct, `y` is a kept hidden reader and the key at its place is `kf z`. -/
theorem c1Q1L_at (col : ℕ × ℕ → Bool) (kf : ℕ × ℕ → α) (wc : List ℕ) (hc : List (ℕ × ℕ)) (hnd : wc.Nodup)
    {i y : ℕ} {z : ℕ × ℕ} (hy : wc[i]? = some y) (hz : hc[i]? = some z) (hcol : col z = false) :
    y ∈ c1HidL col (wc.zip hc) ∧
      (c1Q1L col kf (wc.zip hc))[(c1HidL col (wc.zip hc)).idxOf y]? = some (kf z) := by
  have hmem : (y, z) ∈ c1OffCol col (wc.zip hc) := by
    refine List.mem_filter.mpr ⟨?_, by simp [hcol]⟩
    rw [List.mem_iff_getElem?]
    exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hy, hz⟩⟩
  have hsub : ∀ (l₁ : List ℕ) (l₂ : List (ℕ × ℕ)), ((l₁.zip l₂).map Prod.fst).Sublist l₁ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a l₁ ih =>
      intro l₂
      cases l₂ with
      | nil => simp
      | cons b l₂ => simpa using (ih l₂).cons₂ a
  have hnd' : (c1HidL col (wc.zip hc)).Nodup :=
    ((List.filter_sublist.map Prod.fst).trans (hsub wc hc)).nodup hnd
  obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp hmem
  have hy' : (c1HidL col (wc.zip hc))[t]'(by simpa [c1HidL] using ht) = y := by
    simp [c1HidL, hte]
  refine ⟨hy' ▸ List.getElem_mem _, ?_⟩
  rw [← hy', hnd'.idxOf_getElem]
  simp [c1Q1L, List.getElem?_map, List.getElem?_eq_getElem ht, hte]

end Order

end SymPlGH.Paper.Section14Record
