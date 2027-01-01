module

public import SymPlGH.Paper.Section14PlusDiscCodeSteps
public import SymPlGH.Paper.Section14PlusFoldShapes

/-!
# The range of the codes of the fold and the code of the gate (proof of Lemma 14.36)

* `codeList_getD_lt`: when the table of the codes takes codes below `M` to a code below `M`, every code of the query
  lies below `M`;
* `codeList_getD_last_single`: an entry appended after the list, of a shape whose table returns the one code of its
  row, with the row `[p]` at every choice, has the code of the entry `p`;
* `plusFoldOut_lt`: the table of the codes of the fold takes codes below the layout to a code below the layout.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

section CodeRange

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r]
  (Sh : DiscShapes K V r)
  {E : Type} {eE : BitEncoding E} {d : ℕ}
  (entsP : Program E (List (FoldDiscEntry Sh.count)) eE (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((E × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
  (out : Fin Sh.count → Fin r → List (Fin r) → Fin r)

theorem foldl_codeStep_lt {M : ℕ} (hM : 0 < M) (hout : ∀ s v cs, (∀ c ∈ cs, c.val < M) → (out s v cs).val < M)
    (e : E) (zs : List (Fin d)) :
    ∀ (l : List (ℕ × FoldDiscEntry Sh.count)) (st : List (Fin r)), (∀ c ∈ st, c.val < M) →
      ∀ c ∈ l.foldl (codeStep Sh chooseP out e zs) st, c.val < M
  | [], st, h => by simpa using h
  | te :: l, st, h => by
      rw [List.foldl_cons]
      refine foldl_codeStep_lt hM hout e zs l _ ?_
      intro c hc
      unfold codeStep at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h c hc
      · rw [List.mem_singleton] at hc
        rw [hc]
        refine hout _ _ _ fun c' hc' => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc'
        rw [List.getD_eq_getElem?_getD]
        cases hp : st[p]? with
        | none => simpa using hM
        | some c'' => exact h c'' (List.mem_of_getElem? hp)

/-- **Every code of the query lies below `M`** when the table takes codes below `M` to a code below `M`. -/
theorem codeList_getD_lt {M : ℕ} (hM : 0 < M) (hout : ∀ s v cs, (∀ c ∈ cs, c.val < M) → (out s v cs).val < M)
    (e : E) (zs : List (Fin d)) (t : ℕ) : ((codeList Sh entsP chooseP out e zs).getD t 0).val < M := by
  rw [List.getD_eq_getElem?_getD]
  cases ht : (codeList Sh entsP chooseP out e zs)[t]? with
  | none => simpa using hM
  | some c =>
      exact foldl_codeStep_lt Sh chooseP out hM hout e zs _ [] (by simp) c (List.mem_of_getElem? ht)

/-- **The code of an entry appended after a list**, of a shape whose table returns the one code of its row, with the
row `[p]` at every choice for an entry `p` of the list, is the code of the entry `p`. -/
theorem codeList_getD_last_single (e : E) (zs : List (Fin d)) {l : List (FoldDiscEntry Sh.count)}
    {g : FoldDiscEntry Sh.count} (hents : entsP.run e = l ++ [g]) {s₀ : Fin Sh.count} (hs : g.1 = s₀) {p : ℕ}
    (hrow : ∀ v : Fin r, g.row v = [p]) (hp : p < l.length) (hout₀ : ∀ v c, out s₀ v [c] = c) :
    (codeList Sh entsP chooseP out e zs).getD l.length 0 = (codeList Sh entsP chooseP out e zs).getD p 0 := by
  have ht : l.length < (entsP.run e).length := by rw [hents, List.length_append]; simp
  have hg : (entsP.run e)[l.length] = g := by
    simp only [hents, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  rw [codeList_step Sh entsP chooseP out e zs ht (by rw [hg, hrow]; simpa using hp), hg, hrow, hs]
  exact hout₀ _ _

end CodeRange

/-! ## The range of the table of the codes of the fold -/

section FoldOut

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

variable {N Dn r' nb : ℕ} [NeZero r'] {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏 ≤ r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (topC : Fin r' → 𝐏)
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature 𝐏 (𝐫𝐝))
  (HbA : ℕ)
  (topF : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin r' →
    List (Fin r') → 𝐏)

/-- The layout bound of the codes of the fold. -/
local notation "𝐛𝐧𝐝" => (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card 𝐏

/-- The layout bound is positive. -/
theorem plusFoldBound_pos : 0 < 𝐛𝐧𝐝 := Nat.mul_pos (Nat.succ_pos _) (plusPerms_card_pos X)

/-- **The code with a direction and a top label lies below the layout.** -/
theorem plusFoldRepTop_lt (k : Fin r') (g : 𝐏) : (plusFoldRepTop X Cp₀ finite hD k g).val < 𝐛𝐧𝐝 := by
  unfold plusFoldRepTop plusCodeRepTop
  rw [Fin.val_castLE]
  exact (finProdFinEquiv _).isLt

set_option maxHeartbeats 1000000 in
/-- **The table of the codes of the fold takes codes below the layout to a code below the layout.** -/
theorem plusFoldOut_lt (s : Fin (plusFoldShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r'
      (PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex))).count)
    (v : Fin r') (cs : List (Fin r')) (hcs : ∀ c ∈ cs, c.val < 𝐛𝐧𝐝) :
    (plusFoldOut X Cp₀ finite hD dir topC brep itemsF tailF HbA topF s v cs).val < 𝐛𝐧𝐝 := by
  have h0 := plusFoldBound_pos X Cp₀ finite
  unfold plusFoldOut
  split
  · exact plusFoldRepTop_lt X Cp₀ finite hD _ _
  · exact plusFoldRepTop_lt X Cp₀ finite hD _ _
  · unfold plusWrapOutOf
    split
    · rw [Fin.val_castLE]
      exact Fin.isLt _
    · exact h0
  · split
    · rename_i h1
      match cs, h1 with
      | [c], _ => exact hcs c (by simp)
    · exact h0
  · exact h0

end FoldOut

end SymPlGH.Paper.Section14Record
