module

public import SymPlGH.Paper.Section14WrapCrossMirrorDrop
public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14WrapCrossTableAppend
public import SymPlGH.Paper.Section14PlusGateForced
public import SymPlGH.Paper.Section14RecordPlusDatumForcedTwist

/-!
# The crossings of a crossing wrap evaluated at the labels of a key (Lemma 14.36, Lemma 14.51)

At a crossing wrap of `D⁺` by a port whose string `Y` has several letters, the crossings `χ`, their colour readers
replaced and read with mirrors, evaluate at unit labels whose readers read the numbers `ns` of the positions of `Y`
(`CrossLayerReads`) to the crossings of the colour wires with the whole string: the bent crossing of the colour (the
read cup and the read cap of `Y` at the numbers of their places and the crossing of the colour with `Y^∨`) and the dual
colour bent along the cup and the cap of the colour, assembled as the rows of the crossing grid.

* `readLettersOf_mapSig`, `readLettersOf_readDropK`, `length_readSlots_eq_readLetters`: the readers of the expressions;
* `plusTable_colour_isSome`, `plusTable_colour_reads`: the crossing of a colour with a word of old letters is in the
  table, and its readers are of the colour;
* `plusEvalL_of_sigma`: the value of an expression at the labels reading given numbers;
* `plusAtom_readCup_length`, `plusAtom_readCap_length`, `plusAtom_table_nil`, `plusAtom_colourCup_nil`,
  `plusAtom_colourCap_nil`: the readers of the parts of the crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  (C : GateData T S)

/-- **Expressions equal up to their words have equal values** at corresponding labels, which read the same numbers. -/
theorem eval_of_sigma {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (he : (⟨u, v, e⟩ : Σ a b, Expr S a b) = ⟨u', v', e'⟩) (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) :
    ∃ (ℓ' : Expr.Labels R.Perms C.readers e') (h' : LabOne e' ℓ') (hp' : wordPerm T.σ u' = wordPerm T.σ v'),
      (∀ f, LayerReads f e ℓ → LayerReads f e' ℓ') ∧ eval C e ℓ h hp = eval C e' ℓ' h' hp' := by
  cases he
  exact ⟨ℓ, h, hp, fun _ x => x, rfl⟩

end SymPlGH.Paper.StepsDiscs.GateValue

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Letters

variable {n : ℕ} {S S' : CouponSignature n}

private theorem readLettersOf_eqRec {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b) :
    readLettersOf (hb ▸ ha ▸ e : Expr S' u v) = readLettersOf e := by
  subst ha hb
  rfl

/-- **A change of signature keeps the letters read.** -/
theorem readLettersOf_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), readLettersOf (Expr.mapSig f hin hout e) = readLettersOf e
  | _, _, .coupon k => readLettersOf_eqRec (hin k) (hout k) (Evaluation.Odd.Record.Expr.coupon (f k))
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp a b => by
      show readLettersOf (Expr.mapSig f hin hout a) ++ readLettersOf (Expr.mapSig f hin hout b) = _
      rw [readLettersOf_mapSig f hin hout a, readLettersOf_mapSig f hin hout b]
      rfl
  | _, _, .tensor a b => by
      show readLettersOf (Expr.mapSig f hin hout a) ++ readLettersOf (Expr.mapSig f hin hout b) = _
      rw [readLettersOf_mapSig f hin hout a, readLettersOf_mapSig f hin hout b]
      rfl

/-- **Replacing the readers of the letters of `P` keeps the readers of the other letters.** -/
theorem readLettersOf_readDropK (P : Fin n → Bool) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), readLettersOf (readDropK P e) = (readLettersOf e).filter (fun a => !P a)
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read a => by
      show readLettersOf (readOrId (S := S) (P a) a) = _
      cases h : P a <;> simp [readOrId, readLettersOf, h]
  | _, _, .comp a b => by
      show readLettersOf (readDropK P a) ++ readLettersOf (readDropK P b) = _
      rw [readLettersOf_readDropK P a, readLettersOf_readDropK P b]
      exact (List.filter_append ..).symm
  | _, _, .tensor a b => by
      show readLettersOf (readDropK P a) ++ readLettersOf (readDropK P b) = _
      rw [readLettersOf_readDropK P a, readLettersOf_readDropK P b]
      exact (List.filter_append ..).symm

/-- **One reader slot per letter read.** -/
theorem length_readSlots_eq_readLetters : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (readSlots e).length = (readLettersOf e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp a b => by
      simp only [readSlots, readLettersOf, List.length_append, List.length_map, length_readSlots_eq_readLetters a,
        length_readSlots_eq_readLetters b]
  | _, _, .tensor a b => by
      simp only [readSlots, readLettersOf, List.length_append, List.length_map, length_readSlots_eq_readLetters a,
        length_readSlots_eq_readLetters b]

/-- An expression reading no letter has no reader slot. -/
theorem readSlots_eq_nil_of_readLettersOf {u v : List (Fin n)} (e : Expr S u v) (h : readLettersOf e = []) :
    readSlots e = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_readSlots_eq_readLetters, h]; rfl)

/-- The numbers of the read cup in the reading of the crossings of a string. -/
theorem crossReadsPat_cupNums (m : ℕ) (ns : ℕ → ℕ) {i : ℕ} (hi : i < 2 * m) : crossReadsPat m ns i = cupNums m ns i := by
  unfold crossReadsPat cupNums
  have h : i % (4 * m) = i := Nat.mod_eq_of_lt (by omega)
  rw [h]
  split_ifs <;> first | rfl | omega

/-- The numbers of the read cap in the reading of the crossings of a string. -/
theorem crossReadsPat_capNums (m : ℕ) (ns : ℕ → ℕ) {i : ℕ} (hi : i < 2 * m) :
    crossReadsPat m ns (i + 2 * m) = capNums m ns i := by
  unfold crossReadsPat capNums
  have h : (i + 2 * m) % (4 * m) = i + 2 * m := Nat.mod_eq_of_lt (by omega)
  rw [h]
  split_ifs <;> first | rfl | (congr 1; omega) | omega

/-- An expression without readers reads any numbers. -/
theorem layerReads_of_nil {G : Type} {readers : Fin n → ℕ} {u v : List (Fin n)} {e : Expr S u v}
    (h : readSlots e = []) (f : ℕ → ℕ) (ℓ : Expr.Labels G readers e) : LayerReads f e ℓ := by
  intro m s hm
  rw [h] at hm
  simp at hm

end Letters


section Plus

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs.GateValue
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {wsr : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X
local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐂" => plusKeyGD X
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐀" => (concreteCat X).colourLetter
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐌" => Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx

/-- **The crossing of the forward colour of a side with a word of old letters is a read crossing of the table.** -/
theorem plusCrossTableS_isSome (s : Bool) {Y : Word}
    (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    (crossTableS X (routeTyping X) (concExtra X) s (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y)).isSome := by
  unfold crossTableS
  rw [dif_pos ⟨⟨by rw [List.dropLast_concat], by rw [List.dropLast_concat]⟩, by rw [List.dropLast_concat]; exact hYo⟩,
    Option.isSome_map]
  exact crossReadR_isSome X (routeTyping X) (concExtra X) s _ (by
    rw [List.dropLast_concat]
    exact fun a ha => routeNames_old X (routeTyping X) _ (hYo a ha))

/-- The crossings of the table at a word of old letters followed by the forward colour of a side. -/
theorem plusCrossTable_isSome (s : Bool) {Y : Word}
    (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    (crossTable X (routeTyping X) (concExtra X) (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y)).isSome := by
  unfold crossTable
  cases hf : crossTableS X (routeTyping X) (concExtra X) false (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) with
  | some _ => rfl
  | none =>
      cases s
      · have := plusCrossTableS_isSome (X := X) false hYo
        rw [hf] at this
        exact absurd this (by simp)
      · simpa [Option.orElse] using plusCrossTableS_isSome (X := X) true hYo

/-- **The entry of the table at the crossing of the forward colour of a side with a word of old letters.** -/
theorem plusTable_colour_isSome (s : Bool) {Y : Word}
    (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    ((𝐗).table (concreteCat X).crossLabel (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y)).isSome := by
  show (plusTableT X (routeTyping X) (concExtra X) (plusTrLabel X (routeTyping X)) _ _).isSome
  unfold plusTableT
  rw [if_pos rfl]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (plusCrossTable_isSome (X := X) s hYo)
  rw [he]
  rfl

/-- **The entry of the table at the crossing of the forward colour of a side with a word of old letters reads only
the colour.** -/
theorem plusTable_colour_reads (s : Bool) {Y : Word}
    (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {E : OExpr (𝐔).signature ((Y ++ [𝐂𝐨 s]).map (𝐥𝐨)) ((𝐂𝐨 s :: Y).map (𝐥𝐨))}
    (hE : (𝐗).table (concreteCat X).crossLabel (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) = some E) :
    readLettersOf (readDropK (𝐏𝐜) E) = [] := by
  rw [readLettersOf_readDropK]
  have hT : plusTableT X (routeTyping X) (concExtra X) (concreteCat X).crossLabel _ _ = some E := hE
  rcases (plusTableT_cases X (routeTyping X) (concExtra X) hT).2 with hct | ⟨hnone, -⟩
  · obtain ⟨s', Y', hu, hv, -, e', he', hEq⟩ := crossTable_shape X (routeTyping X) (concExtra X) hct
    obtain ⟨e₀, he₀, rfl⟩ := crossReadR_eq X (routeTyping X) (concExtra X) s' Y' he'
    rw [readLettersOf_heq E _ (congrArg (List.map (𝐥𝐨)) hu) (congrArg (List.map (𝐥𝐨)) hv) hEq]
    show (readLettersOf e₀ ++ ((readLettersOf (Expr.id (S := (𝐔).signature) [𝐥𝐨 (𝐂𝐨 s')]) ++ [𝐥𝐨 (𝐂𝐨 s')]) ++
      readLettersOf (Expr.id (S := (𝐔).signature) (Y'.map (𝐥𝐨))))).filter _ = []
    rw [readLettersOf_crossWordR X (routeTyping X) (concExtra X) s' false false Y' he₀]
    simp [readLettersOf, colF_colourAt]
  · exfalso
    have := plusCrossTable_isSome (X := X) s hYo
    rw [hnone] at this
    exact absurd this (by simp)

/-- **The value of an expression at the labels reading given numbers**, from any labels of an expression equal to it
up to its words. -/
theorem plusEvalL_of_sigma {u v u' v' : List (Fin (𝐔).letters)} {e : Expr (𝐒) u v} {e' : Expr (𝐒) u' v'}
    (he : (⟨u, v, e⟩ : Σ a b, Expr (𝐒) a b) = ⟨u', v', e'⟩) {f : ℕ → ℕ} (ℓ : Expr.Labels (𝐏) (𝐫𝐝) e)
    (hl : LabOne e ℓ) (hr : LayerReads f e ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    plusEvalL X e' f = some (eval (𝐂) e ℓ hl hp) := by
  cases he
  have H : (∃ ℓ' : Expr.Labels (𝐏) (𝐫𝐝) e, LabOne e ℓ' ∧ LayerReads f e ℓ') ∧
      wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v := ⟨⟨ℓ, hl, hr⟩, hp⟩
  unfold plusEvalL
  rw [dif_pos H]
  exact congrArg some (eval_eq_of_layerReads (𝐂) e _ ℓ _ hl H.1.choose_spec.2 hr _ _)

/-- The readers of the read cup of a word of letters other than colours, replaced and read with mirrors: two per
letter. -/
theorem plusAtom_readCup_length {Z : Word}
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (h : (Z ++ WordNode.dualWord Z).map (𝐥𝐨) = Z.map (𝐥𝐨) ++ (WordNode.dualWord Z).map (𝐥𝐨)) :
    (readSlots (𝐌 (readDropK (𝐏𝐜) (SymPlGH.Record.Direct.castTarget h
      (readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) Z))))).length = 2 * Z.length := by
  erw [length_readSlots_eq_readLetters, readLettersOf_mapSig, readLettersOf_readDropK, readLettersOf_castTarget,
    readLettersOf_readCup, List.filter_eq_self.mpr]
  · simp only [List.length_map, List.length_append, WordNode.dualWord, List.length_reverse]
    omega
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hz with hz | hz
    · simp [(hZ z hz).1]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      simp [(hZ y (List.mem_reverse.mp hy)).2]

/-- The readers of the read cap of a word of letters other than colours, replaced and read with mirrors: two per
letter. -/
theorem plusAtom_readCap_length {Z : Word}
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (h : (WordNode.dualWord Z ++ Z).map (𝐥𝐨) = (WordNode.dualWord Z).map (𝐥𝐨) ++ Z.map (𝐥𝐨)) :
    (readSlots (𝐌 (readDropK (𝐏𝐜) (castSource h
      (wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) Z))))).length = 2 * Z.length := by
  erw [length_readSlots_eq_readLetters, readLettersOf_mapSig, readLettersOf_readDropK, readLettersOf_castSource,
    wordCapAt_noRail, readLettersOf_readCap, List.filter_eq_self.mpr]
  · simp only [List.length_map, List.length_append, WordNode.dualWord, List.length_reverse]
    omega
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      simp [(hZ y (List.mem_reverse.mp hy)).2]
    · simp [(hZ z hz).1]

/-- The crossing of the forward colour of a side with a word of old letters has no readers once its colour readers
are replaced. -/
theorem plusAtom_table_nil (s : Bool) {Y : Word}
    (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {E : OExpr (𝐔).signature ((Y ++ [𝐂𝐨 s]).map (𝐥𝐨)) ((𝐂𝐨 s :: Y).map (𝐥𝐨))}
    (hE : (𝐗).table (concreteCat X).crossLabel (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) = some E) {u v : List (Fin (𝐔).letters)}
    (h : (Y ++ [𝐂𝐨 s]).map (𝐥𝐨) = u) (h' : (𝐂𝐨 s :: Y).map (𝐥𝐨) = v) :
    readSlots (𝐌 (readDropK (𝐏𝐜) (SymPlGH.Record.Direct.castTarget h' (castSource h E)))) = [] := by
  apply readSlots_eq_nil_of_readLettersOf
  erw [readLettersOf_mapSig, readLettersOf_readDropK, readLettersOf_castTarget, readLettersOf_castSource,
    ← readLettersOf_readDropK, plusTable_colour_reads s hYo hE]

/-- The read cup of a colour has no readers once its colour readers are replaced. -/
theorem plusAtom_colourCup_nil (s : Bool) :
    readSlots (𝐌 (readDropK (𝐏𝐜) (readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) [𝐂𝐨 s]))) = [] := by
  apply readSlots_eq_nil_of_readLettersOf
  erw [readLettersOf_mapSig, readLettersOf_readDropK, readLettersOf_readCup, List.filter_eq_nil_iff]
  intro a ha
  simp only [List.singleton_append, WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp [colF_colourAt s false]
  · simp [show (𝐏𝐜) (𝐥𝐨 (dualLetter (𝐂𝐨 s))) = true from colF_colourAt s true]

/-- The read cap of a colour has no readers once its colour readers are replaced. -/
theorem plusAtom_colourCap_nil (s : Bool) :
    readSlots (𝐌 (readDropK (𝐏𝐜) (wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) [𝐂𝐨 s]))) = [] := by
  apply readSlots_eq_nil_of_readLettersOf
  erw [readLettersOf_mapSig, readLettersOf_readDropK, wordCapAt_noRail, readLettersOf_readCap,
    List.filter_eq_nil_iff]
  intro a ha
  simp only [List.singleton_append, WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append] at ha
  rcases ha with rfl | rfl
  · simp [show (𝐏𝐜) (𝐥𝐨 (dualLetter (𝐂𝐨 s))) = true from colF_colourAt s true]
  · simp [colF_colourAt s false]

/-- The letters of the dual of a word of old letters are old. -/
theorem old_dualWord {Y : Word} (hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  exact hYo z (List.mem_reverse.mp hz)

end Plus

end SymPlGH.Paper.Section14Record

