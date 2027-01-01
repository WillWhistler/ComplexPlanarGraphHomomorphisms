module

public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafTables
public import SymPlGH.Evaluation.Summation.TupleRecoding

/-!
# The labels of the local legs of the leaves and the blocks of the leaves in the fold

Lemma 14.36 (at the fixed local maps: the readings of the bounded local legs of the leaves),
with the quotient lemma of Section 12.

The local legs of the leaves are labels with one list of values `V` (`uniformSegment`): as many labels as the markers
of a program, the label `ℓ` read with the values `V`. Placed first in the third segment of the labels of the support
fold, before the labels of the root, the fibre of the label `ℓ` at `V[k]` is at `ℓ * |V| + k` after the fibres of the
first two segments (`fibreIdx_uniform`, `foldRel_uniformFibre`). A leaf whose legs are the labels `p * B + j`, `j < m`,
has its block read through a finite table of their values from the fibres of `p * B` on (`denotesAt_leafBlock_labels`).

The legs of a node (`legValue`) are the codes of its variables and the slots of the letters of its input selection, read
among `rV` values. The part of the tuple at a node reached from the root is a segment of the tuple of the root
(`RowVisits.y_eq`), so the code of a variable of a node is the code of a fixed variable of the root, a label
congruence on a domain where the codes decode the blocks (`labelCongruence_decodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB)
open EvenProg (addP addP_run)

/-! ## The legs of a node -/

section Legs

variable {n d : ℕ} {readers : Fin n → ℕ}

/-- The selected letters of the readers are as many as the readers. -/
theorem card_sigma_readers : Fintype.card (Σ a : Fin n, Fin (readers a)) = ∑ a, readers a := by
  simp [Fintype.card_sigma]

/-- **The code of a selected letter among `rV` values**: the readers of the letters numbered one letter after the
other, the slot `i` of the letter `a` at the number of the readers of the letters before `a` plus `i`. -/
def slotLegCode {rV : ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (s : Σ a : Fin n, Fin (readers a)) :
    Fin rV :=
  Fin.castLE (by rw [← card_sigma_readers]; exact hs) (finSigmaFinEquiv s)

/-- The slot leg code is injective. -/
theorem slotLegCode_injective {rV : ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) :
    Function.Injective (slotLegCode hs) :=
  fun _ _ e => finSigmaFinEquiv.injective (Fin.castLE_injective _ e)

/-- **The code of the slot `i` of the letter `a`** is the number of the readers of the letters before `a` plus `i`. -/
theorem slotLegCode_val {rV : ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (a : Fin n)
    (i : Fin (readers a)) :
    (slotLegCode hs ⟨a, i⟩ : ℕ) = ∑ j : Fin a, readers (Fin.castLE a.2.le j) + i := by
  simp [slotLegCode]

/-- **The leg `j` of a node**, read among `rV` values: the code of its variable `j` when `j < By`, the slot of the
letter `j - By` of its input selection otherwise, and `dflt` off the lists. -/
def legValue (By rV : ℕ) (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (ys : List (Fin d)) (tu : TSel readers) (j : ℕ) : Fin rV :=
  if j < By then (ys.map (Fin.castLE hd)).getD j dflt
  else (tu.map (slotLegCode hs)).getD (j - By) dflt

/-- **The last leg of a node**, read among `rV` values: the slot of the last letter of its input selection, `dflt` at
the empty selection. -/
def lastValue {rV : ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (dflt : Fin rV) (tu : TSel readers) :
    Fin rV :=
  (tu.getLast?.map (slotLegCode hs)).getD dflt

/-- **The last leg of a node is its leg at the position before the length of its input**, the legs read with no
variable and the input cut at its length. -/
theorem lastValue_eq_legValue {rV : ℕ} (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV)
    (dflt : Fin rV) (ys : List (Fin d)) (tu : TSel readers) {m : ℕ} (hm : tu.length = m) :
    lastValue hs dflt tu = legValue 0 rV hd hs dflt ys (tu.take m) (m - 1) := by
  subst hm
  simp only [List.take_length, legValue, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, lastValue]
  rcases List.eq_nil_or_concat tu with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp

/-- The last letter of a list is the first of its letters after all but one. -/
theorem getD_take_drop_last {α β : Type} (f : α → β) (l : List α) (b : β) :
    ((List.take 1 (List.drop (l.length - 1) l)).map f).getD 0 b = (l.getLast?.map f).getD b := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp

end Legs

/-! ## The codes of the variables -/

section Codes

variable {m D d q : ℕ} {s : Fin m → ℕ} {β : ∀ j, Fin D → Option (Fin (s j) → Fin q)}

/-- **The code of a variable is a label congruence** on a preserved domain where the codes decode the blocks: equal
codes have equal blocks, the operation acts on the blocks coordinatewise, and a block has at most one code. -/
theorem labelCongruence_decodes (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin (∑ j, s j) → Fin q) → Prop)
    (hdom : PreservesRelation op dom) (cz : (Fin (∑ j, s j) → Fin q) → Fin m → Fin D)
    (hdec : ∀ t, dom t → SymPlGH.Evaluation.Summation.Decodes s β (cz t) t)
    (hinj : ∀ j c c' x, β j c = some x → β j c' = some x → c = c') (j : Fin m) :
    LabelCongruence op dom (fun t => cz t j) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have blk : ∀ t t', dom t → dom t' → cz t j = cz t' j →
      SymPlGH.Evaluation.Summation.blocksOf s t j = SymPlGH.Evaluation.Summation.blocksOf s t' j := by
    intro t t' ht ht' e
    have h := hdec t ht j
    rw [e, hdec t' ht' j] at h
    exact (Option.some.inj h).symm
  have hop : ∀ x y w : Fin (∑ j, s j) → Fin q,
      SymPlGH.Evaluation.Summation.blocksOf s (tupleTernaryOperation op x y w) j =
        fun i => op (SymPlGH.Evaluation.Summation.blocksOf s x j i)
          (SymPlGH.Evaluation.Summation.blocksOf s y j i) (SymPlGH.Evaluation.Summation.blocksOf s w j i) :=
    fun _ _ _ => rfl
  have hb₁ : SymPlGH.Evaluation.Summation.blocksOf s (tupleTernaryOperation op a b c) j =
      SymPlGH.Evaluation.Summation.blocksOf s (tupleTernaryOperation op a' b' c') j := by
    rw [hop, hop, blk a a' ha ha' e₁, blk b b' hb hb' e₂, blk c c' hc hc' e₃]
  have d₁ : β j (cz (tupleTernaryOperation op a b c) j) =
      some (SymPlGH.Evaluation.Summation.blocksOf s (tupleTernaryOperation op a b c) j) :=
    hdec _ (hdom a b c ha hb hc) j
  have d₂ : β j (cz (tupleTernaryOperation op a' b' c') j) =
      some (SymPlGH.Evaluation.Summation.blocksOf s (tupleTernaryOperation op a' b' c') j) :=
    hdec _ (hdom a' b' c' ha' hb' hc') j
  rw [hb₁] at d₁
  exact hinj j _ _ _ d₁ d₂

end Codes

/-! ## The part of the tuple at a node reached from the root -/

section Parts

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : SymPlGH.Record.Direct.CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {Z : Type}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → SymPlGH.Record.Direct.CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : SymPlGH.Record.Direct.CExpr S → Bool}

/-- **The part of the tuple at a node reached from the root is a segment of the tuple of the root**: the variables of
the node from a fixed offset, within the variables of the root. -/
theorem RowVisits.y_eq {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (hy₀ : ∀ z, (v₀.y z).length ≤ nVars v₀.node) :
    ∃ vb, vb + nVars v.node ≤ nVars v₀.node ∧ ∀ z, v.y z = ((v₀.y z).drop vb).take (nVars v.node) := by
  induction hv with
  | root => exact ⟨0, by omega, fun z => by rw [List.drop_zero, List.take_of_length_le (hy₀ z)]⟩
  | @compL u f g _ hn _ ih =>
      obtain ⟨vb, hle, h⟩ := ih
      rw [hn, EvenProg.nVars_comp] at hle
      refine ⟨vb, by show vb + nVars f ≤ _; omega, fun z => ?_⟩
      show (u.y z).take (nVars f) = ((v₀.y z).drop vb).take (nVars f)
      rw [h z, hn, List.take_take, EvenProg.nVars_comp]
      congr 1
      omega
  | @compR u f g _ hn _ ih =>
      obtain ⟨vb, hle, h⟩ := ih
      rw [hn, EvenProg.nVars_comp] at hle
      refine ⟨vb + nVars f, by show vb + nVars f + nVars g ≤ _; omega, fun z => ?_⟩
      show (u.y z).drop (nVars f) = ((v₀.y z).drop (vb + nVars f)).take (nVars g)
      rw [h z, hn, List.drop_take, List.drop_drop, EvenProg.nVars_comp, Nat.add_sub_cancel_left, Nat.add_comm vb]
  | @tensorL u f g _ hn ih =>
      obtain ⟨vb, hle, h⟩ := ih
      rw [hn, EvenProg.nVars_tensor] at hle
      refine ⟨vb, by show vb + nVars f ≤ _; omega, fun z => ?_⟩
      show (u.y z).take (nVars f) = ((v₀.y z).drop vb).take (nVars f)
      rw [h z, hn, List.take_take, EvenProg.nVars_tensor]
      congr 1
      omega
  | @tensorR u f g _ hn ih =>
      obtain ⟨vb, hle, h⟩ := ih
      rw [hn, EvenProg.nVars_tensor] at hle
      refine ⟨vb + nVars f, by show vb + nVars f + nVars g ≤ _; omega, fun z => ?_⟩
      show (u.y z).drop (nVars f) = ((v₀.y z).drop (vb + nVars f)).take (nVars g)
      rw [h z, hn, List.drop_take, List.drop_drop, EvenProg.nVars_tensor, Nat.add_sub_cancel_left, Nat.add_comm vb]

end Parts

/-! ## A segment of labels with one list of values -/

section Uniform

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (V : List (Fin r))
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a)

/-- **A segment of labels with one list of values**: as many labels as the markers of a program, every label read
with the values `V`. -/
def uniformSegment : LabelSegment bits q r arity where
  lenP := (lengthFramedList _).comp markersP
  rdsProgram := (mapFramedList ((Program.identity NB).fanout (constant NB (listBitEncoding (finBitEncoding r)) V))).comp
    ((EvenProg.rangeOfProgram unitBitEncoding).comp markersP)
  lab := lab
  queryP := queryP
  read := read
  rds_lt x lv hlv := by
    simp only [Program.comp_run, mapFramedList_run, EvenProg.rangeOfProgram_run, List.mem_map, List.mem_range,
      Program.fanout_run, Program.identity_run, constant_run] at hlv
    obtain ⟨ℓ, hℓ, rfl⟩ := hlv
    simpa [lengthFramedList_run] using hℓ

/-- The length program of a uniform segment counts the markers. -/
theorem uniformSegment_lenP_run (x : Context) :
    (uniformSegment markersP V lab queryP read).lenP.run x = (markersP.run x).length := by
  simp [uniformSegment, lengthFramedList_run]

/-- The readings program of a uniform segment reads `V` at every marker. -/
theorem uniformSegment_rdsP_run (x : Context) :
    (uniformSegment markersP V lab queryP read).rdsProgram.run x =
      (List.range (markersP.run x).length).map fun ℓ => (ℓ, V) := by
  simp [uniformSegment]

/-- Taking `ℓ` uniform readings gives `ℓ` times the number of values. -/
theorem valueCount_take_uniform (x : Context) (ℓ : ℕ) (hℓ : ℓ ≤ (markersP.run x).length) :
    valueCount (((uniformSegment markersP V lab queryP read).rdsProgram.run x).take ℓ) = ℓ * V.length := by
  rw [uniformSegment_rdsP_run, ← List.map_take, List.take_range, Nat.min_eq_left hℓ]
  unfold valueCount
  rw [List.map_map]
  simp [Function.comp_def, List.sum_replicate]

end Uniform

/-! ## The labels of the legs before the labels of the root -/

section Placed

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (V : List (Fin r))
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (read : ∀ x ℓ (a : Fin (arity x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = lab x ℓ a)
  (W K FR : LabelSegment bits q r arity)

/-- The labels of the legs, then the labels of the root. -/
local notation "𝔉" => LabelSegment.append (uniformSegment markersP V lab queryP read) FR

/-- **The label `ℓ` of the legs** among the labels of the three segments. -/
theorem labelsLab_uniform (x : Context) {ℓ : ℕ} (hℓ : ℓ < (markersP.run x).length) (a : Fin (arity x) → Fin q) :
    labelsLab W K 𝔉 x (W.lenP.run x + K.lenP.run x + ℓ) a = lab x ℓ a := by
  rw [labelsLab_third, LabelSegment.append_lab_first _ _ x (by rw [uniformSegment_lenP_run]; exact hℓ)]
  rfl

/-- **The fibre of the label `ℓ` of the legs at the value at `k`**: after the fibres of the first two segments, `|V|`
fibres for every earlier label of the legs. -/
theorem fibreIdx_uniform (x : Context) {ℓ : ℕ} (hℓ : ℓ ≤ (markersP.run x).length) (k : ℕ) :
    fibreIdx (labelsRds W K 𝔉 x) ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ℓ) k =
      (thirdFibreBaseProgram W K).run x + (ℓ * V.length + k) := by
  have hlen : ℓ ≤ ((uniformSegment markersP V lab queryP read).rdsProgram.run x).length := by
    rw [uniformSegment_rdsP_run, List.length_map, List.length_range]
    exact hℓ
  rw [fibreIdx_third, LabelSegment.append_rdsP_run, List.take_append_of_le_length hlen,
    valueCount_take_uniform markersP V lab queryP read x ℓ hℓ]
  omega

/-- **The reading of the label `ℓ` of the legs** among the readings of the three segments. -/
theorem getElem?_labelsRds_uniform (x : Context) {ℓ : ℕ} (hℓ : ℓ < (markersP.run x).length) :
    (labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ℓ]? =
      some (W.lenP.run x + K.lenP.run x + ℓ, V) := by
  have hA : (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length =
      (W.rdsProgram.run x).length + (K.rdsProgram.run x).length := by
    rw [List.length_append, length_shiftReadings]
  unfold labelsRds
  rw [List.getElem?_append_right (by rw [hA]; omega), hA, Nat.add_sub_cancel_left, shiftReadings, List.getElem?_map,
    LabelSegment.append_rdsP_run, List.getElem?_append_left (by
      rw [uniformSegment_rdsP_run, List.length_map, List.length_range]; exact hℓ),
    uniformSegment_rdsP_run, List.getElem?_map, List.getElem?_range hℓ]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  omega

/-- **The relation of the fibre of the label `ℓ` of the legs at the value at `k`**: on the domain, the label is that
value. -/
theorem foldRel_uniformFibre (x : Context) (dom : (Fin (arity x) → Fin q) → Prop) (rest : FoldDefs r) {ℓ : ℕ}
    (hℓ : ℓ < (markersP.run x).length) {k : ℕ} (hk : k < V.length) (z : Fin (arity x) → Fin q) :
    FoldRel dom (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest)
        ((thirdFibreBaseProgram W K).run x + (ℓ * V.length + k)) z ↔
      dom z ∧ lab x ℓ z = V[k] := by
  obtain ⟨hlen, hget⟩ := List.getElem?_eq_some_iff.mp
    (getElem?_labelsRds_uniform markersP V lab queryP read W K FR x hℓ)
  have hj : k < ((labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ℓ]'hlen).2.length := by
    rw [hget]
    exact hk
  have h := foldRel_fibreDefs id dom (fun _ _ => False) (labelsLab W K 𝔉 x) (labelsRds W K 𝔉 x) hlen hj z
  rw [fibreIdx_uniform markersP V lab queryP read W K FR x hℓ.le] at h
  simp only [hget, labelsLab_uniform markersP V lab queryP read W K FR x hℓ, id] at h
  have hlt : (thirdFibreBaseProgram W K).run x + (ℓ * V.length + k) < (fibreDefs id (labelsRds W K 𝔉 x)).length := by
    have hget' := getElem?_fibreDefs id (labelsRds W K 𝔉 x) hlen hj
    rw [fibreIdx_uniform markersP V lab queryP read W K FR x hℓ.le] at hget'
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hget'
    simp at hget'
  rw [foldRel_append_of_lt dom _ _ _ rest hlt, h]

variable {nb nC : ℕ}

/-- **The block of a leaf read through a finite table of its legs denotes its support and its output classes** (Lemma
12.9 at a node of kind F) in a fold whose definitions start with the fibres of the readings of the three segments, when
the legs of the leaf are the labels `p * B + j`, `j < m`, of the legs: its block from the fibres of `p * B` on. -/
theorem denotesAt_leafBlock_labels (x : Context) (dom : (Fin (arity x) → Fin q) → Prop) (rest : FoldDefs r)
    {B₀ : ℕ} {rel : ℕ → (Fin (arity x) → Fin q) → Prop} {sv : Fin nb → (Fin (arity x) → Fin q) → Prop}
    {ov : Fin nb → Fin nC → (Fin (arity x) → Fin q) → Prop} {sb : List (Fin r) → Fin nb → Bool}
    {ob : List (Fin r) → Fin nb → Fin nC → Bool} (p B m : ℕ)
    (hlegs : p * B + m ≤ (markersP.run x).length)
    (hrel : ∀ j < (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length,
      rel j = FoldRel dom (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest) j)
    (hB₀ : (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length ≤ B₀) (hB : BlockRel nb nC (rel := rel) B₀ sv ov)
    (hV : ∀ j < m, ∀ z, dom z → lab x (p * B + j) z ∈ V)
    (hS : ∀ col z, sv col z ↔ dom z ∧ sb (List.ofFn fun j : Fin m => lab x (p * B + j) z) col = true)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ ob (List.ofFn fun j : Fin m => lab x (p * B + j) z) col K = true) :
    DenotesAt dom (labelsLab W K 𝔉 x) B₀
      (readBlock nb nC (List.sections (List.replicate m V))
        (leafPiece ((thirdFibreBaseProgram W K).run x + p * B * V.length) V) sb ob) rel := by
  have hpre : (fibreDefs id (labelsRds W K 𝔉 x)).length ≤ (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length := by
    rw [List.length_append]
    omega
  have hFL : (markersP.run x).length * V.length ≤ valueCount ((𝔉).rdsProgram.run x) := by
    rw [LabelSegment.append_rdsP_run, valueCount_append]
    have h := valueCount_take_uniform markersP V lab queryP read x (markersP.run x).length le_rfl
    rw [List.take_of_length_le (by rw [uniformSegment_rdsP_run, List.length_map, List.length_range])] at h
    omega
  have hlenF := length_fibreDefs_labels W K 𝔉 x
  rw [labelsFibreLenProgram, addP_run, valueCountProgram_run] at hlenF
  have hmul : (p * B + m) * V.length ≤ (markersP.run x).length * V.length := Nat.mul_le_mul_right _ hlegs
  have hfibLt : ∀ j < m, ∀ k < V.length,
      (thirdFibreBaseProgram W K).run x + ((p * B + j) * V.length + k) < (fibreDefs id (labelsRds W K 𝔉 x)).length := by
    intro j hj k hk
    have h1 : (p * B + j + 1) * V.length ≤ (p * B + m) * V.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hidx : ∀ j k, (thirdFibreBaseProgram W K).run x + p * B * V.length + (j * V.length + k) =
      (thirdFibreBaseProgram W K).run x + ((p * B + j) * V.length + k) := by
    intro j k
    rw [Nat.add_mul]
    omega
  refine denotesAt_leafBlock nb nC (fun z => List.ofFn fun j : Fin m => lab x (p * B + j) z) ?_
    (fun j hj k hk z hz => ?_) (fun z hz => mem_sections_replicate.mpr ⟨List.length_ofFn, fun v hv => ?_⟩) hB hS hO
  · rw [Nat.add_mul] at hmul
    omega
  · rw [hidx, hrel _ (lt_of_lt_of_le (hfibLt j hj k hk) hpre),
      foldRel_uniformFibre markersP V lab queryP read W K FR x dom rest (by omega) hk z, List.getElem?_ofFn]
    simp only [hj, ↓reduceDIte, Option.some.injEq]
    exact and_iff_right hz
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hV j j.isLt z hz

end Placed

end SymPlGH.Evaluation.Odd.Record
