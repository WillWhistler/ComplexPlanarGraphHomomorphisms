module

public import SymPlGH.Paper.Section14WrapCrossReadWord
public import SymPlGH.Paper.Section14WrapCrossBentWord
public import SymPlGH.Paper.Section14WrapCrossLayerReads
public import SymPlGH.Paper.Section14PlusExpReaders

/-!
# The bent crossing of a whole string at labels reading the numbers of its positions (Lemma 14.51)

In the proof of Lemma 14.51 every letter of the string `w` of a crossing wrap keeps its number through the crossings
with the colour wires. At labels whose readers read, place by place, the numbers `ns` of the positions of `w`
(`LayerReads`), the read cup of `w` factors at the matched slots (`crossFac_readCup_of`), the read cap of `w` absorbs its
readers and has a right inverse (`readCap_laws_of`), and the colour passing the whole string from its left by the bent
crossing carries the readers of `w` at `ns` from its input to its output and factors (`crossXFac_crossPinvXW_reads`).

* `readsPos_of_layerReads`: the slots of a layer of readers reading given numbers;
* `crossFac_readCup_of`, `readCap_laws_of`: the read cup and the read cap of a string at labels reading its numbers;
* `crossXFac_crossPinvXW_reads`: **the bent crossing of a whole string carries its numbers and factors**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open SymPlGH SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section PinvReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The slots of a layer of readers reading given numbers**, place by place. -/
theorem readsPos_of_layerReads : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (f : ℕ → ℕ),
    LayerReads f (readsOn (S := R.signature) ls) ℓ → ∀ k < ls.length, readsPos ls ℓ k = f k
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: w, ℓ, f, h, k, hk => by
      have h' : LayerReads f (Expr.tensor (Expr.read (S := R.signature) a) (readsOn (S := R.signature) w)) ℓ := h
      obtain ⟨h0, h1⟩ := (layerReads_tensor _ _ ℓ).mp h'
      rcases k with _ | k
      · exact h0 0 1 rfl
      · exact readsPos_of_layerReads w ℓ.2.2 _ h1 k (by simpa using hk)

/-- The slot of a reader of a layer is a slot of its letter. -/
theorem readsPos_lt : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (k : ℕ) (hk : k < ls.length),
    readsPos ls ℓ k < R.readerCount ls[k]
  | _ :: _, ℓ, 0, _ => ℓ.2.1.2.isLt
  | _ :: w, ℓ, k + 1, hk => readsPos_lt w ℓ.2.2 k (by simpa using hk)

variable (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

set_option maxHeartbeats 2000000 in
/-- **The read cup of a string factors at the matched slots of labels reading its numbers** (Lemma 14.51): for an
expression equal with its words to the read cup of `w`, at consistent labels whose readers read, place by place, the
numbers of the matched slots `bandCupPos`, the readers of its output at those slots factor through it. -/
theorem crossFac_readCup_of (w : Word) (cups : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCup R b))
    (hcup : ∀ a ∈ w, ∀ (n : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (letterCupOf lo hd a)),
      R.ConsistentNode laws (letterCupOf lo hd a) ℓ →
      CrossFac (R.selAtO laws [lo a, lo (dualLetter a)] (optPos [some n, some n]))
        (R.unitOf laws (letterCupOf lo hd a) ℓ))
    {V : List (Fin R.letters)} (rc : OExpr R.signature [] V)
    (hrc : (⟨_, _, rc⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCup lo (letterCupOf lo hd) w⟩)
    (ns f : ℕ → ℕ) (hf : ∀ k < 2 * w.length, bandCupPos w.length ns k = some (f k))
    (ℓ : Expr.Labels R.Perms R.readerCount rc) (hc : R.ConsistentNode laws rc ℓ) (hr : LayerReads f rc ℓ) :
    CrossFac (R.selAtO laws V (bandCupPos w.length ns)) (R.unitOf laws rc ℓ) := by
  classical
  have hV : V = (w ++ WordNode.dualWord w).map lo := congrArg (fun s => s.2.1) hrc
  subst hV
  cases hrc
  set W := (w ++ WordNode.dualWord w).map lo with hW
  have hWl : W.length = 2 * w.length := by
    rw [hW, List.length_map, List.length_append, Record.Direct.length_dualWord]; omega
  have hc' : R.ConsistentNode laws (Expr.comp (wordCup lo (letterCupOf lo hd) w) (readsOn (S := R.signature) W)) ℓ :=
    hc
  have hr' : LayerReads f (Expr.comp (wordCup lo (letterCupOf lo hd) w) (readsOn (S := R.signature) W)) ℓ := hr
  have hr2 := ((layerReads_comp _ _ ℓ).mp hr').2
  rw [Section14Composite.readSlots_wordCup_lc lo hd w, List.length_nil] at hr2
  have hpos := readsPos_of_layerReads W ℓ.2.2 _ hr2
  obtain ⟨Z, hZ⟩ := crossFac_wordCup laws lo (letterCupOf lo hd) (forced_wordCup lo hd cups) w hcup ns ℓ.2.1 hc'.1
  have hS : R.selAt laws W (readsPos W ℓ.2.2) = R.selAtO laws W (bandCupPos w.length ns) := by
    rw [R.selAt_eq_selAtO laws]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rw [hWl] at hk
    rw [hf k hk, hpos k (by rw [hWl]; exact hk)]
    simp
  change CrossFac _ (R.unitOf laws (Expr.comp (wordCup lo (letterCupOf lo hd) w) (readsOn (S := R.signature) W)) ℓ)
  rw [R.unitOf_comp laws _ _ ℓ hc', unitOf_readsOn laws W ℓ.2.2 hc'.2.1, hS]
  refine ⟨Z, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.selAtO laws W _), R.selAtO_idem laws, hZ]

set_option maxHeartbeats 2000000 in
/-- **The read cap of a string at labels reading its numbers** (Lemma 14.51): for an expression equal with its words to
the read cap of `w`, at consistent labels whose readers read, place by place, the numbers of the matched slots `capPos`,
its top label is `1`, it absorbs the readers of its input at those slots, and it has a right inverse. -/
theorem readCap_laws_of (w : Word) (caps : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCap R b))
    (hcap : ∀ a ∈ w, ∀ (n : ℕ), n < R.readerCount (lo (dualLetter a)) → n < R.readerCount (lo a) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (letterCapOf lo hd a)), R.ConsistentNode laws (letterCapOf lo hd a) ℓ →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo (dualLetter a), lo a]) (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (letterCapOf lo hd a) ℓ * R.selAtO laws [lo (dualLetter a), lo a] (optPos [some n, some n]) *
          W = 1)
    {V : List (Fin R.letters)} (rk : OExpr R.signature V [])
    (hrk : (⟨_, _, rk⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCap lo (letterCapOf lo hd) w⟩)
    (ns f : ℕ → ℕ) (hf : ∀ k < 2 * w.length, capPos w.length ns k = some (f k))
    (ℓ : Expr.Labels R.Perms R.readerCount rk) (hc : R.ConsistentNode laws rk ℓ) (hr : LayerReads f rk ℓ) :
    R.topLabel rk ℓ = 1 ∧ R.unitOf laws rk ℓ * R.selAtO laws V (capPos w.length ns) = R.unitOf laws rk ℓ ∧
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws rk ℓ * W = 1 := by
  classical
  have hV : V = (WordNode.dualWord w ++ w).map lo := congrArg Sigma.fst hrk
  subst hV
  cases hrk
  set W := (WordNode.dualWord w ++ w).map lo with hW
  have hWl : W.length = 2 * w.length := by
    rw [hW, List.length_map, List.length_append, Record.Direct.length_dualWord]; omega
  have hc' : R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) W) (wordCap lo (letterCapOf lo hd) w)) ℓ :=
    hc
  have hr' : LayerReads f (Expr.comp (readsOn (S := R.signature) W) (wordCap lo (letterCapOf lo hd) w)) ℓ := hr
  have hpos := readsPos_of_layerReads W ℓ.2.1 _ ((layerReads_comp _ _ ℓ).mp hr').1
  have hS : R.selAt laws W (readsPos W ℓ.2.1) = R.selAtO laws W (capPos w.length ns) := by
    rw [R.selAt_eq_selAtO laws]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rw [hWl] at hk
    rw [hf k hk, hpos k (by rw [hWl]; exact hk)]
  have hFc : ∀ a : Letter, Forced R laws (letterCapOf lo hd a) := fun a => by
    unfold letterCapOf
    rw [forced_castTarget, forced_castSource]
    exact caps (lo a)
  have hU : R.unitOf laws (readCap lo (letterCapOf lo hd) w) ℓ =
      R.unitOf laws (wordCap lo (letterCapOf lo hd) w) ℓ.2.2 * R.selAtO laws W (capPos w.length ns) := by
    change R.unitOf laws (Expr.comp (readsOn (S := R.signature) W) (wordCap lo (letterCapOf lo hd) w)) ℓ = _
    rw [R.unitOf_comp laws _ _ ℓ hc', unitOf_readsOn laws W ℓ.2.1 hc'.1, hS]
  have hb : ∀ k (hk : k < w.length), ns k < R.readerCount (lo (dualLetter w[k])) ∧ ns k < R.readerCount (lo w[k]) := by
    intro k hk
    have e1 := hf (w.length + k) (by omega)
    have e2 := hf (w.length - 1 - k) (by omega)
    simp only [capPos, show ¬ (w.length + k < w.length) by omega, show w.length - 1 - k < w.length by omega,
      ite_true, ite_false, Nat.add_sub_cancel_left, show w.length - 1 - (w.length - 1 - k) = k by omega,
      Option.some.injEq] at e1 e2
    have l1 := readsPos_lt W ℓ.2.1 (w.length + k) (by omega)
    have l2 := readsPos_lt W ℓ.2.1 (w.length - 1 - k) (by omega)
    rw [hpos _ (by omega), ← e1] at l1
    rw [hpos _ (by omega), ← e2] at l2
    have g1 : W[w.length + k]'(by omega) = lo w[k] := by
      simp only [hW, List.getElem_map]
      rw [List.getElem_append_right (by simp [Record.Direct.length_dualWord])]
      simp [Record.Direct.length_dualWord]
    have g2 : W[w.length - 1 - k]'(by omega) = lo (dualLetter w[k]) := by
      simp only [hW, List.getElem_map]
      rw [List.getElem_append_left (by simp [Record.Direct.length_dualWord]; omega)]
      have e3 : w.length - 1 - (w.length - 1 - k) = k := by omega
      simp [WordNode.dualWord, List.getElem_map, List.getElem_reverse, e3, dualLetter]
    rw [g1] at l1
    rw [g2] at l2
    exact ⟨l2, l1⟩
  obtain ⟨W₀, hW₀⟩ := rightInv_wordCap laws lo (letterCapOf lo hd) hFc w hcap ns hb ℓ.2.2 hc'.2.1
  refine ⟨forcedR_topLabel (R := R) (laws := laws) _
    (show ForcedR R laws (Expr.comp (readsOn (S := R.signature) W) (wordCap lo (letterCapOf lo hd) w)) from
      Or.inr (Or.inr ⟨isReadLayer_readsOn _, forced_wordCap lo hd caps w⟩)) ℓ hc, ?_, ?_⟩
  · rw [hU, Matrix.mul_assoc, R.selAtO_idem laws]
  · refine ⟨R.selAtO laws W (capPos w.length ns) * W₀, ?_⟩
    rw [hU, Matrix.mul_assoc, ← Matrix.mul_assoc (R.selAtO laws W _) (R.selAtO laws W _), R.selAtO_idem laws,
      ← Matrix.mul_assoc, hW₀]

/-- The numbers read by the read cup of the crossings: the string, then its dual in reverse order. -/
theorem crossReadsPat_cup (m : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < 2 * m) :
    bandCupPos m ns k = some (crossReadsPat m ns k) := by
  have h : k % (4 * m) = k := Nat.mod_eq_of_lt (by omega)
  unfold bandCupPos crossReadsPat
  rw [h]
  by_cases h1 : k < m
  · simp [h1]
  · simp [h1, show k < 2 * m by omega]

/-- The numbers read by the read cap of the crossings: the dual of the string in reverse order, then the string. -/
theorem crossReadsPat_cap (m : ℕ) (ns : ℕ → ℕ) (k : ℕ) (hk : k < 2 * m) :
    capPos m ns k = some (crossReadsPat m ns (k + 2 * m)) := by
  have h : (k + 2 * m) % (4 * m) = k + 2 * m := Nat.mod_eq_of_lt (by omega)
  unfold capPos crossReadsPat
  rw [h]
  by_cases h1 : k < m
  · simp only [h1, ite_true, show ¬ (k + 2 * m < m) by omega, show ¬ (k + 2 * m < 2 * m) by omega,
      show k + 2 * m < 3 * m by omega, ite_false, Option.some.injEq]
    exact congrArg ns (by omega)
  · simp only [h1, ite_false, show ¬ (k + 2 * m < m) by omega, show ¬ (k + 2 * m < 2 * m) by omega,
      show ¬ (k + 2 * m < 3 * m) by omega, Option.some.injEq]
    exact congrArg ns (by omega)

set_option maxHeartbeats 8000000 in
/-- **The bent crossing of a whole string carries its numbers and factors** (Lemma 14.51): for the bent crossing of
expressions equal with their words to the read cup and the read cap of `w` and of a crossing `E` without readers (of
top label `1`, carrying the readers of the dual string at its numbers past the colour, with a right inverse), at
consistent labels whose readers read the numbers `ns` of the positions of `w` (`crossReadsPat`), the bent crossing
carries the readers of the string at `ns` from its input to its output and these readers factor through it. -/
theorem crossXFac_crossPinvXW_reads (w : Word) (cups : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCup R b))
    (caps : ∀ b, R.NaturalCoupon laws (SymPlGH.Record.Direct.datumCap R b))
    (hcup : ∀ a ∈ w, ∀ (n : ℕ) (ℓ : Expr.Labels R.Perms R.readerCount (letterCupOf lo hd a)),
      R.ConsistentNode laws (letterCupOf lo hd a) ℓ →
      CrossFac (R.selAtO laws [lo a, lo (dualLetter a)] (optPos [some n, some n]))
        (R.unitOf laws (letterCupOf lo hd a) ℓ))
    (hcap : ∀ a ∈ w, ∀ (n : ℕ), n < R.readerCount (lo (dualLetter a)) → n < R.readerCount (lo a) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (letterCapOf lo hd a)), R.ConsistentNode laws (letterCapOf lo hd a) ℓ →
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [lo (dualLetter a), lo a]) (R.Reg × WordIdx R.letterDim []) L.K,
        R.unitOf laws (letterCapOf lo hd a) ℓ * R.selAtO laws [lo (dualLetter a), lo a] (optPos [some n, some n]) *
          W = 1)
    {Y Yd : List (Fin R.letters)} {c c₁ : Fin R.letters} (rc : OExpr R.signature [] (Y ++ Yd))
    (E : OExpr R.signature (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr R.signature (Yd ++ Y) [])
    (hrc : (⟨_, _, rc⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCup lo (letterCupOf lo hd) w⟩)
    (hrk : (⟨_, _, rk⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, readCap lo (letterCapOf lo hd) w⟩)
    (hYl : Y.length = w.length) (hYdl : Yd.length = w.length) (hEs : readSlots E = []) (ns : ℕ → ℕ)
    (hE : ∀ ℓE, R.ConsistentNode laws E ℓE → R.topLabel E ℓE = 1 ∧
      R.unitOf laws E ℓE * R.selAtO laws (Yd ++ [c])
          (R.appendPosO Yd (fun k => some (ns (w.length - 1 - k))) (fun _ => none)) =
        R.selAtO laws ([c₁] ++ Yd) (R.appendPosO [c₁] (fun _ => none) (fun k => some (ns (w.length - 1 - k)))) *
          R.unitOf laws E ℓE ∧
      ∃ (W : Matrix (R.Reg × WordIdx R.letterDim (Yd ++ [c])) (R.Reg × WordIdx R.letterDim ([c₁] ++ Yd)) L.K),
        R.unitOf laws E ℓE * W = 1)
    (ℓ : Expr.Labels R.Perms R.readerCount (crossPinvXW rc E rk)) (hc : R.ConsistentNode laws (crossPinvXW rc E rk) ℓ)
    (hr : LayerReads (crossReadsPat w.length ns) (crossPinvXW rc E rk) ℓ) :
    CrossXFac laws (R.appendPosO [] (fun _ => none) (R.appendPosO [c] (fun _ => none) (fun k => some (ns k))))
      (R.appendPosO Y (fun k => some (ns k)) (R.appendPosO [c₁] (fun _ => none) (fun _ => none)))
      (crossPinvXW rc E rk) ℓ := by
  classical
  set p : ℕ → Option ℕ := fun k => some (ns k) with hp
  set q : ℕ → Option ℕ := fun k => some (ns (w.length - 1 - k)) with hq
  have hsl : (readSlots rc).length = 2 * w.length :=
    transfer_sigma (fun _ _ e => (readSlots e).length = 2 * w.length) hrc.symm (by
      rw [Section14Composite.readSlots_readCup_lc lo hd w, List.length_map, List.length_range])
  unfold crossPinvXW at ℓ hc hr ⊢
  obtain ⟨hrA, hrB⟩ := (layerReads_comp _ _ ℓ).mp hr
  have hrc' := ((layerReads_tensor _ _ ℓ.2.1).mp hrA).1
  have hlA : (readSlots (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y)))).length = 2 * w.length := by
    simp [readSlots, hsl]
  rw [hlA] at hrB
  have hF0 := crossFac_readCup_of laws lo hd w cups hcup rc hrc ns _ (crossReadsPat_cup w.length ns) ℓ.2.1.2.1
    hc.1.1 hrc'
  have hF : CrossFac (R.selAtO laws (Y ++ Yd) (R.appendPosO Y p q)) (R.unitOf laws rc ℓ.2.1.2.1) := by
    rw [R.selAtO_congr laws (Y ++ Yd) (R.appendPosO Y p q) (bandCupPos w.length ns) (fun k hk => by
      simp only [List.length_append, hYl, hYdl] at hk
      unfold RecordDatum.appendPosO bandCupPos
      rw [hYl]
      by_cases h1 : k < w.length
      · simp [h1, hp]
      · simp only [h1, ite_false, hq, show k < w.length * 2 ∨ True from Or.inr trivial]
        simp only [show ¬ k < w.length from h1, ite_false, Option.some.injEq]
        exact congrArg ns (by omega))]
    exact hF0
  refine crossXFac_comp_castSource (m' := R.appendPosO Y p (R.appendPosO (Yd ++ [c])
    (R.appendPosO Yd q (fun _ => none)) p)) _ hc (crossXFac_bentW1 laws rc ℓ.2.1 hc.1 p q hF) ?_ ?_
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    unfold RecordDatum.appendPosO
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓg hg hcg
  have hrg := (layerReads_castSource _ _ ℓ.2.2 ℓg hg.symm).mp hrB
  obtain ⟨hrg1, hrg2⟩ := (layerReads_comp _ _ ℓg).mp hrg
  have hlB : (readSlots (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y)))).length = 0 := by
    simp [readSlots, hEs]
  rw [hlB] at hrg2
  obtain ⟨hE1, hE2, hE3⟩ := hE _ hcg.1.2.1.1
  refine crossXFac_comp_castSource (m' := R.appendPosO Y p (R.appendPosO [c₁] (fun _ => none) (R.appendPosO Yd q p)))
    _ hcg (crossXFac_bentW2 laws E ℓg.2.1 hcg.1 p q hE1 hE2 hE3) ?_ ?_
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    unfold RecordDatum.appendPosO
    simp only [List.length_append, List.length_singleton]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  intro ℓk hk hck
  have hrk0 := (layerReads_castSource _ _ ℓg.2.2 ℓk hk.symm).mp hrg2
  have hrk1 := ((layerReads_tensor _ _ ℓk).mp hrk0).2
  have hrk2 := ((layerReads_tensor _ _ ℓk.2.2).mp hrk1).2
  have hK := readCap_laws_of laws lo hd w caps hcap rk hrk ns _ (fun k hk => by
    simp only [readSlots, List.length_nil, Nat.add_zero]
    exact crossReadsPat_cap w.length ns k hk) ℓk.2.2.2.2 hck.2.1.2.1 hrk2
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have hcapS : R.selAtO laws (Yd ++ Y) (R.appendPosO Yd q p) = R.selAtO laws (Yd ++ Y) (capPos w.length ns) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    simp only [List.length_append, hYl, hYdl] at hk
    unfold RecordDatum.appendPosO capPos
    simp only [hYdl]
    split_ifs <;> rfl
  exact crossXFac_bentW3 laws rk ℓk hck p q hK1 (by rw [hcapS]; exact hK2) hK3

end PinvReads

end SymPlGH.Paper.StepsDiscs
