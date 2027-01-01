module

public import SymPlGH.Evaluation.Odd.Record.BlockTablesExist

/-!
# One finite table of block indices for every word of pieces

Theorem 15.20 and Lemma 15.24.

The coded key of a tree vertex (`blockKeyX`) or of a cap (`capKey`) on a word of pieces lists its
coupon, its six label codes and the coded piece and twist at each output (input); it determines the
block index read at the coupon, the labels and the keys, whatever the word of pieces
(`blockIndex_of_key_eq_words`, `capBlockIndex_of_key_eq_words`). So one table serves every word of
pieces (`exists_blockTableX_words`, `exists_capBlockTable_words`): the program of the product pair is
one program for all inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

variable (F : FoldTables) (T : CapFold.TwTables) {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G]
  {d : ℕ} (code : G ↪ Fin d)
  (hout : ∀ k : Fin S.coupons, F.outLetters k.val = (S.output k).map Fin.val)
  (hmul : ∀ x y : G, T.mulNat (code x).val (code y).val = (code (x * y)).val)
  (hone : T.one = (code 1).val)

include hout hmul hone in
/-- **The coded key determines the block index on any two words of pieces.** -/
theorem blockIndex_of_key_eq_words {m : ℕ}
    (blockTree : (k : Fin S.coupons) → (Fin 6 → G) → (Fin (S.output k).length → Option (Fin p × G)) → Fin m)
    (U U' : List (Fin p)) (v v' : TreeVertex S G)
    (h : blockKeyX F T (code 1).val (U'.map Fin.val) (codeX code v') =
      blockKeyX F T (code 1).val (U.map Fin.val) (codeX code v)) :
    blockTree v'.coupon (vertexLabelSix v'.labels) (fun j => treeOutputKeys U' v' j) =
      blockTree v.coupon (vertexLabelSix v.labels) (fun j => treeOutputKeys U v j) := by
  simp only [blockKeyX, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hk : v'.coupon = v.coupon := Fin.ext (by simpa [codeX, codeV] using h1)
  have hsix := six_eq code v.labels v'.labels (by simpa [codeX, codeV] using h2)
  rw [hsix]
  refine table_congr blockTree hk _ (fun j => treeOutputKeys U v j) (fun j => treeOutputKeys U' v' j) ?_
  intro j hj
  have hl : j < (F.outLetters (codeX code v).1.1).length := by simp [codeX, codeV, hout, hj]
  have hA : (F.outLetters (codeX code v').1.1).length = (F.outLetters (codeX code v).1.1).length := by
    simp [codeX, codeV, hk]
  rw [hA] at h3
  have := List.map_inj_left.mp h3 j (List.mem_range.mpr hl)
  rw [outKey_codeX T code hmul hone U' v' j, outKey_codeX T code hmul hone U v j] at this
  refine Option.map_injective ?_ this
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (Fin.val_injective hab.1) (code.injective (Fin.val_injective hab.2))

include hout hmul hone in
/-- **One finite table reads the block indices of tree vertices on every word of pieces**
(Section 15). -/
theorem exists_blockTableX_words {m : ℕ}
    (blockTree : (k : Fin S.coupons) → (Fin 6 → G) → (Fin (S.output k).length → Option (Fin p × G)) → Fin m) :
    ∃ (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ),
      ∀ U : List (Fin p), BlockTableX F T code
        (fun v => blockTree v.coupon (vertexLabelSix v.labels) fun j => treeOutputKeys U v j)
        keys val (code 1).val U := by
  classical
  refine ⟨keyUniverse (fun k => (F.outLetters k).length) S.coupons p d, fun key =>
    if h : ∃ (U : List (Fin p)) (v : TreeVertex S G),
        blockKeyX F T (code 1).val (U.map Fin.val) (codeX code v) = key then
      (blockTree h.choose_spec.choose.coupon (vertexLabelSix h.choose_spec.choose.labels)
        fun j => treeOutputKeys h.choose h.choose_spec.choose j).val
    else 0, ?_⟩
  intro U v
  unfold lookupX
  have hex : ∃ (U' : List (Fin p)) (v' : TreeVertex S G),
      blockKeyX F T (code 1).val (U'.map Fin.val) (codeX code v') =
        blockKeyX F T (code 1).val (U.map Fin.val) (codeX code v) := ⟨U, v, rfl⟩
  simp only [blockKeyX_mem F T code hmul hone U v, ↓reduceIte, hex, ↓reduceDIte]
  exact congrArg Fin.val (blockIndex_of_key_eq_words F T code hout hmul hone blockTree U _ v _
    (Exists.choose_spec (Exists.choose_spec (of_eq_true (eq_true hex)))))

end TreeFold

namespace CapFold

open TreeFold (lookupX keyUniverse six_eq table_congr)

variable (T : TwTables) {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G]
  {d : ℕ} (code : G ↪ Fin d)
  (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)

include hin in
/-- **The coded key determines the block index of a cap on any two words of pieces.** -/
theorem capBlockIndex_of_key_eq_words {m : ℕ}
    (blockCap : (k : Fin S.coupons) → (Fin 6 → G) → (Fin (S.input k).length → Option (Fin p × G)) → Fin m)
    (U U' : List (Fin p)) (x x' : CapVertex S G × List G)
    (h : capKey T (code 1).val (U'.map Fin.val) (codeTw code x') =
      capKey T (code 1).val (U.map Fin.val) (codeTw code x)) :
    blockCap x'.1.coupon (vertexLabelSix x'.1.labels) (fun j => capInputKeys U' x' j) =
      blockCap x.1.coupon (vertexLabelSix x.1.labels) (fun j => capInputKeys U x j) := by
  simp only [capKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hk : x'.1.coupon = x.1.coupon := Fin.ext (by simpa [codeTw] using h1)
  have hsix := six_eq code x.1.labels x'.1.labels (by simpa [codeTw] using h2)
  rw [hsix]
  refine table_congr blockCap hk _ (fun j => capInputKeys U x j) (fun j => capInputKeys U' x' j) ?_
  intro j hj
  have hl : j < (T.inLetters (codeTw code x).1).length := by simp [codeTw, hin, hj]
  have hA : (T.inLetters (codeTw code x').1).length = (T.inLetters (codeTw code x).1).length := by
    simp [codeTw, hk]
  rw [hA] at h3
  have := List.map_inj_left.mp h3 j (List.mem_range.mpr hl)
  rw [capOutKey_codeTw code U' x' j, capOutKey_codeTw code U x j] at this
  refine Option.map_injective ?_ this
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (Fin.val_injective hab.1) (code.injective (Fin.val_injective hab.2))

include hin in
/-- **One finite table reads the block indices of caps on every word of pieces** (Section 15). -/
theorem exists_capBlockTable_words {m : ℕ}
    (blockCap : (k : Fin S.coupons) → (Fin 6 → G) → (Fin (S.input k).length → Option (Fin p × G)) → Fin m) :
    ∃ (keys : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (val : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ),
      ∀ U : List (Fin p), CapBlockTable T code
        (fun x => blockCap x.1.coupon (vertexLabelSix x.1.labels) fun j => capInputKeys U x j)
        keys val (code 1).val U := by
  classical
  refine ⟨keyUniverse (fun k => (T.inLetters k).length) S.coupons p d, fun key =>
    if h : ∃ (U : List (Fin p)) (x : CapVertex S G × List G),
        capKey T (code 1).val (U.map Fin.val) (codeTw code x) = key then
      (blockCap h.choose_spec.choose.1.coupon (vertexLabelSix h.choose_spec.choose.1.labels)
        fun j => capInputKeys h.choose h.choose_spec.choose j).val
    else 0, ?_⟩
  intro U x
  unfold lookupX
  have hex : ∃ (U' : List (Fin p)) (x' : CapVertex S G × List G),
      capKey T (code 1).val (U'.map Fin.val) (codeTw code x') =
        capKey T (code 1).val (U.map Fin.val) (codeTw code x) := ⟨U, x, rfl⟩
  simp only [capKey_mem T code U x, ↓reduceIte, hex, ↓reduceDIte]
  exact congrArg Fin.val (capBlockIndex_of_key_eq_words T code hin blockCap U _ x _
    (Exists.choose_spec (Exists.choose_spec (of_eq_true (eq_true hex)))))

end CapFold

end SymPlGH.Evaluation.Odd.Record
