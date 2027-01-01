module

public import SymPlGH.Even.Direct.FuseConnElim

/-!
# The places of the slots and the joins of the nodes of a disk at the start of its fusion

Lemma 14.23 (the strands run through the owners; the fusion of a
disk starts from its nodes in the normal form).

A slot `(q, k)` reads the letter `k` of the port `q`; at a dual port the letters are counted from the far end of the
ribbon (`fuseSlotPlace`), so the places a node reads at its ports are the places of the slots of its row
(`flatMap_wordPlaces`). Two slots read the same place when they are equal or read one letter at the two ends of its
ribbon (`fuseSlotPlace_inj`).

An owner of a disk is `J₀ (f_B ⊗ f_A)` with open factors; at the start of the fusion its vacuum coupons are replaced by
the identities of their words. A vacuum coupon of one output letter joins that letter to itself only, the empty type
and a cup join only places of their targets, so the replacement keeps every strand between two places of the target
(`ReplayTable.conn_comp_factorSplit`): a strand of the owner between two of its ports is a join of its node at the start
(`ReplayTable.FoldedExtraction.nfConn_initPay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The places of the slots -/

/-- **The place a slot reads**: the letter `k` of the port `q`, counted from the far end of its ribbon at a dual
port. -/
def fuseSlotPlace (word : ℕ → Word) (a : (ℕ × Bool) × ℕ) : ℕ × ℕ :=
  if a.1.2 then (a.1.1, (word a.1.1).length - 1 - a.2) else (a.1.1, a.2)

/-- **The places a node reads at a port are the places of the slots of the port.** -/
theorem wordPlaces_eq_map (word : ℕ → Word) (q : ℕ × Bool) :
    wordPlaces word q = (fuseSlots word q).map (fuseSlotPlace word) := by
  obtain ⟨e, b⟩ := q
  cases b with
  | false => simp [wordPlaces, fuseSlots, fuseSlotPlace, Function.comp_def]
  | true =>
      refine List.ext_getElem (by simp [wordPlaces, fuseSlots]) fun k h₁ h₂ => ?_
      simp only [wordPlaces, ↓reduceIte, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range, fuseSlots, fuseSlotPlace]

/-- The word places of a row are the places of its slots. -/
theorem flatMap_wordPlaces (word : ℕ → Word) (row : List (ℕ × Bool)) :
    row.flatMap (wordPlaces word) = (fuseRowSlots word row).map (fuseSlotPlace word) := by
  rw [fuseRowSlots, List.map_flatMap]
  exact List.flatMap_congr fun q _ => wordPlaces_eq_map word q

/-- **The place a node reads at a position of its ports is the place of the slot at the position.** -/
theorem getElem?_flatMap_portPlaces (p : MacroState) (row : List (ℕ × Bool)) (j : ℕ) :
    (row.flatMap (portPlaces p))[j]? =
      ((fuseRowSlots (macroWord p.1) row)[j]?).map (fuseSlotPlace (macroWord p.1)) := by
  rw [show row.flatMap (portPlaces p) = row.flatMap (wordPlaces (macroWord p.1)) from rfl, flatMap_wordPlaces,
    List.getElem?_map]

/-- The slots of a port depend only on the length of its word. -/
theorem fuseSlots_congr {word word' : ℕ → Word} {q : ℕ × Bool} (h : (word q.1).length = (word' q.1).length) :
    fuseSlots word q = fuseSlots word' q := by
  simp [fuseSlots, h]

/-- The slots of a row depend only on the lengths of its words. -/
theorem fuseRowSlots_congr {word word' : ℕ → Word} {row : List (ℕ × Bool)}
    (h : ∀ q ∈ row, (word q.1).length = (word' q.1).length) : fuseRowSlots word row = fuseRowSlots word' row :=
  List.flatMap_congr fun q hq => fuseSlots_congr (h q hq)

/-- The place of a slot depends only on the length of its word. -/
theorem fuseSlotPlace_congr {word word' : ℕ → Word} {a : (ℕ × Bool) × ℕ}
    (h : (word a.1.1).length = (word' a.1.1).length) : fuseSlotPlace word a = fuseSlotPlace word' a := by
  simp [fuseSlotPlace, h]

/-- The place of a slot lies at the ribbon of its port. -/
theorem fuseSlotPlace_fst (word : ℕ → Word) (a : (ℕ × Bool) × ℕ) : (fuseSlotPlace word a).1 = a.1.1 := by
  unfold fuseSlotPlace
  split_ifs <;> rfl

/-- The place of a slot is below the length of its word. -/
theorem fuseSlotPlace_snd_lt {word : ℕ → Word} {a : (ℕ × Bool) × ℕ} (ha : a.2 < (word a.1.1).length) :
    (fuseSlotPlace word a).2 < (word a.1.1).length := by
  unfold fuseSlotPlace
  split_ifs <;> simp only <;> omega

/-- **Two slots reading one place** are equal or read one letter at the two ends of its ribbon. -/
theorem fuseSlotPlace_inj {word : ℕ → Word} {a b : (ℕ × Bool) × ℕ} (ha : a.2 < (word a.1.1).length)
    (hb : b.2 < (word b.1.1).length) (e : fuseSlotPlace word a = fuseSlotPlace word b) :
    a = b ∨ RibbonEdge word a.1.1 a b := by
  obtain ⟨⟨ea, ba⟩, ka⟩ := a
  obtain ⟨⟨eb, bb⟩, kb⟩ := b
  simp only at ha hb
  cases ba <;> cases bb <;>
    simp only [fuseSlotPlace, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e <;> obtain ⟨rfl, e₂⟩ := e
  · exact Or.inl (by rw [e₂])
  · exact Or.inr ⟨rfl, rfl, rfl, ha, by simp only; omega⟩
  · exact Or.inr ⟨rfl, rfl, rfl, ha, by simp only; omega⟩
  · exact Or.inl (by rw [show ka = kb by omega])

/-- **A slot reading the place `x` at a port of its ribbon.** -/
theorem exists_fuseSlotPlace {word : ℕ → Word} (q : ℕ × Bool) {x : ℕ × ℕ} (hx : x.1 = q.1)
    (hk : x.2 < (word q.1).length) : ∃ k, k < (word q.1).length ∧ fuseSlotPlace word (q, k) = x := by
  obtain ⟨e, b⟩ := q
  obtain ⟨xe, xk⟩ := x
  simp only at hx hk ⊢
  subst hx
  cases b with
  | false => exact ⟨xk, hk, by simp [fuseSlotPlace]⟩
  | true =>
      refine ⟨(word xe).length - 1 - xk, by omega, ?_⟩
      simp only [fuseSlotPlace, ↓reduceIte, Prod.mk.injEq, true_and]
      omega

/-! ## The owners of a disk at the start of the fusion -/

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A coupon of the empty source and one output letter joins its output letter only to itself.** -/
theorem eq_of_conn_vacCoupon {l x y : ℕ} (hx : ws.word x = []) (hy : (ws.word y).length = 1) {c d : Bool × ℕ}
    (h : Conn ws listOne tsrc (.coupon l x y) c d) : c = (true, 0) ∧ d = (true, 0) := by
  obtain ⟨-, hj⟩ := h
  simp only [TableJoin, hx, hy, List.length_nil, Nat.zero_add] at hj
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  rcases hj with ⟨h₁, h₂, i, hi, -, he⟩ | ⟨h₁, h₂, i, hi, -, he⟩
  · obtain rfl : i = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, Prod.mk.injEq] at he h₁ h₂
    exact ⟨by rw [h₁, show c₂ = 0 by omega], by rw [he.1, he.2]⟩
  · obtain rfl : i = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, Prod.mk.injEq] at he h₁ h₂
    exact ⟨by rw [he.1, he.2], by rw [h₁, show d₂ = 0 by omega]⟩

end Expr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {ws : WordProgram} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- **The map left in the place of an open factor keeps its strands**: a vacuum coupon of one output letter joins it to
itself only. -/
theorem eqvGen_conn_factorSplit {f : Expr} (hf : ∀ l x y, f = .coupon l x y → ws.word x = [] ∧
      (ws.word y).length = 1) {c d : Bool × ℕ} (h : Expr.Conn ws listOne tsrc f c d) :
    Relation.EqvGen (Expr.Conn ws listOne tsrc (factorSplit f).2) c d := by
  cases f with
  | coupon l x y =>
      obtain ⟨hx, hy⟩ := hf l x y rfl
      obtain ⟨rfl, rfl⟩ := Expr.eq_of_conn_vacCoupon ws listOne tsrc hx hy h
      exact Relation.EqvGen.refl _
  | identity w => exact Relation.EqvGen.rel _ _ h
  | cup w => exact Relation.EqvGen.rel _ _ h
  | cap w => exact Relation.EqvGen.rel _ _ h
  | comp f g => exact Relation.EqvGen.rel _ _ h
  | tensor f g => exact Relation.EqvGen.rel _ _ h

/-- **An open factor joins places of its target only.** -/
theorem conn_true_of_openFactor {s : Bool} {f : Expr} (hf : T.OpenFactor ws s f)
    (typed : ∀ l x y, f = .coupon l x y → ws.word x = [] ∧ (ws.word y).length = 1) {c d : Bool × ℕ}
    (h : Expr.Conn ws listOne tsrc f c d) : c.1 = true ∧ d.1 = true := by
  rcases hf with (⟨w, rfl, hw⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩
  · obtain ⟨-, hlt⟩ := h
    simp [hw] at hlt
  · obtain ⟨hx, hy⟩ := typed l x y rfl
    obtain ⟨rfl, rfl⟩ := Expr.eq_of_conn_vacCoupon ws listOne tsrc hx hy h
    exact ⟨rfl, rfl⟩
  · exact ⟨h.1, h.2.1⟩

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- A factor split keeps the target length. -/
theorem tgtLen_factorSplit (f : Expr) : Expr.tgtLen ws (factorSplit f).2 = Expr.tgtLen ws f := by
  cases f <;> rfl

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- **The open factors left in place keep the strands of their product.** -/
theorem eqvGen_conn_tensor_factorSplit {vb va : Expr} (ha : T.OpenFactor ws false va)
    (tb : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ (ws.word y).length = 1)
    (ta : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ (ws.word y).length = 1) {c d : Bool × ℕ}
    (h : Expr.Conn ws listOne tsrc (.tensor vb va) c d) :
    Relation.EqvGen (Expr.Conn ws listOne tsrc (.tensor (factorSplit vb).2 (factorSplit va).2)) c d := by
  rcases h with h | ⟨c', d', h', rfl, rfl⟩
  · exact Expr.eqvGen_tensor_left ws listOne tsrc (eqvGen_conn_factorSplit tb h)
  · obtain ⟨hc, hd⟩ := T.conn_true_of_openFactor ha ta h'
    obtain ⟨c₁, c₂⟩ := c'
    obtain ⟨d₁, d₂⟩ := d'
    simp only at hc hd
    subst hc hd
    have hr := Expr.eqvGen_tensor_right ws listOne tsrc (f := (factorSplit vb).2) (eqvGen_conn_factorSplit ta h')
    simp only [Expr.shiftPlace_true, tgtLen_factorSplit] at hr ⊢
    exact hr

open SymPlGH.Record.Direct.ReplayTable.FoldedExtraction in
/-- **An owner in the owner form with its vacuum coupons replaced by the identities of their words keeps its strands**
(Lemma 14.23, the start of the fusion). -/
theorem conn_comp_factorSplit {vb va J₀ : Expr} (ha : T.OpenFactor ws false va)
    (tb : ∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ (ws.word y).length = 1)
    (ta : ∀ l x y, va = .coupon l x y → ws.word x = [] ∧ (ws.word y).length = 1) {a b : Bool × ℕ}
    (h : Expr.Conn ws listOne tsrc (.comp (.tensor vb va) J₀) a b) :
    Expr.Conn ws listOne tsrc (.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀) a b := by
  refine eqvGen_image id (fun x y hxy => ?_) h
  rcases hxy with ⟨c, d, hc, rfl, rfl⟩ | ⟨c, d, hc, rfl, rfl⟩
  · exact Expr.eqvGen_compFirst ws listOne tsrc (T.eqvGen_conn_tensor_factorSplit ha tb ta hc)
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨c, d, hc, rfl, rfl⟩)

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {ws : WordProgram}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **A strand of an owner of a disk between two of its ports is a join of its node at the start of the fusion**
(Section 14). -/
theorem nfConn_initPay {word : ℕ → Word} (F : FuseAddrs) (pa : ℕ × Bool → ℕ) (rowAddr : ℕ → ℕ) (i : ℕ)
    {v : MacroVertex} (hv : X.FuseNode ws word v) {recipe : Expr} (hr : v.1 = .inr recipe) {j j' : ℕ}
    {a b : (ℕ × Bool) × ℕ} (hj : (fuseRowSlots word v.2)[j]? = some a) (hj' : (fuseRowSlots word v.2)[j']? = some b)
    (hc : recipe.Conn ws listOne tsrc (true, j) (true, j')) :
    NFConn ws listOne tsrc word (v.2, initPay T F pa rowAddr i v) a b := by
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, -⟩ | ⟨s, ω, r, hvr, -⟩ | ⟨vb, va, J₀, hr', -, ha, tb, ta, -⟩
  · simp only at hl hr
    rw [hl] at hr
    cases hr
  · simp only [Prod.mk.injEq] at hvr
    simp only at hr
    rw [hvr.1] at hr
    cases hr
  · simp only at hr' hr
    rw [hr'] at hr
    cases hr
    have e : initPay T F pa rowAddr i (kind, ports) =
        ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀, (factorSplit vb).1, (factorSplit va).1, 1⟩ := by
      simp only [initPay, hr']
    refine ⟨j, j', hj, hj', ?_⟩
    rw [e]
    refine Relation.EqvGen.rel _ _ (T.conn_comp_factorSplit ha (fun l x y h => ?_) (fun l x y h => ?_) hc)
    · obtain ⟨h₁, h₂⟩ := tb l x y h
      exact ⟨h₁, by rw [h₂]; rfl⟩
    · obtain ⟨h₁, h₂⟩ := ta l x y h
      exact ⟨h₁, by rw [h₂]; rfl⟩

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
