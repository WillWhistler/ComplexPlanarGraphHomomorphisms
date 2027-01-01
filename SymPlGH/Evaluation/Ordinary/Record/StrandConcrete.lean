module

public import SymPlGH.Evaluation.Ordinary.Record.StrandSymbolic
public import SymPlGH.Algorithm.ListEdit

/-!
# Symbolic arc states as lists

Lemma 17.27: the symbolic arc state is stored as finite lists, one entry per slot
(arc identifier and linear coefficient) and one per arc (word and parity shift), with the list of
closed curves and the constant. The partner of a slot is not stored: it is the other slot with
the same arc identifier (`partnerOf`).

* `CState`, `CState.view`: the list state and the symbolic state it stores.
* `SymState.Agree`, `agree_advance`: two symbolic states with the same data on the current slots
  and arcs have steps with the same data.
* `partnerOf_eq`: under well-formedness the stored partner is the partner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
variable {m : ℕ} (T : Fin m → Matrix (Fin d) (Fin d) K)

/-- The list state: slots (arc identifier, linear coefficient), arcs (word, shift), closed curves
(word, sign bit), constant. -/
abbrev CState (m : ℕ) :=
  List (ℕ × ZMod 2) × List (List (Letter m) × ZMod 2) × List (List (Letter m) × ZMod 2) × ZMod 2

/-- The other slot with the same arc identifier (the slot itself if there is none). -/
def partnerOf (slots : List (ℕ × ZMod 2)) (j : ℕ) : ℕ :=
  SymPlGH.Algorithm.ListEdit.firstOtherIndex (slots.map Prod.fst) j

/-- The keys of the slots, read at `k`. -/
theorem keys_getD (slots : List (ℕ × ZMod 2)) (k : ℕ) :
    (slots.map Prod.fst).getD k 0 = (slots.getD k (0, 0)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases slots[k]? <;> rfl

namespace CState

/-- The symbolic state stored by a list state. -/
def view (c : CState m) : SymState m where
  len := c.1.length
  ids j := (c.1.getD j (0, 0)).1
  partner := partnerOf c.1
  lin j := (c.1.getD j (0, 0)).2
  mat a := (c.2.1.getD a ([], 0)).1
  shift a := (c.2.1.getD a ([], 0)).2
  curves := c.2.2.1
  const := c.2.2.2
  fresh := c.2.1.length

end CState

namespace SymState

/-- Two symbolic states agree: the same numbers of slots and arcs, curves and constant, and the
same data on the current slots and arcs. -/
structure Agree (τ₁ τ₂ : SymState m) : Prop where
  len : τ₁.len = τ₂.len
  fresh : τ₁.fresh = τ₂.fresh
  curves : τ₁.curves = τ₂.curves
  const : τ₁.const = τ₂.const
  ids : ∀ j < τ₂.len, τ₁.ids j = τ₂.ids j
  lin : ∀ j < τ₂.len, τ₁.lin j = τ₂.lin j
  mat : ∀ j < τ₂.len, τ₁.mat (τ₂.ids j) = τ₂.mat (τ₂.ids j)
  shift : ∀ j < τ₂.len, τ₁.shift (τ₂.ids j) = τ₂.shift (τ₂.ids j)

/-- Agreement of symbolic states is transitive. -/
theorem Agree.trans {τ₁ τ₂ τ₃ : SymState m} (h₁ : Agree τ₁ τ₂) (h₂ : Agree τ₂ τ₃) : Agree τ₁ τ₃ :=
  ⟨h₁.len.trans h₂.len, h₁.fresh.trans h₂.fresh, h₁.curves.trans h₂.curves, h₁.const.trans h₂.const,
    fun j hj => (h₁.ids j (h₂.len ▸ hj)).trans (h₂.ids j hj),
    fun j hj => (h₁.lin j (h₂.len ▸ hj)).trans (h₂.lin j hj),
    fun j hj => by
      have e := h₂.ids j hj
      rw [← e]; exact (h₁.mat j (h₂.len ▸ hj)).trans (by rw [e]; exact h₂.mat j hj),
    fun j hj => by
      have e := h₂.ids j hj
      rw [← e]; exact (h₁.shift j (h₂.len ▸ hj)).trans (by rw [e]; exact h₂.shift j hj)⟩

end SymState

/-! ## Agreeing states have agreeing steps -/

namespace SymState

/-- The slots of a symbolic move exist. -/
def InRangeMove (τ : SymState m) : SMove m × ZMod 2 → Prop
  | (.cross i, _) => i + 1 < τ.len
  | (.mat i _, _) => i < τ.len
  | (.cup i _, _) => i ≤ τ.len
  | (.cap i _, _) => i + 1 < τ.len

variable {τ₁ τ₂ : SymState m} (h : Agree τ₁ τ₂) (hp : ∀ j < τ₂.len, τ₁.partner j = τ₂.partner j)
  (hwf : (τ₂.skel (d := d)).WF)
include h

/-- Agreeing symbolic states agree after crossing two non-partner legs. -/
theorem agree_crossNe {i : ℕ} (hi : i + 1 < τ₂.len) : Agree (τ₁.crossNe i) (τ₂.crossNe i) :=
  ⟨h.len, h.fresh, h.curves, h.const,
    fun _ hj => h.ids _ (ArcState.swap_lt_len hi hj), fun _ hj => h.lin _ (ArcState.swap_lt_len hi hj),
    fun _ hj => h.mat _ (ArcState.swap_lt_len hi hj), fun _ hj => h.shift _ (ArcState.swap_lt_len hi hj)⟩

include hwf in
/-- Agreeing symbolic states agree after crossing two partner legs. -/
theorem agree_crossSame {i : ℕ} (hi : i + 1 < τ₂.len) : Agree (τ₁.crossSame i) (τ₂.crossSame i) := by
  have hI := h.ids i (by omega)
  refine ⟨h.len, h.fresh, h.curves, h.const, h.ids, fun j hj => ?_, fun j hj => ?_, h.shift⟩
  · simp only [crossSame, hI, h.shift i (by omega), h.lin _ (ArcState.swap_lt_len hi hj)]
  · simp only [crossSame, hI, h.mat j hj]

include hp hwf in
/-- Agreeing symbolic states agree after a matrix move. -/
theorem agree_matState {i : ℕ} (hi : i < τ₂.len) (a : Fin m) (sA : ZMod 2) :
    Agree (τ₁.matState (d := d) i a sA) (τ₂.matState (d := d) i a sA) := by
  have hI := h.ids i hi
  refine ⟨h.len, h.fresh, h.curves, ?_, h.ids, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [matState, h.const, h.lin i hi]
  · simp only [matState, skel, ArcState.pairCoef, hI, h.ids j hj, h.lin j hj, h.lin i hi]
    rfl
  · simp only [matState, hI, hp i hi, h.mat i hi]
    by_cases hb' : τ₂.ids j = τ₂.ids i
    · simp only [hb', Function.update_self]
    · simp only [Function.update_of_ne hb', h.mat j hj]
  · simp only [matState, hI, h.shift i hi]
    by_cases hb' : τ₂.ids j = τ₂.ids i
    · simp only [hb', Function.update_self]
    · simp only [Function.update_of_ne hb', h.shift j hj]

/-- Agreeing symbolic states agree after a cup. -/
theorem agree_cupState {i : ℕ} (hi : i ≤ τ₂.len) (a : Fin m) (sA : ZMod 2) :
    Agree (τ₁.cupState i a sA) (τ₂.cupState i a sA) := by
  refine ⟨by simp [cupState, h.len], by simp [cupState, h.fresh], h.curves, h.const,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [cupState] at hj ⊢
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte, h.ids j (by omega)]
    · by_cases h2 : j = i ∨ j = i + 1
      · simp only [h1, h2, ↓reduceIte, h.fresh]
      · simp only [h1, h2, ↓reduceIte, h.ids (j - 2) (by omega)]
  · simp only [cupState] at hj ⊢
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte, h.lin j (by omega)]
    · by_cases h2 : j = i ∨ j = i + 1
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, h.lin (j - 2) (by omega)]
  · simp only [cupState] at hj ⊢
    rw [h.fresh]
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte]
      by_cases hb' : τ₂.ids j = τ₂.fresh
      · simp only [hb', Function.update_self]
      · simp only [Function.update_of_ne hb', h.mat j (by omega)]
    · by_cases h2 : j = i ∨ j = i + 1
      · simp only [h1, h2, ↓reduceIte, Function.update_self]
      · simp only [h1, h2, ↓reduceIte]
        by_cases hb' : τ₂.ids (j - 2) = τ₂.fresh
        · simp only [hb', Function.update_self]
        · simp only [Function.update_of_ne hb', h.mat (j - 2) (by omega)]
  · simp only [cupState] at hj ⊢
    rw [h.fresh]
    by_cases h1 : j < i
    · simp only [h1, ↓reduceIte]
      by_cases hb' : τ₂.ids j = τ₂.fresh
      · simp only [hb', Function.update_self]
      · simp only [Function.update_of_ne hb', h.shift j (by omega)]
    · by_cases h2 : j = i ∨ j = i + 1
      · simp only [h1, h2, ↓reduceIte, Function.update_self]
      · simp only [h1, h2, ↓reduceIte]
        by_cases hb' : τ₂.ids (j - 2) = τ₂.fresh
        · simp only [hb', Function.update_self]
        · simp only [Function.update_of_ne hb', h.shift (j - 2) (by omega)]

include hwf in
/-- Agreeing symbolic states agree after closing a cap. -/
theorem agree_capClose {i : ℕ} (hi : i + 1 < τ₂.len) (a : Fin m) :
    Agree (τ₁.capClose i a) (τ₂.capClose i a) := by
  have hI := h.ids i (by omega)
  have hins : ∀ k < τ₂.len - 2, ins2 i k < τ₂.len := fun k hk => by
    have := ArcState.ins2_lt_len (i := i) hk; omega
  refine ⟨by simp [capClose, h.len], h.fresh, ?_, h.const, fun k hk => ?_, fun k hk => ?_,
    fun k hk => h.mat _ (hins k hk), fun k hk => h.shift _ (hins k hk)⟩
  · simp only [capClose, closeWord, h.curves, hI, h.mat i (by omega), h.lin i (by omega),
      h.lin (i + 1) hi, h.shift i (by omega)]
  · exact h.ids _ (hins k hk)
  · simp only [capClose, edgeCoef, hI, h.shift i (by omega), h.lin _ (hins k hk), h.ids _ (hins k hk)]

include hp hwf in
/-- Agreeing symbolic states agree after merging by a cap. -/
theorem agree_capMerge {i : ℕ} (hi : i + 1 < τ₂.len) (hnp : τ₂.partner i ≠ i + 1) (a : Fin m)
    (sA : ZMod 2) : Agree (τ₁.capMerge (d := d) i a sA) (τ₂.capMerge (d := d) i a sA) := by
  have hi0 : i < (τ₂.skel (d := d)).len := show i < τ₂.len by omega
  have hi1 : i + 1 < (τ₂.skel (d := d)).len := hi
  have hpl0 : τ₂.partner i < τ₂.len := hwf.partner_lt i hi0
  have hpl1 : τ₂.partner (i + 1) < τ₂.len := hwf.partner_lt (i + 1) hi1
  have hpn0 : τ₂.partner i ≠ i := hwf.partner_ne i hi0
  have hpn1 : τ₂.partner (i + 1) ≠ i + 1 := hwf.partner_ne (i + 1) hi1
  have hpn10 : τ₂.partner (i + 1) ≠ i := by
    intro he
    have := hwf.partner_partner (i + 1) hi1
    simp only [skel] at this
    rw [he] at this
    exact hnp this
  have hI0 := h.ids i (by omega)
  have hI1 := h.ids (i + 1) hi
  have hP0 := hp i (by omega)
  have hP1 := hp (i + 1) hi
  have hS0 := h.shift i (by omega)
  have hS1 := h.shift (i + 1) hi
  have hins : ∀ k < τ₂.len - 2, ins2 i k < τ₂.len := fun k hk => by
    have := ArcState.ins2_lt_len (i := i) hk; omega
  have ha' : del2 i (τ₂.partner i) < τ₂.len - 2 := ArcState.del2_lt (by omega) (by omega) hpn0 hnp
  have hb' : del2 i (τ₂.partner (i + 1)) < τ₂.len - 2 :=
    ArcState.del2_lt (by omega) (by omega) hpn10 hpn1
  have hG : ∀ k < τ₂.len - 2, (τ₁.skel (d := d)).mergeG i k = (τ₂.skel (d := d)).mergeG i k :=
    fun k hk => by simp only [ArcState.mergeG, skel, hP1, hI0, hI1, h.ids _ (hins k hk)]
  have hD : ∀ k < τ₂.len - 2, (τ₁.skel (d := d)).mergeD i k = (τ₂.skel (d := d)).mergeD i k :=
    fun k hk => by
      simp only [ArcState.mergeD, hG k hk]
      simp only [skel, hI0, hI1, h.ids _ (hins k hk)]
  have hE : ∀ k < τ₂.len - 2, (τ₁.skel (d := d)).mergeE i sA k = (τ₂.skel (d := d)).mergeE i sA k :=
    fun k hk => by
      simp only [ArcState.mergeE, hG k hk]
      simp only [skel, hI0, hI1, h.ids _ (hins k hk), hS0, hS1]
  have hL : (τ₁.skel (d := d)).mergeLam i sA = (τ₂.skel (d := d)).mergeLam i sA := by
    have e0 : (τ₁.skel (d := d)).partner i = τ₂.partner i := hP0
    have e1 : (τ₁.skel (d := d)).partner (i + 1) = τ₂.partner (i + 1) := hP1
    simp only [ArcState.mergeLam, e0, e1, hD _ ha', hD _ hb']
    simp only [skel, hI0, hI1, hS0, hS1, h.lin i (by omega), h.lin (i + 1) hi]
    rfl
  have hwP : τ₁.wordP i = τ₂.wordP i := by simp only [wordP, hP0, hI0, h.mat i (by omega)]
  have hwQ : τ₁.wordQ i = τ₂.wordQ i := by simp only [wordQ, hP1, hI1, h.mat (i + 1) hi]
  refine ⟨by simp [capMerge, h.len], h.fresh, h.curves, ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · simp only [capMerge, h.const, h.lin i (by omega), h.lin (i + 1) hi, hI0, hI1, hS0]
  · simp only [capMerge] at hk ⊢
    rw [hP1, hI0]
    by_cases hkb : k = del2 i (τ₂.partner (i + 1))
    · simp only [hkb, Function.update_self]
    · simp only [Function.update_of_ne hkb, h.ids _ (hins k hk)]
  · simp only [capMerge] at hk ⊢
    rw [hE k hk, hL, hP0, h.lin _ (hins k hk)]
  · simp only [capMerge] at hk ⊢
    rw [hI0, hP0, hP1, hwP, hwQ]
    by_cases hkb : k = del2 i (τ₂.partner (i + 1))
    · simp only [hkb, Function.update_self]
    · simp only [Function.update_of_ne hkb]
      by_cases hb' : τ₂.ids (ins2 i k) = τ₂.ids i
      · simp only [hb', Function.update_self]
      · simp only [Function.update_of_ne hb', h.mat _ (hins k hk)]
  · simp only [capMerge] at hk ⊢
    rw [hI0, hI1, hS0, hS1]
    by_cases hkb : k = del2 i (τ₂.partner (i + 1))
    · simp only [hkb, Function.update_self]
    · simp only [Function.update_of_ne hkb]
      by_cases hb' : τ₂.ids (ins2 i k) = τ₂.ids i
      · simp only [hb', Function.update_self]
      · simp only [Function.update_of_ne hb', h.shift _ (hins k hk)]

include hp hwf in
/-- **Agreeing states have agreeing steps.** -/
theorem agree_advance (μ : SMove m × ZMod 2) (hμ : τ₂.InRangeMove μ) :
    Agree (τ₁.advance (d := d) μ) (τ₂.advance (d := d) μ) := by
  obtain ⟨mv, s⟩ := μ
  cases mv with
  | cross i =>
    change i + 1 < τ₂.len at hμ
    simp only [advance, hp i (by omega)]
    by_cases hq : τ₂.partner i = i + 1
    · simp only [hq, ↓reduceIte]; exact agree_crossSame h hwf hμ
    · simp only [hq, ↓reduceIte]; exact agree_crossNe h hμ
  | mat i a => exact agree_matState h hp hwf hμ a s
  | cup i a => exact agree_cupState h hμ a s
  | cap i a =>
    change i + 1 < τ₂.len at hμ
    simp only [advance, hp i (by omega)]
    by_cases hq : τ₂.partner i = i + 1
    · simp only [hq, ↓reduceIte]; exact agree_capClose h hwf hμ a
    · simp only [hq, ↓reduceIte]; exact agree_capMerge h hp hwf hμ hq a s

end SymState

/-! ## The list states follow the symbolic states -/

/-- The skeleton of a symbolic state with a well-formed interpretation is well formed. -/
theorem SymState.skel_wf {τ : SymState m} (hwf : (τ.interp par T).WF) : (τ.skel (d := d)).WF :=
  ⟨hwf.partner_lt, hwf.partner_ne, hwf.partner_partner, hwf.ids_partner, hwf.ids_eq, hwf.ids_lt⟩

/-- Under well-formedness, the stored partner is the partner. -/
theorem partnerOf_eq {c : CState m} {τ : SymState m} (h : SymState.Agree c.view τ)
    (hwf : (τ.skel (d := d)).WF) {j : ℕ} (hj : j < τ.len) : partnerOf c.1 j = τ.partner j := by
  have hlen : c.1.length = τ.len := h.len
  have hid : ∀ k < τ.len, (c.1.getD k (0, 0)).1 = τ.ids k := fun k hk => h.ids k hk
  have hq : τ.partner j < τ.len := hwf.partner_lt j hj
  have hqj : τ.partner j ≠ j := hwf.partner_ne j hj
  have hqid : τ.ids (τ.partner j) = τ.ids j := hwf.ids_partner j hj
  unfold partnerOf
  refine SymPlGH.Algorithm.ListEdit.firstOtherIndex_unique (by simpa [hlen] using hq) hqj ?_ ?_
  · rw [keys_getD, keys_getD, hid _ hq, hid _ hj, hqid]
  · intro k hk hkj he
    rw [List.length_map, hlen] at hk
    rw [keys_getD, keys_getD, hid _ hk, hid _ hj] at he
    rcases hwf.ids_eq j hj k hk he with h1 | h1
    · exact absurd h1 hkj
    · exact h1

/-- A move valid on the interpretation is in range on the symbolic state. -/
theorem inRangeMove_of_valid {τ : SymState m} {μ : SMove m × ZMod 2}
    (hv : (τ.interp par T).ValidMove par (μ.1.toMove T, μ.2)) : τ.InRangeMove μ := by
  obtain ⟨mv, s⟩ := μ
  cases mv with
  | cross i => exact hv
  | mat i a => exact hv.1
  | cup i a => exact hv.1
  | cap i a => exact hv.1

/-- The list state of the empty word. -/
def CState.empty : CState m := ([], [], [], 0)

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
