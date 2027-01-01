module

public import SymPlGH.Paper.Section14WrapCrossChi
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveRead
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads

/-!
# All readers of a labelled expression at one number (Lemma 14.51)

In the proof of Lemma 14.51 the letter of a wrap keeps its number through the crossings with the colour wires (they
respect the numbered parts number by number), so at matched slots every reader of the letter inside the gate reads the
number of its right end. Here `CrossAllReads j e ℓ` says that every reader of `e` reads `j` at the labels `ℓ` (the value
of the labels at every reader slot). It passes to the pieces of composites and tensor products, to casts of the
source, to the typed image and to the signature with mirrors, and at a layer of readers it gives the positions read.

* `CrossAllReads`, `crossAllReads_comp`, `crossAllReads_tensor`, `crossAllReads_castSource`: the pieces;
* `crossAllReads_typedImage`, `crossAllReads_labelsMap`: the typed image and the change of signature;
* `crossAllReads_readsPos`: **the positions read by a layer of readers**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct

section Reads

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **Every reader of a labelled expression reads `j`**: the value of the labels at every reader slot is `j`. -/
def CrossAllReads (j : ℕ) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Prop :=
  ∀ m ∈ readSlots e, valsAt e ℓ m = j

theorem valsAt_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) {m : ℕ} (hm : m < Expr.arity f) :
    valsAt (Expr.comp f g) ℓ (m + 1) = valsAt f ℓ.2.1 m := by
  unfold valsAt
  show (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD m 0 = _
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hm)]

theorem valsAt_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) (m : ℕ) :
    valsAt (Expr.comp f g) ℓ (m + (1 + Expr.arity f)) = valsAt g ℓ.2.2 m := by
  unfold valsAt
  rw [show m + (1 + Expr.arity f) = (m + Expr.arity f) + 1 by omega]
  show (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD (m + Expr.arity f) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

theorem valsAt_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) {m : ℕ} (hm : m < Expr.arity f) :
    valsAt (Expr.tensor f g) ℓ (m + 1) = valsAt f ℓ.2.1 m := by
  unfold valsAt
  show (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD m 0 = _
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hm)]

theorem valsAt_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) (m : ℕ) :
    valsAt (Expr.tensor f g) ℓ (m + (1 + Expr.arity f)) = valsAt g ℓ.2.2 m := by
  unfold valsAt
  rw [show m + (1 + Expr.arity f) = (m + Expr.arity f) + 1 by omega]
  show (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD (m + Expr.arity f) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

/-- **The pieces of a composite.** -/
theorem crossAllReads_comp {j : ℕ} {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    {ℓ : Expr.Labels G readers (Expr.comp f g)} (h : CrossAllReads j (Expr.comp f g) ℓ) :
    CrossAllReads j f ℓ.2.1 ∧ CrossAllReads j g ℓ.2.2 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [← valsAt_comp_left f g ℓ (readSlots_lt f m hm)]
    exact h _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · rw [← valsAt_comp_right f g ℓ m]
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))

/-- **The pieces of a tensor product.** -/
theorem crossAllReads_tensor {j : ℕ} {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    {ℓ : Expr.Labels G readers (Expr.tensor f g)} (h : CrossAllReads j (Expr.tensor f g) ℓ) :
    CrossAllReads j f ℓ.2.1 ∧ CrossAllReads j g ℓ.2.2 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [← valsAt_tensor_left f g ℓ (readSlots_lt f m hm)]
    exact h _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · rw [← valsAt_tensor_right f g ℓ m]
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))

/-- **A cast of the source**, at heterogeneously equal labels. -/
theorem crossAllReads_castSource {j : ℕ} {u u' v : List (Fin n)} (hu : u = u') {e : OExpr S u v}
    {ℓ : Expr.Labels G readers (castSource hu e)} (h : CrossAllReads j (castSource hu e) ℓ)
    (ℓ' : Expr.Labels G readers e) (he : HEq ℓ ℓ') : CrossAllReads j e ℓ' := by
  subst hu
  cases he
  exact h

/-- **A layer of readers**: at labels whose readers all read `j`, the positions read are `j`. -/
theorem crossAllReads_readsPos {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {j : ℕ} :
    ∀ (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) w)),
      CrossAllReads j (readsOn (S := R.signature) w) ℓ → ∀ k, k < w.length → readsPos w ℓ k = j
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: w, ℓ, h, k, hk => by
      have h' : CrossAllReads j (Expr.tensor (Expr.read (S := R.signature) a) (readsOn (S := R.signature) w)) ℓ :=
        crossAllReads_castSource (by simp) h ℓ HEq.rfl
      obtain ⟨hr, hw⟩ := crossAllReads_tensor h'
      rcases k with _ | k
      · exact hr 1 (List.mem_singleton_self _)
      · exact crossAllReads_readsPos w ℓ.2.2 hw k (by simp at hk; omega)

/-- **The change of signature** keeps the values at the reader slots. -/
theorem crossAllReads_labelsMap {j : ℕ} {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    CrossAllReads j (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) ↔ CrossAllReads j e ℓ := by
  unfold CrossAllReads valsAt
  rw [Expr.readSlots_mapSig, labelVals_labelsMap]

end Reads

section Typed

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The typed image** keeps the values at the reader slots. -/
theorem crossAllReads_typedImage {G : Type} (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {j : ℕ} (ρ : H) {u v : List (Fin n)}
    (e : OExpr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels G readers e) :
    CrossAllReads j (LiftedLetters.typedImage I ρ e h) (LiftedLetters.typedLabel I readers hreaders ρ e h ℓ) ↔
      CrossAllReads j e ℓ := by
  unfold CrossAllReads valsAt
  rw [readSlots_typedImage, labelVals_typedLabel]

end Typed

end SymPlGH.Paper.Section14Record
