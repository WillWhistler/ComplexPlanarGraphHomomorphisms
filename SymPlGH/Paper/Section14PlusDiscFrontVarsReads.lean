module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsCaps

/-!
# The numbers read at the coordinates of the fronts (proof of Lemma 14.36)

The numbers of the front of a disc in the rules of Lemmas 14.50–14.52 are read off the labels of the expanded text: the
value of the labels at the coordinate of a reader is its reader slot. A construction (C1), (C2) or a wire bent into the
front passes parts of the numbers of the front on (`tselTake_readAt`, `tselDrop_readAt`); a pairing passes on the numbers
read by its readers, the numbers of the readers of the read cap of a closing (`tselOfReads`) or of the expanded pairing
of a rotation (`rotTselM`). These are the values of the labels at the coordinates `closeCoords`, `rotTermCoords` of the
readers (`closeTermE_reads`, `rotTermE_reads`), so the numbers of every front are the values of the labels at its
coordinates.

* `labelVals`: the values of the labels of a labelled expression, the reader slot at a reader and `0` elsewhere;
* `LabShift`, `labShift_comp_left`, …, `DiscAt.labShift`: a labelled subexpression whose values are those of an
  expression shifted by a coordinate;
* `readAt_shift`: numbers read at coordinates of a subexpression are read at the shifted coordinates;
* `tselOfReads_readAt`, `mirReads_readAt`: the numbers read by a layer of readers are the values at its read slots;
* `closeTermE_reads`, `closeTermE_reads_at`: **the numbers read by the readers of the pairing of a closing are the
  values at `closeCoords`**, also in an expression in which the pairing stands at a coordinate;
* `rotTselM_readAt`, `rotTermE_reads`, `rotTermE_reads_at`: **the numbers read by the readers of the pairing of a
  rotation are the values at `rotTermCoords`**, also in an expression in which the pairing stands at a coordinate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct (readsOn readsSlots readCap wordCap letterCapOf Letter Word dualLetter castSource)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The values of the labels -/

section Vals

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The values of the labels of a labelled expression**, in the order of its labels: the reader slot at a reader, `0`
at a slot permutation. -/
def labelVals : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → List ℕ
  | _, _, .coupon _, _ => [0]
  | _, _, .id _, _ => [0]
  | _, _, .read _, ℓ => [0, ℓ.2.val]
  | _, _, .comp f g, ℓ => 0 :: (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2)
  | _, _, .tensor f g, ℓ => 0 :: (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2)

theorem length_labelVals : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
    (labelVals e ℓ).length = Expr.arity e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by
      simp [labelVals, Expr.arity, length_labelVals f, length_labelVals g]; omega
  | _, _, .tensor f g, ℓ => by
      simp [labelVals, Expr.arity, length_labelVals f, length_labelVals g]; omega

/-- The values of the labels as a function of the coordinate. -/
def valsAt {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (j : ℕ) : ℕ := (labelVals e ℓ).getD j 0

/-- **A labelled subexpression at a shift**: its values are those of the expression shifted by `o`. -/
def LabShift {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (o : ℕ) {u' v' : List (Fin n)}
    (e' : Expr S u' v') (ℓ' : Expr.Labels G readers e') : Prop :=
  o + Expr.arity e' ≤ Expr.arity e ∧ ∀ j, j < Expr.arity e' → valsAt e ℓ (j + o) = valsAt e' ℓ' j

theorem LabShift.trans {u v u₁ v₁ u₂ v₂ : List (Fin n)} {e : Expr S u v} {e₁ : Expr S u₁ v₁} {e₂ : Expr S u₂ v₂}
    {ℓ : Expr.Labels G readers e} {ℓ₁ : Expr.Labels G readers e₁} {ℓ₂ : Expr.Labels G readers e₂} {o o' : ℕ}
    (h : LabShift e ℓ o e₁ ℓ₁) (h' : LabShift e₁ ℓ₁ o' e₂ ℓ₂) : LabShift e ℓ (o' + o) e₂ ℓ₂ := by
  refine ⟨by have := h.1; have := h'.1; omega, fun j hj => ?_⟩
  rw [show j + (o' + o) = (j + o') + o by omega, h.2 _ (by have := h'.1; omega), h'.2 j hj]

theorem labShift_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) : LabShift (Expr.comp f g) ℓ 1 f ℓ.2.1 := by
  refine ⟨by simp only [Expr.arity]; omega, fun j hj => ?_⟩
  simp only [valsAt, labelVals, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hj)]

theorem labShift_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) : LabShift (Expr.comp f g) ℓ (1 + Expr.arity f) g ℓ.2.2 := by
  refine ⟨by simp only [Expr.arity]; omega, fun j hj => ?_⟩
  simp only [valsAt, labelVals]
  rw [show j + (1 + Expr.arity f) = (j + Expr.arity f) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

theorem labShift_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) : LabShift (Expr.tensor f g) ℓ 1 f ℓ.2.1 := by
  refine ⟨by simp only [Expr.arity]; omega, fun j hj => ?_⟩
  simp only [valsAt, labelVals, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hj)]

theorem labShift_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) : LabShift (Expr.tensor f g) ℓ (1 + Expr.arity f) g ℓ.2.2 := by
  refine ⟨by simp only [Expr.arity]; omega, fun j hj => ?_⟩
  simp only [valsAt, labelVals]
  rw [show j + (1 + Expr.arity f) = (j + Expr.arity f) + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

/-- **A disc at a position is a labelled subexpression at the shift of its coordinate**, at every tuple. -/
theorem DiscAt.labShift {H : Type} [Group H] {σ : Fin n → H} {Z : Type} {u' v' : List (Fin n)} {e' : Expr S u' v'}
    {lab' : Z → Expr.Labels G readers e'} {r r' : H} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (h : DiscAt σ e' lab' r e lab p W o r') (z : Z) : LabShift e (lab z) o e' (lab' z) := by
  induction h with
  | here r => exact ⟨by omega, fun _ _ => rfl⟩
  | compL _ ih => exact (labShift_comp_left _ _ _).trans ih
  | compR _ ih => exact ((labShift_comp_right _ _ _).trans ih)
  | tensL _ ih => exact ((labShift_tensor_left _ _ _).trans ih)
  | tensR _ ih => exact ((labShift_tensor_right _ _ _).trans ih)

/-- **Numbers read at coordinates of a labelled subexpression are read at the shifted coordinates.** -/
theorem readAt_shift {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers e'} {o : ℕ} (h : LabShift e ℓ o e' ℓ') {rd : Fin n → ℕ} {tw : TSel rd}
    {fv : List ℕ} (hb : ∀ j ∈ fv, j < Expr.arity e') (hr : TSelReadAt (valsAt e' ℓ') tw fv) :
    TSelReadAt (valsAt e ℓ) tw (fv.map (· + o)) := by
  unfold TSelReadAt at hr ⊢
  rw [hr, List.map_map]
  exact List.map_congr_left fun j hj => (h.2 j (hb j hj)).symm

/-- The values of the labels carried along a map of coupon types are the values of the labels. -/
theorem labelVals_labelsMap {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      labelVals (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) = labelVals e ℓ
  | _, _, .coupon k, _ => by
      simp only [Expr.mapSig, labelVals]
      have : ∀ {a b : List (Fin n)} (ha : a = S.input k) (hb : b = S.output k) (e₀ : Expr S' a b),
          (∀ ℓ : Expr.Labels G readers e₀, labelVals e₀ ℓ = [0]) →
          ∀ ℓ₀ : Expr.Labels G readers (hb ▸ ha ▸ e₀ : Expr S' (S.input k) (S.output k)),
            labelVals (hb ▸ ha ▸ e₀ : Expr S' (S.input k) (S.output k)) ℓ₀ = [0] := by
        intro a b ha hb e₀ h
        subst ha hb
        exact h
      exact this (hin k) (hout k) (Expr.coupon (f k)) (fun _ => rfl) _
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp e e', ℓ => by
      simp only [Expr.mapSig, Expr.labelsMap, labelVals, labelVals_labelsMap f hin hout e,
        labelVals_labelsMap f hin hout e']
  | _, _, .tensor e e', ℓ => by
      simp only [Expr.mapSig, Expr.labelsMap, labelVals, labelVals_labelsMap f hin hout e,
        labelVals_labelsMap f hin hout e']

theorem mapSig_arity {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.arity (Expr.mapSig f hin hout e) = Expr.arity e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      have : ∀ {a b : List (Fin n)} (ha : a = S.input k) (hb : b = S.output k) (e₀ : Expr S' a b),
          Expr.arity e₀ = 1 → Expr.arity (hb ▸ ha ▸ e₀ : Expr S' (S.input k) (S.output k)) = 1 := by
        intro a b ha hb e₀ h
        subst ha hb
        exact h
      exact this (hin k) (hout k) (Expr.coupon (f k)) rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp e e' => by simp only [Expr.mapSig, Expr.arity, mapSig_arity f hin hout e, mapSig_arity f hin hout e']
  | _, _, .tensor e e' => by simp only [Expr.mapSig, Expr.arity, mapSig_arity f hin hout e, mapSig_arity f hin hout e']

/-- **Numbers read at a word with a part inserted**: the numbers `tw` with `g` inserted after `m` letters are read at
the coordinates with those of `g` inserted after `m` coordinates. -/
theorem readAt_insert {rd : Fin n → ℕ} {vals : ℕ → ℕ} {tw g : TSel rd} {fv gv : List ℕ}
    (h : TSelReadAt vals tw fv) (hg : TSelReadAt vals g gv) (m : ℕ) :
    TSelReadAt vals (tw.take m ++ (g ++ tw.drop m)) (fv.take m ++ (gv ++ fv.drop m)) :=
  readAt_append (readAt_take h m) (readAt_append hg (readAt_drop h m))

theorem readAt_insert' {rd : Fin n → ℕ} {vals : ℕ → ℕ} {tw g : TSel rd} {fv gv : List ℕ}
    (h : TSelReadAt vals tw fv) (hg : TSelReadAt vals g gv) {m m' : ℕ} (hm : m = m') :
    TSelReadAt vals (tw.take m ++ (g ++ tw.drop m)) (fv.take m' ++ (gv ++ fv.drop m')) :=
  hm ▸ readAt_insert h hg m

end Vals

/-! ## The numbers read by readers -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}

theorem readsSlots_lt : ∀ (w : List (Fin n)), ∀ j ∈ readsSlots w, j < Expr.arity (readsOn (S := S) w) :=
  fun w => (SymPlGH.Record.Direct.readsSlots_spec (S := S) w).2

/-- **The numbers read by a layer of readers are the values of its labels at its read slots.** -/
theorem tselOfReads_readAt : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)),
    TSelReadAt (valsAt (readsOn (S := S) w) ℓ) (tselOfReads w ℓ) (readsSlots w)
  | [], _ => rfl
  | a :: w, ℓ => by
      have ih := tselOfReads_readAt w ℓ.2.2
      have hs : LabShift (readsOn (S := S) (a :: w)) ℓ (1 + 2) (readsOn (S := S) w) ℓ.2.2 :=
        labShift_tensor_right (Expr.read (S := S) a) (readsOn (S := S) w) ℓ
      have h2 := readAt_shift hs (readsSlots_lt w) ih
      unfold TSelReadAt at h2 ⊢
      simp only [tselOfReads, readsSlots, List.map_cons]
      congr 1

variable {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem readsSlots_lt_mapSig (w : List (Fin n)) :
    ∀ j ∈ readsSlots w, j < Expr.arity (Expr.mapSig f hin hout (readsOn (S := S) w)) := by
  rw [mapSig_arity]; exact readsSlots_lt w

/-- **The numbers read by the readers read along a map of coupon types are the values at the read slots.** -/
theorem mirReads_readAt : ∀ (w : List (Fin n))
    (ν : Expr.Labels R.Perms readers (Expr.mapSig f hin hout (readsOn (S := S) w))),
    TSelReadAt (valsAt (Expr.mapSig f hin hout (readsOn (S := S) w)) ν) (mirReads f hin hout w ν) (readsSlots w)
  | [], _ => rfl
  | a :: w, ν => by
      have ih := mirReads_readAt w ν.2.2
      have hs : LabShift (Expr.mapSig f hin hout (readsOn (S := S) (a :: w))) ν (1 + 2)
          (Expr.mapSig f hin hout (readsOn (S := S) w)) ν.2.2 :=
        labShift_tensor_right (Expr.mapSig f hin hout (Expr.read (S := S) a))
          (Expr.mapSig f hin hout (readsOn (S := S) w)) ν
      have h2 := readAt_shift hs (readsSlots_lt_mapSig f hin hout w) ih
      unfold TSelReadAt at h2 ⊢
      simp only [mirReads, readsSlots, List.map_cons]
      congr 1

/-- The labels of an expression with a cast source read along a map are those of the expression read along the map. -/
theorem labShift_mapCast {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ν : Expr.Labels R.Perms readers (Expr.mapSig f hin hout (castSource h e))) :
    LabShift (Expr.mapSig f hin hout (castSource h e)) ν 0 (Expr.mapSig f hin hout e)
      (labelsOfMapCast f hin hout h e ν) := by
  subst h
  exact ⟨by simp [castSource], fun _ _ => rfl⟩

end Reads

/-! ## The numbers read by the pairing of a closing -/

section Close

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))
  {L' : ExactFieldPresentation} {R : RecordDatum L'} {readers : Fin D₀.letters → ℕ}

/-- **The numbers read by the readers of the pairing of a closing are the values of the labels at the coordinates of
the readers**, in the term `eD` followed by the pairing. -/
theorem closeTermE_reads {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm)))
    (μ : Expr.Labels R.Perms readers (closeTermE D₀ lo hdual Lm Rm w eD)) :
    TSelReadAt (valsAt (closeTermE D₀ lo hdual Lm Rm w eD) μ) (tselOfReads _ μ.2.2.2.2.2.1.2.1)
      (closeCoords D₀ lo Lm Rm w eD 0) := by
  have h1 := labShift_comp_right eD (Expr.tensor (leafIdent D₀.signature Lm)
    (Expr.tensor (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm))) μ
  have h2 := labShift_tensor_right (leafIdent D₀.signature Lm)
    (Expr.tensor (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm)) μ.2.2
  have h3 := labShift_tensor_left (readCap lo (letterCapOf lo hdual) w) (leafIdent D₀.signature Rm) μ.2.2.2.2
  have h4 := labShift_comp_left (readsOn (S := D₀.signature) ((WordNode.dualWord w ++ w).map lo))
    (wordCap lo (letterCapOf lo hdual) w) μ.2.2.2.2.2.1
  have := readAt_shift (((h1.trans h2).trans h3).trans h4) (readsSlots_lt _) (tselOfReads_readAt _ _)
  unfold closeCoords
  convert this using 2
  funext j
  omega

theorem closeCoords_lt {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm))) :
    ∀ j ∈ closeCoords D₀ lo Lm Rm w eD 0, j < Expr.arity (closeTermE D₀ lo hdual Lm Rm w eD) := by
  intro j hj
  simp only [closeCoords, List.mem_map] at hj
  obtain ⟨s, hs, rfl⟩ := hj
  have := readsSlots_lt (S := D₀.signature) _ s hs
  simp only [Expr.arity, readCap] at this ⊢
  omega

/-- **The numbers read by the readers of the pairing of a closing are the values of the labels of an expression in
which the pairing stands at the coordinate `o`, at `closeCoords`.** -/
theorem closeTermE_reads_at {u v : List (Fin D₀.letters)} {E : Expr D₀.signature u v}
    {ℓ : Expr.Labels R.Perms readers E} {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (w : Word)
    (eD : Expr D₀.signature p (Lm ++ ((WordNode.dualWord w ++ w).map lo ++ Rm)))
    (μ : Expr.Labels R.Perms readers (closeTermE D₀ lo hdual Lm Rm w eD)) {o : ℕ}
    (h : LabShift E ℓ o (closeTermE D₀ lo hdual Lm Rm w eD) μ) :
    TSelReadAt (valsAt E ℓ) (tselOfReads _ μ.2.2.2.2.2.1.2.1) (closeCoords D₀ lo Lm Rm w eD o) := by
  have := readAt_shift h (closeCoords_lt D₀ lo hdual Lm Rm w eD) (closeTermE_reads D₀ lo hdual Lm Rm w eD μ)
  unfold closeCoords at this ⊢
  rw [List.map_map] at this
  convert this using 2
  funext j
  simp only [Function.comp_apply]
  omega

end Close

/-! ## The numbers read by the pairing of a rotation -/

section Rotate

variable {L : ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))
  {R : RecordDatum L} {readers : Fin D₀.letters → ℕ}


theorem rotCapE_kinds_lt : ∀ (Y : Word), ∀ j ∈ rotCoords D₀ lo hdual Y, j < Expr.arity (rotCapE D₀ lo hdual Y)
  | [], j, hj => by simp [rotCoords] at hj
  | [x], j, hj => by
      simp only [rotCoords, List.mem_map] at hj
      obtain ⟨s, hs, rfl⟩ := hj
      have := readsSlots_lt (S := D₀.signature) _ s hs
      show s + 1 < Expr.arity (readCap lo (letterCapOf lo hdual) [x])
      simp only [readCap, Expr.arity]; omega
  | x :: y :: Y, j, hj => by
      have ih := rotCapE_kinds_lt (y :: Y)
      have har : Expr.arity (rotCapE D₀ lo hdual (x :: y :: Y)) = 1 + Expr.arity (Expr.tensor
          (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
          (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo)))) +
          Expr.arity (rotCapE D₀ lo hdual (y :: Y)) := by
        show Expr.arity (Expr.comp _ (castSource (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y)))) = _
        simp only [Expr.arity, SymPlGH.Record.Direct.arity_castSource]
      rw [har]
      simp only [rotCoords, pairFront, List.mem_append] at hj
      rcases hj with hj | hj | hj
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hj)
        have := ih r hr; omega
      · obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hj
        have := readsSlots_lt (S := D₀.signature) _ sl hsl
        simp only [Expr.arity, readCap] at this ⊢; omega
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hj)
        have := ih r hr; omega

/-- **The numbers read by the readers of the expanded pairing of a rotation (`rotTselM`) are the values of the labels at
`rotCoords`**, read in the signature with mirrors. -/
theorem rotTselM_readAt : ∀ (Y : Word) (ν : Expr.Labels R.Perms readers (D₀.toMirrors (rotCapE D₀ lo hdual Y))),
    TSelReadAt (valsAt (D₀.toMirrors (rotCapE D₀ lo hdual Y)) ν) (rotTselM D₀ lo hdual Y ν) (rotCoords D₀ lo hdual Y)
  | [], _ => rfl
  | [x], ν => by
      have hs := labShift_comp_left
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (readsOn (S := D₀.signature) ((WordNode.dualWord [x] ++ [x]).map lo)))
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (wordCap lo (letterCapOf lo hdual) [x])) ν
      exact readAt_shift hs (readsSlots_lt_mapSig _ _ _ _)
        (mirReads_readAt D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ ν.2.1)
  | x :: y :: Y, ν => by
      set A := (WordNode.dualWord (y :: Y)).map lo with hA
      set B := (y :: Y).map lo with hB
      set P2 := (WordNode.dualWord [x] ++ [x]).map lo with hP2
      set ly := Expr.tensor (leafIdent D₀.signature A)
        (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B)) with hly
      -- the rest of the chain
      have hr := labShift_comp_right
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ly)
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (castSource (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y)))) ν
      have hc := labShift_mapCast D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (rotWord_mid D₀ lo y Y)
        (rotCapE D₀ lo hdual (y :: Y)) ν.2.2
      have ih := rotTselM_readAt (y :: Y) (labelsOfMapCast D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
        (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y)) ν.2.2)
      have hbR : ∀ j ∈ rotCoords D₀ lo hdual (y :: Y),
          j < Expr.arity (D₀.toMirrors (rotCapE D₀ lo hdual (y :: Y))) := by
        intro j hj
        exact lt_of_lt_of_eq (rotCapE_kinds_lt D₀ lo hdual (y :: Y) j hj)
          (mapSig_arity D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _).symm
      have hR := readAt_shift (hr.trans hc) hbR ih
      -- the read cap of the first letter
      have h1 := labShift_comp_left
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ly)
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (castSource (rotWord_mid D₀ lo y Y) (rotCapE D₀ lo hdual (y :: Y)))) ν
      have h2 := labShift_tensor_right (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (leafIdent D₀.signature A))
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature B))) ν.2.1
      have h3 := labShift_tensor_left (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (readCap lo (letterCapOf lo hdual) [x]))
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (leafIdent D₀.signature B)) ν.2.1.2.2
      have h4 := labShift_comp_left (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx
          (readsOn (S := D₀.signature) P2))
        (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (wordCap lo (letterCapOf lo hdual) [x]))
        ν.2.1.2.2.2.1
      have hP := readAt_shift (((h1.trans h2).trans h3).trans h4) (readsSlots_lt_mapSig _ _ _ _)
        (mirReads_readAt D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ ν.2.1.2.2.2.1.2.1)
      have hins := readAt_insert' hR hP (m := A.length) (m' := (WordNode.dualWord (y :: Y)).length)
        (by rw [hA, List.length_map])
      have e1 : Expr.arity (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx ly) = Expr.arity ly :=
        mapSig_arity _ _ _ _
      have e2 : Expr.arity (Expr.mapSig D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx (leafIdent D₀.signature A)) =
          Expr.arity (leafIdent D₀.signature A) := mapSig_arity _ _ _ _
      rw [e1, e2] at hins
      have hf1 : (fun j => j + (0 + (1 + Expr.arity ly))) = (fun j => j + (1 + Expr.arity ly)) := by
        funext j; omega
      have hf2 : (fun j => j + (1 + (1 + (1 + Expr.arity (leafIdent D₀.signature A) + 1)))) =
          (fun j => j + (Expr.arity (leafIdent D₀.signature A) + 4)) := by
        funext j; omega
      rw [hf1, hf2] at hins
      exact hins

/-- **The numbers read by the readers of the pairing of a rotation are the values of the labels at the coordinates of
the readers**, in the term `eD` followed by the pairing, the readers read in the signature with mirrors. -/
theorem rotTermE_reads {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm)))
    (μ : Expr.Labels R.Perms readers (rotTermE D₀ lo hdual Lm Rm Y eD)) :
    TSelReadAt (valsAt (rotTermE D₀ lo hdual Lm Rm Y eD) μ)
      (rotTselM D₀ lo hdual Y (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _
        μ.2.2.2.2.2.1))
      (rotTermCoords D₀ lo hdual Lm Rm Y eD 0) := by
  have h1 := labShift_comp_right eD (Expr.tensor (leafIdent D₀.signature Lm)
    (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm))) μ
  have h2 := labShift_tensor_right (leafIdent D₀.signature Lm)
    (Expr.tensor (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm)) μ.2.2
  have h3 := labShift_tensor_left (rotCapE D₀ lo hdual Y) (leafIdent D₀.signature Rm) μ.2.2.2.2
  have hm := rotTselM_readAt D₀ lo hdual Y
    (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _ μ.2.2.2.2.2.1)
  have hm' : TSelReadAt (valsAt (rotCapE D₀ lo hdual Y) μ.2.2.2.2.2.1)
      (rotTselM D₀ lo hdual Y (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _
        μ.2.2.2.2.2.1)) (rotCoords D₀ lo hdual Y) := by
    have e := labelVals_labelsMap (G := R.Perms) (readers := readers) D₀.embedIdx D₀.input_embedIdx
      D₀.output_embedIdx (rotCapE D₀ lo hdual Y) μ.2.2.2.2.2.1
    exact hm.trans (congrArg (fun l : List ℕ => (rotCoords D₀ lo hdual Y).map fun j => l.getD j 0) e)
  have hb : ∀ j ∈ rotCoords D₀ lo hdual Y, j < Expr.arity (rotCapE D₀ lo hdual Y) :=
    rotCapE_kinds_lt D₀ lo hdual Y
  have := readAt_shift ((h1.trans h2).trans h3) hb hm'
  unfold rotTermCoords
  convert this using 2
  funext j
  omega

theorem rotTermCoords_lt {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm))) :
    ∀ j ∈ rotTermCoords D₀ lo hdual Lm Rm Y eD 0, j < Expr.arity (rotTermE D₀ lo hdual Lm Rm Y eD) := by
  intro j hj
  simp only [rotTermCoords, List.mem_map] at hj
  obtain ⟨s, hs, rfl⟩ := hj
  have := rotCapE_kinds_lt D₀ lo hdual Y s hs
  simp only [Expr.arity] at this ⊢
  omega

/-- **The numbers read by the readers of the pairing of a rotation are the values of the labels of an expression in
which the pairing stands at the coordinate `o`, at `rotTermCoords`.** -/
theorem rotTermE_reads_at {u v : List (Fin D₀.letters)} {E : Expr D₀.signature u v}
    {ℓ : Expr.Labels R.Perms readers E} {p : List (Fin D₀.letters)} (Lm Rm : List (Fin D₀.letters)) (Y : Word)
    (eD : Expr D₀.signature p (Lm ++ (rotWord D₀ lo Y ++ Rm)))
    (μ : Expr.Labels R.Perms readers (rotTermE D₀ lo hdual Lm Rm Y eD)) {o : ℕ}
    (h : LabShift E ℓ o (rotTermE D₀ lo hdual Lm Rm Y eD) μ) :
    TSelReadAt (valsAt E ℓ)
      (rotTselM D₀ lo hdual Y (Expr.labelsMap R.Perms readers D₀.embedIdx D₀.input_embedIdx D₀.output_embedIdx _
        μ.2.2.2.2.2.1))
      (rotTermCoords D₀ lo hdual Lm Rm Y eD o) := by
  have := readAt_shift h (rotTermCoords_lt D₀ lo hdual Lm Rm Y eD) (rotTermE_reads D₀ lo hdual Lm Rm Y eD μ)
  unfold rotTermCoords at this ⊢
  rw [List.map_map] at this
  convert this using 2
  funext j
  simp only [Function.comp_apply]
  omega

end Rotate

end SymPlGH.Paper.Section14Record
