module

public import SymPlGH.Even.Direct.Route.RouteRefDatum
public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Evaluation.Odd.Record.OldFrameMoved

/-!
# The labelled names of the table in two choices of letter coordinates

Theorem 14.1 (the letters in orthonormal coordinates `J` of the range of the
chart of their packet), Lemma 13.23 (the carriers and readers of the names), Lemma 14.24.

A name of the table is a carrier with readers moved from the chart of its packet to the coordinates of its letter by a
unitary change `V` (`NameCarriers.ofCarrier`). Two choices of coordinates `V`, `V₀` of the same range differ by the
unitary `V V₀ᴴ` (`V = (V V₀ᴴ) V₀`), and every passage and reader of the name in the coordinates `V` is that in the
coordinates `V₀` moved by `V V₀ᴴ`, the dual orientation by its conjugate (`LabelledName.Moved`). So the labelled names
of the table of two letters `E`, `E₀` are related key by key by `J_kᴴ J⁰_k`, and on the rails by the identity of the
physical coordinates (`labelledNameAt_moved`, the change `nameMoveAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-! ## Two choices of coordinates of one range -/

section Change

variable {Y : Type} [Fintype Y] [DecidableEq Y] {n n₀ : ℕ} (V : Matrix (Fin n) Y ℂ) (V₀ : Matrix (Fin n₀) Y ℂ)

/-- The change of coordinates is an isometry. -/
theorem change_iso (iso : Vᴴ * V = 1) (coiso₀ : V₀ * V₀ᴴ = 1) : (V * V₀ᴴ)ᴴ * (V * V₀ᴴ) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, iso,
    Matrix.one_mul, coiso₀]

/-- The change of coordinates is a coisometry. -/
theorem change_coiso (coiso : V * Vᴴ = 1) (iso₀ : V₀ᴴ * V₀ = 1) : (V * V₀ᴴ) * (V * V₀ᴴ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ V₀,
    iso₀, Matrix.one_mul, coiso]

/-- The change of coordinates carries the old coordinates to the new ones. -/
theorem change_mul (iso₀ : V₀ᴴ * V₀ = 1) : (V * V₀ᴴ) * V₀ = V := by
  rw [Matrix.mul_assoc, iso₀, Matrix.mul_one]

/-- The conjugated change of coordinates carries the old conjugated coordinates to the new ones. -/
theorem change_map_star_mul (iso₀ : V₀ᴴ * V₀ = 1) : (V * V₀ᴴ).map star * V₀.map star = V.map star := by
  change (V * V₀ᴴ).map (starRingEnd ℂ) * V₀.map (starRingEnd ℂ) = V.map (starRingEnd ℂ)
  rw [← Matrix.map_mul, change_mul V V₀ iso₀]

omit [Fintype Y] [DecidableEq Y] in
/-- The entrywise conjugate of a unitary is an isometry. -/
theorem map_star_iso' {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] (W : Matrix k m ℂ)
    (iso : Wᴴ * W = 1) : (W.map star)ᴴ * W.map star = 1 := by
  have h := congrArg (fun M => M.map (starRingEnd ℂ)) iso
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype Y] [DecidableEq Y] in
/-- The entrywise conjugate of a unitary is a coisometry. -/
theorem map_star_coiso' {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (W : Matrix k m ℂ)
    (coiso : W * Wᴴ = 1) : W.map star * (W.map star)ᴴ = 1 := by
  have h := congrArg (fun M => M.map (starRingEnd ℂ)) coiso
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Transporting a code passage factors through the change of coordinates. -/
theorem transportCodePassage_change (iso₀ : V₀ᴴ * V₀ = 1) (P : Matrix (Y × D) (D × Y) ℂ) :
    transportCodePassage V P = transportCodePassage (V * V₀ᴴ) (transportCodePassage V₀ P) := by
  rw [← transportCodePassage_comp, change_mul V V₀ iso₀]

/-- Transporting a code passage by the conjugate of `V` is transporting it by the conjugate of `V₀`
    and then by the conjugate of `V * V₀ᴴ`. -/
theorem transportCodePassage_change_star (iso₀ : V₀ᴴ * V₀ = 1) (P : Matrix (Y × D) (D × Y) ℂ) :
    transportCodePassage (V.map star) P =
      transportCodePassage ((V * V₀ᴴ).map star) (transportCodePassage (V₀.map star) P) := by
  rw [← transportCodePassage_comp, change_map_star_mul V V₀ iso₀]

/-- Unitary conjugation factors through the change of coordinates. -/
theorem unitaryConj_change (iso₀ : V₀ᴴ * V₀ = 1) (M : Matrix Y Y ℂ) :
    unitaryConj V M = unitaryConj (V * V₀ᴴ) (unitaryConj V₀ M) := by
  simp only [unitaryConj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V₀ᴴ V₀, iso₀, Matrix.one_mul, ← Matrix.mul_assoc V₀ᴴ V₀, iso₀, Matrix.one_mul]

/-- Unitary conjugation by the conjugate factors through the change of coordinates. -/
theorem unitaryConj_change_star (iso₀ : V₀ᴴ * V₀ = 1) (M : Matrix Y Y ℂ) :
    unitaryConj (V.map star) M = unitaryConj ((V * V₀ᴴ).map star) (unitaryConj (V₀.map star) M) := by
  have e : V.map star * (V₀.map star)ᴴ = (V * V₀ᴴ).map star := by
    change V.map (starRingEnd ℂ) * (V₀.map (starRingEnd ℂ))ᴴ = (V * V₀ᴴ).map (starRingEnd ℂ)
    rw [Matrix.map_mul]
    congr 1
  rw [unitaryConj_change (V.map star) (V₀.map star) (map_star_iso' V₀ iso₀) M, e]

end Change

/-! ## Name carriers in moved coordinates -/

section CarriersMoved

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **Name carriers read in moved coordinates** (Theorem 14.1 and Lemma 13.23): every passage of the
orientation `o` of `N` is
that of `N₀` moved by the unitary `W o`, the orientations of the two are read by the same codes, and the projections of
the readers of `N` are those of `N₀` conjugated by `W o`. -/
structure _root_.SymPlGH.Even.Record.NameCarriers.Moved {n n₀ : ℕ} (N : NameCarriers F n) (N₀ : NameCarriers F n₀)
    (W : Bool → Matrix (Fin n) (Fin n₀) ℂ) : Prop where
  iso : ∀ o, (W o)ᴴ * W o = 1
  coiso : ∀ o, W o * (W o)ᴴ = 1
  carrier : ∀ o c, (N.carrier o).pass c = transportCodePassage (W o) ((N₀.carrier o).pass c)
  sort : ∀ o, N.sort o = N₀.sort o
  reader : ∀ o x, (N.reader o).proj x = W o * (N₀.reader o).proj (cast (congrArg F.X (sort o)) x) * (W o)ᴴ

end CarriersMoved

/-! ## Labelled names in moved coordinates -/

section Moved

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode}

/-- **A labelled name read in moved coordinates** (Theorem 14.1): every passage of the forward
orientation of `N` is that
of `N₀` moved by the unitary `W`, every passage of the dual orientation that of `N₀` moved by its conjugate, and the
readers are those of `N₀` conjugated accordingly. -/
structure LabelledName.Moved {n n₀ : ℕ} {σ : Equiv.Perm R} {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀)
    (N₀ : LabelledName F₀ n₀ σ s₀) (W : Matrix (Fin n) (Fin n₀) ℂ) : Prop where
  iso : Wᴴ * W = 1
  coiso : W * Wᴴ = 1
  carrier_false : ∀ c, (N.carrier false).pass c = transportCodePassage W ((N₀.carrier false).pass c)
  carrier_true : ∀ c, (N.carrier true).pass c = transportCodePassage (W.map star) ((N₀.carrier true).pass c)
  reader : ∀ x, N.reader.proj x = unitaryConj W (N₀.reader.proj x)
  readerDual : ∀ x, N.readerDual.proj x = unitaryConj (W.map star) (N₀.readerDual.proj x)

/-- **Moved names stay moved along casts of their dimensions, permutations and reading codes.** -/
theorem LabelledName.Moved.cast {n n' n₀ n₀' : ℕ} {σ σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R}
    {N : LabelledName F₀ n σ s₀} {N₀ : LabelledName F₀ n₀ σ s₀} {W : Matrix (Fin n) (Fin n₀) ℂ}
    (h : N.Moved N₀ W) (hn : n = n') (hn₀ : n₀ = n₀') (hσ : σ = σ') (hs : s₀ = s₀') :
    (N.cast hn hσ hs).Moved (N₀.cast hn₀ hσ hs) (W.submatrix (finCongr hn.symm) (finCongr hn₀.symm)) := by
  subst hn hn₀ hσ hs
  exact h

/-- **The typed names of moved labelled names are moved** (for Lemma 14.32): at every lift the forward orientation
is moved by `W` and the dual one by its conjugate, both read by the codes of the lift. -/
theorem LabelledName.Moved.typed {n n₀ : ℕ} {σ : Equiv.Perm R} {s₀ : LocalCode R} {N : LabelledName F₀ n σ s₀}
    {N₀ : LabelledName F₀ n₀ σ s₀} {W : Matrix (Fin n) (Fin n₀) ℂ} (h : N.Moved N₀ W) (l : Equiv.Perm R) :
    (N.typed l).Moved (N₀.typed l) (fun o => cond o (W.map star) W) := by
  have i₁ : ∀ o, (cond o (W.map star) W)ᴴ * cond o (W.map star) W = 1 := fun o => by
    cases o
    · exact h.iso
    · exact map_star_iso' W h.iso
  have i₂ : ∀ o, cond o (W.map star) W * (cond o (W.map star) W)ᴴ = 1 := fun o => by
    cases o
    · exact h.coiso
    · exact map_star_coiso' W h.coiso
  cases s₀ with
  | inl v =>
    refine ⟨i₁, i₂, fun o c => ?_, fun o => rfl, fun o x => ?_⟩
    · cases o <;> cases c <;> first | exact h.carrier_false _ | exact h.carrier_true _
    · cases o
      · exact h.reader x
      · exact h.readerDual x
  | inr b =>
    refine ⟨i₁, i₂, fun o c => ?_, fun o => rfl, fun o x => ?_⟩
    · cases o <;> cases c <;> first | exact h.carrier_false _ | exact h.carrier_true _
    · cases o
      · exact h.reader x
      · exact h.readerDual x

end Moved

/-! ## The names of the table in two choices of letters -/

section Names

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (E E₀ : EvenTableLetters D DL DR C)

/-- **The labelled name of a key in two choices of letters** (Theorem 14.1 and Lemma 13.23): the
name in the coordinates of `E`
is the name in those of `E₀` moved by the unitary `V V₀ᴴ` of the two changes of coordinates of the key. -/
theorem keyLabelledNameAt_moved (k : EntranceTableKey D period phasePeriod DL DR) :
    (keyLabelledNameAt X E k).Moved (keyLabelledNameAt X E₀ k) (letterChange E k * (letterChange E₀ k)ᴴ) := by
  have h₁ := change_iso (letterChange E k) (letterChange E₀ k) (letterChange_iso E k) (letterChange_coiso E₀ k)
  have h₂ := change_coiso (letterChange E k) (letterChange E₀ k) (letterChange_coiso E k) (letterChange_iso E₀ k)
  have i₀ := letterChange_iso E₀ k
  rcases k with ((tag | x | y) | ⟨_ | _, a, b⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;>
  exact ⟨h₁, h₂, fun c => transportCodePassage_change _ _ i₀ _, fun c => transportCodePassage_change_star _ _ i₀ _,
    fun x => unitaryConj_change _ _ i₀ _, fun x => unitaryConj_change_star _ _ i₀ _⟩

/-- **The change of coordinates of a name of the table between two choices of letters**: `V V₀ᴴ` of the key at an old
letter, the identity of the physical coordinates at the strands and the host. -/
def nameMoveAt (n : ℕ) (hn : n ∈ tableNames DL C) : Matrix (Fin (tableDimAt E n)) (Fin (tableDimAt E₀ n)) ℂ :=
  if h : n ∈ E.oldLetters then
    (letterChange E (E.keyOf n) * (letterChange E₀ (E.keyOf n))ᴴ).submatrix (finCongr (tableDimAt_key E h).symm)
      (finCongr (tableDimAt_key E₀ h).symm)
  else physicalChange (tableDimAt_not_old E hn h) * (physicalChange (tableDimAt_not_old E₀ hn h))ᴴ

/-- **The labelled names of the table in two choices of letters** (Theorem 14.1 and Lemmas 13.23 and 14.24): the name in
the coordinates of `E` is the name in those of `E₀` moved by `nameMoveAt`. -/
theorem labelledNameAt_moved (n : ℕ) (hn : n ∈ tableNames DL C) :
    (labelledNameAt X E n hn).Moved (labelledNameAt X E₀ n hn) (nameMoveAt E E₀ n hn) := by
  unfold labelledNameAt nameMoveAt
  by_cases h : n ∈ E.oldLetters
  · have h₀ : n ∈ E₀.oldLetters := h
    rw [dite_eq_left h, dite_eq_left h₀, dite_eq_left h]
    exact (keyLabelledNameAt_moved X E E₀ (E.keyOf n)).cast _ _ _ _
  · have h₀ : n ∉ E₀.oldLetters := h
    rw [dite_eq_right h, dite_eq_right h₀, dite_eq_right h]
    have m : ∀ (V : Matrix (Fin (tableDimAt E n)) (Fin q) ℂ) (V₀ : Matrix (Fin (tableDimAt E₀ n)) (Fin q) ℂ)
        (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (iso₀ : V₀ᴴ * V₀ = 1) (coiso₀ : V₀ * V₀ᴴ = 1),
        ((rightRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
          X.keep X.finite (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
            X.keep X.finite X.colR) V iso coiso).Moved
          (rightRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
            X.keep X.finite (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
              X.keep X.finite X.colR) V₀ iso₀ coiso₀) (V * V₀ᴴ)) ∧
        ((leftRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
          X.keep X.finite (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
            X.keep X.finite X.colL) V iso coiso).Moved
          (leftRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right X.conjK
            X.keep X.finite (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
              X.keep X.finite X.colL) V₀ iso₀ coiso₀) (V * V₀ᴴ)) := by
      intro V V₀ iso coiso iso₀ coiso₀
      exact ⟨⟨change_iso V V₀ iso coiso₀, change_coiso V V₀ coiso iso₀,
          fun c => transportCodePassage_change _ _ iso₀ _, fun c => transportCodePassage_change_star _ _ iso₀ _,
          fun x => unitaryConj_change _ _ iso₀ _, fun x => unitaryConj_change_star _ _ iso₀ _⟩,
        ⟨change_iso V V₀ iso coiso₀, change_coiso V V₀ coiso iso₀,
          fun c => transportCodePassage_change _ _ iso₀ _, fun c => transportCodePassage_change_star _ _ iso₀ _,
          fun x => unitaryConj_change _ _ iso₀ _, fun x => unitaryConj_change_star _ _ iso₀ _⟩⟩
    by_cases hR : n = E.letterCount + 1
    · have hR₀ : n = E₀.letterCount + 1 := hR
      rw [dite_eq_left hR, dite_eq_left hR₀]
      exact (m _ _ (physicalChange_iso _) (physicalChange_coiso _) (physicalChange_iso _)
        (physicalChange_coiso _)).1.cast rfl rfl _ _
    · have hR₀ : n ≠ E₀.letterCount + 1 := hR
      rw [dite_eq_right hR, dite_eq_right hR₀]
      exact (m _ _ (physicalChange_iso _) (physicalChange_coiso _) (physicalChange_iso _)
        (physicalChange_coiso _)).2.cast rfl rfl _ _

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- **The change between two choices of coordinates of a letter is `J_kᴴ J⁰_k`** (Theorem 14.1): the two changes
`Jᴴ K` and `J⁰ᴴ K` from the chart `K` of the packet, whose range is that of `J`, compose to `Jᴴ J⁰`. -/
theorem letterChange_mul_conjTranspose (k : EntranceTableKey D period phasePeriod DL DR) :
    letterChange E k * (letterChange E₀ k)ᴴ = (letterJ E k)ᴴ * letterJ E₀ k := by
  have hK : (E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart *
      ((E₀.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ = (E.J k)ᴴ * E₀.J k := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (entranceTableSegment D DL DR C k).packet.cut.chart, ← E.range k, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, E.iso k, Matrix.one_mul]
  have l : letterChange E k * (letterChange E₀ k)ᴴ =
      ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart *
        ((E₀.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)ᴴ).submatrix (letterCoordEquiv E k)
          (letterCoordEquiv E₀ k) := by
    rw [letterChange, letterChange, Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  have r : (letterJ E k)ᴴ * letterJ E₀ k =
      ((E.J k)ᴴ * E₀.J k).submatrix (letterCoordEquiv E k) (letterCoordEquiv E₀ k) := by
    rw [letterJ, letterJ, Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  rw [l, r, hK]

/-- **The change of coordinates of a letter of the typed datum between two choices of letters**: that of its name, its
conjugate on the dual orientation. -/
def letterMoveAt (j : Fin (2 * (typedNames (ClassVariant D DL DR C) (tableNames DL C)).length)) :
    Matrix (Fin (typedDimOf (tableDimAt E) (typedNames (ClassVariant D DL DR C) (tableNames DL C))[nameOf j]))
      (Fin (typedDimOf (tableDimAt E₀) (typedNames (ClassVariant D DL DR C) (tableNames DL C))[nameOf j])) ℂ :=
  cond (orientOf j)
    ((nameMoveAt E E₀ _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _))).map star)
    (nameMoveAt E E₀ _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)))

/-- **The typed names of the table in two choices of letters** (for Lemma 14.32): the typed name in the coordinates
of `E` is that in the coordinates of `E₀` moved by the change of its name, its conjugate on the dual orientation. -/
theorem typedNameCarriersAt_moved (i : Fin (typedNames (ClassVariant D DL DR C) (tableNames DL C)).length) :
    (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (tableNameSort DL C)
        (labelledNameAt X E) i).Moved
      (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (tableNameSort DL C)
        (labelledNameAt X E₀) i)
      (fun o => cond o
        ((nameMoveAt E E₀ _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _))).map star)
        (nameMoveAt E E₀ _ (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem _)))) :=
  (labelledNameAt_moved X E E₀ _ _).typed _

variable {K' : Type} [Field K'] {e : K' →+* ℂ} (cps : ℕ) (cw : Fin cps → Word × Word)
  (ct : Fin cps → List ℕ → List ℕ → K') (ta : ∀ x, IsAlgebraic ℚ (e x)) {K₀ : Type} [Field K₀] {e₀ : K₀ →+* ℂ}
  (cps₀ : ℕ) (cw₀ : Fin cps₀ → Word × Word) (ct₀ : Fin cps₀ → List ℕ → List ℕ → K₀) (ta₀ : ∀ x, IsAlgebraic ℚ (e₀ x))

/-- **The letter lines of the typed datum in two choices of letters** (for Lemma 14.32): letter lines of the
typed datum in the coordinates of `E₀`, moved by the changes of coordinates of the letters, are letter lines of the
typed datum in the coordinates of `E`, with any coupons, and their entries lie in every subring containing those of the
first lines and of the changes. -/
theorem typedDatumAt_exists_movedLines (U : (typedDatumAt X E₀ cps₀ cw₀ ct₀ ta₀).complexData.ReferenceUnits)
    (M : (typedDatumAt X E₀ cps₀ cw₀ ct₀ ta₀).complexData.LetterLines U) (S : Subring ℂ)
    (hM : ∀ z ∈ ComplexRecordData.moritaEntries U M, z ∈ S) (hW : ∀ j p q, letterMoveAt E E₀ j p q ∈ S)
    (alg : ∀ j p q, letterMoveAt E E₀ j p q ∈ ComplexRecordData.algebraicImage) :
    ∃ (U' : (typedDatumAt X E cps cw ct ta).complexData.ReferenceUnits)
      (M' : (typedDatumAt X E cps cw ct ta).complexData.LetterLines U'),
        ∀ z ∈ ComplexRecordData.moritaEntries U' M', z ∈ S :=
  oldFrameDatumAt_exists_movedLines (routeResolution X)
    (2 * (typedNames (ClassVariant D DL DR C) (tableNames DL C)).length) dualAt
    (typedDatumAt X E cps cw ct ta).inputs (typedDatumAt X E₀ cps₀ cw₀ ct₀ ta₀).inputs
    (typedDatumAt X E cps cw ct ta).letterReader (typedDatumAt X E₀ cps₀ cw₀ ct₀ ta₀).letterReader (routeRoot X)
    (routeReading X) (letterMoveAt E E₀) (fun j => (typedNameCarriersAt_moved X E E₀ (nameOf j)).iso (orientOf j))
    (fun j => (typedNameCarriersAt_moved X E E₀ (nameOf j)).coiso (orientOf j))
    (fun j c => (typedNameCarriersAt_moved X E E₀ (nameOf j)).carrier (orientOf j) c)
    (fun j => (typedNameCarriersAt_moved X E E₀ (nameOf j)).sort (orientOf j))
    (fun j x => (typedNameCarriersAt_moved X E E₀ (nameOf j)).reader (orientOf j) x) alg U M S hM hW

end Names

end SymPlGH.Record.Direct
