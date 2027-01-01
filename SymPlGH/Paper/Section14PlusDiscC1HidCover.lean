module

public import SymPlGH.Paper.Section14PlusDiscC1ItemsPlus

/-!
# The hidden readers of the local tensor of a key of Rule 1 are turns (proof of Lemma 14.36)

A coordinate of reader kind is the slot of a reader (`mem_readSlots_of_kindAt`) and is not fixed by consistency
(`kindAt_ne_reader_of_freeCoord`). So, when every coordinate of the expansion is a variable of the text, a turn
coordinate off the colour turns, fixed by consistency, or the slot of a reader at a colour turn
(`plusColourCoords_cover`), every hidden reader of the local tensor of a key of Rule 1 that the colour summands do not
replace is a turn coordinate off the colour turns: it is listed by the turns `c1HidTurns` of the key
(`c1HidTurns_cover`, the fact `hcov` of `c1DecodeHyp_plusLab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

section Kinds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n}

/-- **A coordinate of reader kind is the slot of a reader.** -/
theorem mem_readSlots_of_kindAt : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (x : Fin RD.letters),
    TL.kindAt ρ e j = .reader x → j ∈ readSlots e
  | _, _, _, .coupon _, j, _, h => by
      unfold LiftedLetters.kindAt at h
      rcases j with _ | j <;> simp [LiftedLetters.liftKinds] at h
  | _, _, _, .id _, j, _, h => by
      unfold LiftedLetters.kindAt at h
      rcases j with _ | j <;> simp [LiftedLetters.liftKinds] at h
  | _, _, _, .read _, j, _, h => by
      unfold LiftedLetters.kindAt at h
      rcases j with _ | _ | j <;> simp [LiftedLetters.liftKinds, readSlots] at h ⊢
  | ρ, _, _, .comp f g, j, x, h => by
      rcases j with _ | j
      · unfold LiftedLetters.kindAt at h
        simp [LiftedLetters.liftKinds] at h
      · simp only [readSlots, List.mem_append, List.mem_map]
        by_cases hj : j < Expr.arity f
        · rw [TL.kindAt_comp_left ρ f g j hj] at h
          exact Or.inl ⟨j, mem_readSlots_of_kindAt ρ f j x h, rfl⟩
        · rw [TL.kindAt_comp_right ρ f g j (by omega)] at h
          exact Or.inr ⟨j - Expr.arity f, mem_readSlots_of_kindAt ρ g _ x h, by omega⟩
  | ρ, _, _, .tensor (v' := v') f g, j, x, h => by
      rcases j with _ | j
      · unfold LiftedLetters.kindAt at h
        simp [LiftedLetters.liftKinds] at h
      · simp only [readSlots, List.mem_append, List.mem_map]
        by_cases hj : j < Expr.arity f
        · rw [TL.kindAt_tensor_left ρ f g j hj] at h
          exact Or.inl ⟨j, mem_readSlots_of_kindAt (leftLift TL.σ v' ρ) f j x h, rfl⟩
        · rw [TL.kindAt_tensor_right ρ f g j (by omega)] at h
          exact Or.inr ⟨j - Expr.arity f, mem_readSlots_of_kindAt ρ g _ x h, by omega⟩

variable {laws : RD.Laws} {mat : ∀ k, Matrix (WordIdx TL.dim (S.output k)) (WordIdx TL.dim (S.input k)) L.K}
  {A : H → Matrix RD.Reg RD.Reg L.K}

/-- **A coordinate fixed by consistency is not of reader kind.** -/
theorem kindAt_ne_reader_of_freeCoord : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ),
    TL.FreeCoord laws mat A ρ e j → ∀ x, TL.kindAt ρ e j ≠ .reader x
  | _, _, _, .coupon _, _, h, x, hk => by
      obtain ⟨rfl, -⟩ := h
      unfold LiftedLetters.kindAt at hk
      simp [LiftedLetters.liftKinds] at hk
  | _, _, _, .id _, _, h, x, hk => by
      subst h
      unfold LiftedLetters.kindAt at hk
      simp [LiftedLetters.liftKinds] at hk
  | _, _, _, .read _, _, h, x, hk => by
      subst h
      unfold LiftedLetters.kindAt at hk
      simp [LiftedLetters.liftKinds] at hk
  | ρ, _, _, .comp f g, j, h, x, hk => by
      rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
      · unfold LiftedLetters.kindAt at hk
        simp [LiftedLetters.liftKinds] at hk
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [TL.kindAt_comp_left ρ f g j' (by omega)] at hk
        exact kindAt_ne_reader_of_freeCoord ρ f j' (by simpa using h3) x hk
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [TL.kindAt_comp_right ρ f g j' (by omega)] at hk
        exact kindAt_ne_reader_of_freeCoord ρ g _ (by simpa [Nat.add_sub_cancel] using h3) x hk
  | ρ, _, _, .tensor (v' := v') f g, j, h, x, hk => by
      rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
      · unfold LiftedLetters.kindAt at hk
        simp [LiftedLetters.liftKinds] at hk
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [TL.kindAt_tensor_left ρ f g j' (by omega)] at hk
        exact kindAt_ne_reader_of_freeCoord (leftLift TL.σ v' ρ) f j' (by simpa using h3) x hk
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [TL.kindAt_tensor_right ρ f g j' (by omega)] at hk
        exact kindAt_ne_reader_of_freeCoord ρ g _ (by simpa [Nat.add_sub_cancel] using h3) x hk

end Kinds

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The untyped datum. -/
local notation "𝐔" => plusRD X R ex
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}



/-- **The turns of the local tensor of a key of Rule 1**: the indices of the turn coordinates `wc` in the coordinates
`o + 1, …, o + len` of the local tensor, off the colour turns `cq`. -/
def c1HidTurns (wc : List ℕ) (cq : ℕ → Bool) (o len : ℕ) : List ℕ :=
  (List.range wc.length).filter fun m =>
    decide (o + 1 ≤ wc.getD m 0 ∧ wc.getD m 0 < o + 1 + len ∧ cq (wc.getD m 0) = false)

/-- **Every hidden reader of the local tensor of a key of Rule 1 that the colour summands do not replace is a listed
turn** (the fact `hcov` of `c1DecodeHyp_plusLab`): when every coordinate of the expansion is a variable of the text, a
turn coordinate off the colour turns, fixed by consistency, or the slot of a reader at a colour turn
(`plusColourCoords_cover`), and the readers of the key are replaced at the colour turns `cq` shifted to its
coordinates. -/
theorem c1HidTurns_cover (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r') (cq Q : ℕ → Bool)
    (hQ : ∀ i, Q i = cq (i + o)) (wc : List ℕ)
    (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim ((𝐔).signature.output k)) (WordIdx (𝐓𝐋𝐔).dim ((𝐔).signature.input k))
      (routeLetters X).K.K)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
      (routeLetters X).K.K)
    (hcq : ∀ j, j < Expr.arity E → (j ∈ ps ∨ (j ∈ wc ∧ cq j = false)) ∨
      (𝐓𝐋𝐔).FreeCoord (plusTD_laws X R ex) mat A 1 E j ∨ DropSlot cq E j) :
    ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i → (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) →
        ∃ m ∈ c1HidTurns wc cq o (Expr.arity eΛ₀), wc.getD m 0 = i + 1 + o := by
  intro i hi hd hnv ⟨x, hx⟩
  have hle := hD.arity_le
  have hlt : i + 1 + o < Expr.arity E := by
    change o + (1 + Expr.arity eΛ₀ + Expr.arity eb₀) ≤ _ at hle
    omega
  have hk : (𝐓𝐋𝐔).kindAt r' eΛ₀ i = .reader x := by
    have h1 := DiscAt.kindAt (𝐓𝐋𝐔) hD (i + 1) (by change i + 1 < 1 + Expr.arity eΛ₀ + Expr.arity eb₀; omega)
    rw [(𝐓𝐋𝐔).kindAt_comp_left r' eΛ₀ eb₀ i hi] at h1
    rw [← h1]
    exact hx
  rcases hcq (i + 1 + o) hlt with (hps | ⟨hw, hc⟩) | hf | hdr
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hps
    exact absurd hj (hnv j)
  · refine ⟨wc.idxOf (i + 1 + o), ?_, ?_⟩
    · have hm : wc.idxOf (i + 1 + o) < wc.length := List.idxOf_lt_length_iff.mpr hw
      have hg : wc.getD (wc.idxOf (i + 1 + o)) 0 = i + 1 + o := by
        rw [List.getD_eq_getElem _ _ hm, List.getElem_idxOf]
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hm, ?_⟩
      rw [hg]
      simp only [decide_eq_true_eq]
      exact ⟨by omega, by omega, hc⟩
    · rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hw), List.getElem_idxOf]
  · exact absurd hx (kindAt_ne_reader_of_freeCoord (𝐓𝐋𝐔) 1 E _ hf x)
  · have hc := DropSlot.mem cq E _ hdr
    have hr := mem_readSlots_of_kindAt (𝐓𝐋𝐔) r' eΛ₀ i x hk
    have hQ1 : (fun i => Q (i + 1)) i = false := by
      by_contra h'
      exact hd (dropSlot_of_mem_readSlots _ eΛ₀ i hr (by simpa using h'))
    simp only [hQ, Nat.add_assoc] at hQ1
    rw [show i + 1 + o = i + (1 + o) by omega] at hc
    rw [hQ1] at hc
    cases hc

end SymPlGH.Paper.Section14Record
