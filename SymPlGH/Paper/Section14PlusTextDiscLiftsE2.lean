module

public import SymPlGH.Paper.Section14PlusTextDiscRunE2
public import SymPlGH.Paper.Section14PlusLiftKindsClass
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Paper.Section14Names
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts

/-!
# E2 for the bridge with the permutations of the lifts (Lemma 14.36, with (NR4))

For the bridge read through the keys with the permutations of the lifts of the keyed variables (`plusRunBridgeL`):

* `liftKinds_getElem?_coordLift`, `kindAt_of_kindIdx`: the kind at the lifts of a coordinate is read off its kind
  index and the lift of its node (`coordLift`);
* `coordCoupon_of_kindIdx_reader`: a reader coordinate carries no coupon;
* `kindBlocks_reader_twist`: the block of a reader moved by a permutation of the slots that sends the slots read by the
  reader `i` of one letter to those read by the reader `i` of another letter with as many readers, decodes at the
  other letter to the same code;
* `plusVarWidth_of_kindIdx`: variables with the same kind index have the same width;
* `plusRunBridgeL_compat`: at the keyed variables with the same kind index, the permutations of the lifts move the
  blocks with their codes: at a reader by (NR4) (`names_N4`), at an occurrence as the identity;
* `kindBlocks_reader_map`, `ReaderPairOK`, `keyBridgeL_compat_reader`, `keyBridgeL_compat_pair`: keyed readers of
  different letters whose slots correspond under the permutations of the lifts;
* `plusRunBridgeL_e2_of_kindIdx`, `plusRunBridgeL_e2_of_pairs`: E2 for `plusRunBridgeL` from E1, the keyed pairs
  (the same kind index, or corresponding readers), the conditions on the slots `fill z` and the names forced by the
  run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

/-! ## Kinds and coupons at the coordinates -/

section Generic

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}

/-- **The kinds at the lifts are read off the kind indices and the lifts of the nodes.** -/
theorem liftKinds_getElem?_coordLift : ∀ {u v : List (Fin n)} (e : Expr S u v) (ρ : H) (p : ℕ),
    (T.liftKinds ρ e)[p]? = ((Expr.kindIdx e)[p]?).map fun t => liftShapeOf T t (coordLift T.σ ρ e p)
  | _, _, .coupon _, ρ, p => by
      rcases p with _ | p <;> rfl
  | _, _, .id _, ρ, p => by
      rcases p with _ | p <;> rfl
  | _, _, .read a, ρ, p => by
      rcases p with _ | _ | p <;> rfl
  | _, _, .comp f g, ρ, p => by
      rcases p with _ | p
      · rfl
      · simp only [LiftedLetters.liftKinds, Expr.kindIdx, List.getElem?_cons_succ]
        change _ = Option.map _ _
        by_cases hp : p < Expr.arity f
        · have h1 : p < (T.liftKinds ρ f).length := by rw [T.length_liftKinds]; exact hp
          have h2 : p < (Expr.kindIdx f).length := by rw [Expr.length_kindIdx]; exact hp
          rw [List.getElem?_append_left h1, List.getElem?_append_left h2, liftKinds_getElem?_coordLift f ρ p]
          simp only [coordLift, if_pos hp]
        · have h1 : (T.liftKinds ρ f).length ≤ p := by rw [T.length_liftKinds]; omega
          have h2 : (Expr.kindIdx f).length ≤ p := by rw [Expr.length_kindIdx]; omega
          rw [List.getElem?_append_right h1, List.getElem?_append_right h2, T.length_liftKinds,
            Expr.length_kindIdx, liftKinds_getElem?_coordLift g ρ (p - Expr.arity f)]
          simp only [coordLift, if_neg hp]
  | _, _, .tensor (v' := v') f g, ρ, p => by
      rcases p with _ | p
      · rfl
      · simp only [LiftedLetters.liftKinds, Expr.kindIdx, List.getElem?_cons_succ]
        change _ = Option.map _ _
        by_cases hp : p < Expr.arity f
        · have h1 : p < (T.liftKinds (leftLift T.σ v' ρ) f).length := by
            rw [T.length_liftKinds]; exact hp
          have h2 : p < (Expr.kindIdx f).length := by rw [Expr.length_kindIdx]; exact hp
          rw [List.getElem?_append_left h1, List.getElem?_append_left h2,
            liftKinds_getElem?_coordLift f (leftLift T.σ v' ρ) p]
          simp only [coordLift, if_pos hp]
        · have h1 : (T.liftKinds (leftLift T.σ v' ρ) f).length ≤ p := by
            rw [T.length_liftKinds]; omega
          have h2 : (Expr.kindIdx f).length ≤ p := by rw [Expr.length_kindIdx]; omega
          rw [List.getElem?_append_right h1, List.getElem?_append_right h2, T.length_liftKinds,
            Expr.length_kindIdx, liftKinds_getElem?_coordLift g ρ (p - Expr.arity f)]
          simp only [coordLift, if_neg hp]

/-- **The kind at the lifts of a coordinate of a closed expression** from its kind index and the lift of its node. -/
theorem kindAt_of_kindIdx {E : Expr S [] []} {j : ℕ} {t : Fin (n + 1)} (h : (Expr.kindIdx E)[j]? = some t) :
    T.kindAt 1 E j = liftShapeOf T t (coordLift T.σ 1 E j) := by
  unfold LiftedLetters.kindAt
  rw [List.getD_eq_getElem?_getD, liftKinds_getElem?_coordLift T E 1 j, h]
  rfl

/-- **A reader coordinate carries no coupon.** -/
theorem coordCoupon_of_kindIdx_reader : ∀ {u v : List (Fin n)} (e : Expr S u v) (p : ℕ) (a : Fin n),
    (Expr.kindIdx e)[p]? = some a.succ → Expr.coordCoupon e p = none
  | _, _, .coupon _, p, a, h => by
      rcases p with _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · rfl
  | _, _, .id _, p, a, h => by
      rcases p with _ | p <;> rfl
  | _, _, .read _, p, a, h => by
      rcases p with _ | p <;> rfl
  | _, _, .comp f g, p, a, h => by
      rcases p with _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.coordCoupon]
        by_cases hp : p < Expr.arity f
        · rw [if_pos hp]
          rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
          exact coordCoupon_of_kindIdx_reader f p a h
        · rw [if_neg hp]
          rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
          exact coordCoupon_of_kindIdx_reader g _ a h
  | _, _, .tensor f g, p, a, h => by
      rcases p with _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.coordCoupon]
        by_cases hp : p < Expr.arity f
        · rw [if_pos hp]
          rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
          exact coordCoupon_of_kindIdx_reader f p a h
        · rw [if_neg hp]
          rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
          exact coordCoupon_of_kindIdx_reader g _ a h

end Generic

/-! ## The block of a reader under a permutation of the slots -/

section ReaderTwist

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} [R.PrincipalReaders] (laws : R.Laws) {d : ℕ}
  (code : R.Perms ↪ Fin d)

/-- **The block of a reader moved by a permutation of the slots decodes at another letter to the same code**, when
the permutation sends the slot read by the reader `i` of the first letter to the slot read by the reader `i` of the
second, which has as many readers. -/
theorem kindBlocks_reader_twist {κT κD : Fin (R.letters + 1)} {xT xD : Fin R.letters}
    (hT : Expr.kindShape κT = .reader xT) (hD : Expr.kindShape κD = .reader xD)
    (hcount : R.readerCount xD = R.readerCount xT) (P : Equiv.Perm (Σ s, Fin (R.slots s)))
    (hP : ∀ i : Fin (R.readerCount xT), P ⟨R.letterSort xT, R.readerSlot xT i⟩ =
      ⟨R.letterSort xD, R.readerSlot xD (Fin.cast hcount.symm i)⟩)
    (hw : (RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κD =
      (RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κT) (c : Fin d)
    (b : Fin ((RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κT) → Fin R.slotWidth)
    (h : (RecordCodeLegs.ofSlots R (le_refl _) laws).kindBlocks code κT c = some b) :
    (RecordCodeLegs.ofSlots R (le_refl _) laws).kindBlocks code κD c =
      some (fun k => (Fintype.equivFin (Σ s, Fin (R.slots s))).permCongr P (b (Fin.cast hw k))) := by
  revert h
  revert b
  revert hw
  unfold RecordCodeLegs.kindWidth RecordCodeLegs.kindBlocks
  rw [hT, hD]
  intro hw b h
  by_cases hc : c.val < R.readerCount xT
  · rw [ofSlots_atomBlock_principal (le_refl _) laws code xT c hc] at h
    have hb := Option.some.inj h
    subst hb
    rw [ofSlots_atomBlock_principal (le_refl _) laws code xD c (hcount ▸ hc)]
    refine congrArg some (funext fun k => ?_)
    have e1 : ∀ y : Fin R.slotWidth, Fin.castLE (le_refl R.slotWidth) y = y := fun y => Fin.ext rfl
    simp only [e1]
    unfold RecordDatum.globalSlot
    erw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hP ⟨c.val, hc⟩]
    rfl
  · exfalso
    change (if hc' : c.val < R.readerCount xT then
      some ((RecordCodeLegs.ofSlots R (le_refl _) laws).rdBlock xT ⟨c.val, hc'⟩) else none) = some b at h
    rw [dif_neg hc] at h
    exact absurd h (by simp)

/-- **The block of a reader moved leg by leg by maps of the slots decodes at another letter to the same code**, when
each map sends the slot read by the reader `i` of the first letter to the slot read by the reader `i` of the second,
which has as many readers. -/
theorem kindBlocks_reader_map {κT κD : Fin (R.letters + 1)} {xT xD : Fin R.letters}
    (hT : Expr.kindShape κT = .reader xT) (hD : Expr.kindShape κD = .reader xD)
    (hcount : R.readerCount xD = R.readerCount xT)
    (σ : Fin ((RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κD) → Fin R.slotWidth → Fin R.slotWidth)
    (hσ : ∀ (i : Fin (R.readerCount xT)) k, σ k (R.globalSlot ⟨R.letterSort xT, R.readerSlot xT i⟩) =
      R.globalSlot ⟨R.letterSort xD, R.readerSlot xD (Fin.cast hcount.symm i)⟩)
    (hw : (RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κD =
      (RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κT) (c : Fin d)
    (b : Fin ((RecordCodeLegs.ofSlots R (le_refl _) laws).kindWidth κT) → Fin R.slotWidth)
    (h : (RecordCodeLegs.ofSlots R (le_refl _) laws).kindBlocks code κT c = some b) :
    (RecordCodeLegs.ofSlots R (le_refl _) laws).kindBlocks code κD c = some (fun k => σ k (b (Fin.cast hw k))) := by
  revert h
  revert b
  revert hw
  revert hσ
  revert σ
  unfold RecordCodeLegs.kindWidth RecordCodeLegs.kindBlocks
  rw [hT, hD]
  intro σ hσ hw b h
  by_cases hc : c.val < R.readerCount xT
  · rw [ofSlots_atomBlock_principal (le_refl _) laws code xT c hc] at h
    have hb := Option.some.inj h
    subst hb
    rw [ofSlots_atomBlock_principal (le_refl _) laws code xD c (hcount ▸ hc)]
    refine congrArg some (funext fun k => ?_)
    have e1 : ∀ y : Fin R.slotWidth, Fin.castLE (le_refl R.slotWidth) y = y := fun y => Fin.ext rfl
    simp only [e1]
    rw [hσ ⟨c.val, hc⟩ k]
    rfl
  · exfalso
    change (if hc' : c.val < R.readerCount xT then
      some ((RecordCodeLegs.ofSlots R (le_refl _) laws).rdBlock xT ⟨c.val, hc'⟩) else none) = some b at h
    rw [dif_neg hc] at h
    exact absurd h (by simp)

end ReaderTwist

/-! ## At the expansion -/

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

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

/-- **The width of a variable is the width of its kind at the lifts.** -/
theorem plusVarWidth_eq_legWidth {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (v : Fin ps.length) :
    plusVarWidth hE v = (𝐂𝐋).legWidth ((𝐓𝐋𝐔).kindAt 1 E (ps.get v)) := by
  rw [← plusText_liftKindAt_select hE v]
  exact (𝐓𝐋𝐔).textWidth_eq (plusTD_laws X R ex) (le_refl _) E _ v

/-- The width of a kind at the lifts read off a kind index is read off the index alone. -/
theorem legWidth_liftShapeOf (t : Fin ((plusRD X R ex).letters + 1)) (ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐂𝐋).legWidth (liftShapeOf (𝐓𝐋𝐔) t ρ) = (𝐂𝐋).legWidth (liftShapeOf (𝐓𝐋𝐔) t ρ') := by
  refine Fin.cases ?_ (fun a => ?_) t
  · rfl
  · exact (RecordDatum.PrincipalReaders.onPrincipal (R := plusTDatum X R ex)
      ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] ρ) a)).length_w.trans
      (RecordDatum.PrincipalReaders.onPrincipal (R := plusTDatum X R ex)
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] ρ') a)).length_w.symm

/-- **Variables with the same kind index have the same width.** -/
theorem plusVarWidth_of_kindIdx {v : Fin psD.length} {v' : Fin psT.length}
    (htok : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']?) :
    plusVarWidth hD v = plusVarWidth hT v' := by
  rw [plusVarWidth_eq_legWidth hD, plusVarWidth_eq_legWidth hT]
  have hlt : psT.get v' < Expr.arity ET :=
    (CExpr.expandVars_spec (plusX X R ex) wsT cT hT).2 _ (List.get_mem psT v')
  have hlen : psT.get v' < (Expr.kindIdx ET).length := by rw [Expr.length_kindIdx]; exact hlt
  obtain ⟨t, ht⟩ : ∃ t, (Expr.kindIdx ET)[psT.get v']? = some t := ⟨_, List.getElem?_eq_getElem hlen⟩
  rw [kindAt_of_kindIdx (𝐓𝐋𝐔) (htok.trans ht), kindAt_of_kindIdx (𝐓𝐋𝐔) ht]
  exact legWidth_liftShapeOf t _ _

/-- **Variables whose kind indices are both readers have the same width** (one leg each). -/
theorem plusVarWidth_of_readers {v : Fin psD.length} {v' : Fin psT.length} {aD aT : Fin (plusRD X R ex).letters}
    (hd : (Expr.kindIdx ED)[psD.get v]? = some aD.succ) (ht : (Expr.kindIdx ET)[psT.get v']? = some aT.succ) :
    plusVarWidth hD v = plusVarWidth hT v' := by
  rw [plusVarWidth_eq_legWidth hD, plusVarWidth_eq_legWidth hT, kindAt_of_kindIdx (𝐓𝐋𝐔) hd,
    kindAt_of_kindIdx (𝐓𝐋𝐔) ht]
  exact (RecordDatum.PrincipalReaders.onPrincipal (R := plusTDatum X R ex)
      ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))) aD)).length_w.trans
    (RecordDatum.PrincipalReaders.onPrincipal (R := plusTDatum X R ex)
      ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT)).length_w.symm

/-- **A keyed pair of reader variables whose slots correspond under the permutations of the lifts**: reader kind
indices at both, as many readers at the two typed letters, and at every position of the block of `D` the permutation
of the lifts sends the slot read by the reader `i` of `T` to the slot read by the reader `i` of `D`. -/
def ReaderPairOK (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (v : Fin psD.length) (v' : Fin psT.length) : Prop :=
  ∃ aD aT : Fin (plusRD X R ex).letters, (Expr.kindIdx ED)[psD.get v]? = some aD.succ ∧
    (Expr.kindIdx ET)[psT.get v']? = some aT.succ ∧
    ∃ hcount : (plusTDatum X R ex).readerCount
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))) aD) =
      (plusTDatum X R ex).readerCount
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT),
    ∀ (i : Fin ((plusTDatum X R ex).readerCount
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT)))
      (k : Fin (plusVarWidth hD v)),
      keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, k⟩)
          ((plusTDatum X R ex).globalSlot
            ⟨(plusTDatum X R ex).letterSort
                ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT),
              (plusTDatum X R ex).readerSlot
                ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT) i⟩) =
        (plusTDatum X R ex).globalSlot
          ⟨(plusTDatum X R ex).letterSort
              ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))) aD),
            (plusTDatum X R ex).readerSlot
              ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))) aD)
              (Fin.cast hcount.symm i)⟩

/-- The width of a keyed pair with the same kind index or corresponding readers. -/
theorem plusVarWidth_of_pair {v : Fin psD.length} {v' : Fin psT.length}
    (h : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v') :
    plusVarWidth hD v = plusVarWidth hT v' := by
  rcases h with h | ⟨aD, aT, hd, ht, -⟩
  · exact plusVarWidth_of_kindIdx h
  · exact plusVarWidth_of_readers hd ht

/-- At a position in the block of a keyed variable of `D` at a coupon coordinate, the permutation of the lifts is the
identity. -/
theorem keySlotPerm_of_coupon {v : Fin psD.length} (hc : (Expr.coordCoupon ED (psD.get v)).isSome)
    (i : Fin (plusVarWidth hD v)) : keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩) = 1 := by
  unfold keySlotPerm
  simp only [Equiv.symm_apply_apply]
  split
  · have hn : Expr.coordCoupon ED psD[v.val] ≠ none := by
      rw [← List.get_eq_getElem]
      intro h
      rw [h] at hc
      exact absurd hc (by simp)
    simp [hn]
  · rfl

/-- At a position in the block of a keyed reader variable of `D`, the permutation of the lifts is the copy permutation
of the difference of the lifts of the two nodes. -/
theorem keySlotPerm_of_reader {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v') (hc : Expr.coordCoupon ED (psD.get v) = none)
    (i : Fin (plusVarWidth hD v)) :
    keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩) =
      (Fintype.equivFin (Σ s, Fin ((plusTDatum X R ex).slots s))).permCongr
        (plusTau X R ex ((coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))⁻¹ * coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) := by
  unfold keySlotPerm
  simp only [Equiv.symm_apply_apply]
  split
  · rename_i w h
    rw [hv] at h
    cases h
    rw [List.get_eq_getElem] at hc
    simp [hc]
    rfl
  · rename_i h
    rw [hv] at h
    cases h

/-- The kind index of a variable of a closed text exists. -/
theorem exists_kindIdx {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (v : Fin ps.length) :
    ∃ t, (Expr.kindIdx E)[ps.get v]? = some t := by
  have hlt : ps.get v < Expr.arity E := (CExpr.expandVars_spec (plusX X R ex) ws c hE).2 _ (List.get_mem ps v)
  exact ⟨_, List.getElem?_eq_getElem (by rw [Expr.length_kindIdx]; exact hlt)⟩

/-- **At a keyed pair of variables with the same kind index, the permutations of the lifts move the blocks with their
codes**: at a reader by (NR4), the copy permutation of the difference of the lifts sending the slot read by the reader
of `T` to the slot read by the same reader at the lift of `D`; at an occurrence as the identity. -/
theorem keyBridgeL_compat_eq
    (v : Fin psD.length) (v' : Fin psT.length) (hv : keyVarMap (psT := psT) keysT keysD v = some v')
    (htp : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']?)
    (c : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth)
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex
          (keyCodePerm (X := X) (R := R) (ex := ex) psD v c) =
      some (fun i => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩)
        (b (Fin.cast (plusVarWidth_of_kindIdx (htp)) i))) := by
  obtain ⟨t, ht⟩ := exists_kindIdx hT v'
  have hd : (Expr.kindIdx ED)[psD.get v]? = some t := (htp).trans ht
  have kT := kindAt_of_kindIdx (𝐓𝐋𝐔) ht
  have kD := kindAt_of_kindIdx (𝐓𝐋𝐔) hd
  revert hd ht kT kD
  refine Fin.cases ?_ (fun a => ?_) t
  · intro ht hd kT kD
    have hperm : (𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v) = .perm := by
      rw [plusText_liftKindAt_select, kD]
      rfl
    set f := Fintype.equivFin ((𝐓𝐋𝐔).OccVar ED (CExpr.selectOf (plusX X R ex) wsD hD)) ⟨v, hperm⟩ with hf
    have hidx : (𝐓𝐋𝐔).occIdx ED (CExpr.selectOf (plusX X R ex) wsD hD) f = v := by
      unfold LiftedLetters.occIdx
      rw [hf, Equiv.symm_apply_apply]
    have hcc := coordCoupon_occIdx (𝐓𝐋𝐔) (plusX X R ex) wsD (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD)
      (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) wsD g hg) hD f
    rw [hidx, CExpr.selectOf_apply] at hcc
    have hcs : (Expr.coordCoupon ED (psD.get v)).isSome := by rw [hcc]; rfl
    exact PlusTextBridge.keyCompat_of_kind (by rw [kD, kT]; rfl) _ (fun i => keySlotPerm_of_coupon hcs i) rfl c b h
  · intro ht hd kT kD
    have hcn := coordCoupon_of_kindIdx_reader ED (psD.get v) a hd
    set lT := coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') with hlT
    set lD := coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) with hlD
    have hκT : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lT) a) := by
      rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select, kT]
      rfl
    have hκD : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex =
        .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lD) a) := by
      rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select, kD]
      rfl
    have hcount : (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lD) a) =
        (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lT) a) :=
      ((𝐡𝐫) _ a).trans ((𝐡𝐫) _ a).symm
    have hlift : (leftLift (𝐓𝐋𝐔).σ [a] lD)⁻¹ * leftLift (𝐓𝐋𝐔).σ [a] lT = lD⁻¹ * lT := by
      simp only [leftLift]
      group
    have hP : ∀ i, plusTau X R ex (lD⁻¹ * lT)
        ⟨(plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lT) a),
          (plusTDatum X R ex).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lT) a) i⟩ =
        ⟨(plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lD) a),
          (plusTDatum X R ex).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] lD) a) (Fin.cast hcount.symm i)⟩ := by
      intro i
      rw [← hlift]
      exact SymPlGH.Paper.Names.names_N4 (plusSlotTwist X R ex) _ _ a i
    have key := kindBlocks_reader_twist (plusTD_laws X R ex) (textLabelCode (plusTDatum X R ex)) hκT hκD hcount
      (plusTau X R ex (lD⁻¹ * lT)) hP (plusVarWidth_of_kindIdx (htp)) c b h
    refine key.trans (congrArg some (funext fun i => ?_))
    rw [keySlotPerm_of_reader hv hcn i, ← hlD, ← hlT]
    rfl

/-- **At the keyed pairs, when keyed variables have the same kind index, the permutations of the lifts move the blocks
with their codes.** -/
theorem keyBridgeL_compat
    (htok : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']?)
    (v : Fin psD.length) (v' : Fin psT.length) (hv : keyVarMap (psT := psT) keysT keysD v = some v')
    (c : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth)
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex
          (keyCodePerm (X := X) (R := R) (ex := ex) psD v c) =
      some (fun i => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩)
        (b (Fin.cast (plusVarWidth_of_kindIdx (htok v v' hv)) i))) :=
  keyBridgeL_compat_eq v v' hv (htok v v' hv) c b h

/-- **At a keyed pair of corresponding readers the permutations of the lifts move the blocks with their codes.** -/
theorem keyBridgeL_compat_reader {v : Fin psD.length} {v' : Fin psT.length}
    (hpair : ReaderPairOK hT hD keysT keysD v v') (c : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth)
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex
          (keyCodePerm (X := X) (R := R) (ex := ex) psD v c) =
      some (fun i => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩)
        (b (Fin.cast (plusVarWidth_of_pair (Or.inr hpair)) i))) := by
  obtain ⟨aD, aT, hd, ht, hcount, hσ⟩ := hpair
  have hκT : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aT] (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v'))) aT) := by
    rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select, kindAt_of_kindIdx (𝐓𝐋𝐔) ht]
    rfl
  have hκD : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex =
      .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [aD] (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v))) aD) := by
    rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, plusText_liftKindAt_select, kindAt_of_kindIdx (𝐓𝐋𝐔) hd]
    rfl
  exact kindBlocks_reader_map (plusTD_laws X R ex) (textLabelCode (plusTDatum X R ex)) hκT hκD hcount
    (fun k => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, k⟩)) (fun i k => hσ i k)
    (plusVarWidth_of_readers hd ht) c b h

/-- **At every keyed pair with the same kind index or corresponding readers the permutations of the lifts move the
blocks with their codes.** -/
theorem keyBridgeL_compat_pair {v : Fin psD.length} {v' : Fin psT.length}
    (hv : keyVarMap (psT := psT) keysT keysD v = some v')
    (hpair : (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (c : Fin (textLabelCount (plusTDatum X R ex)))
    (b : Fin (plusVarWidth hT v') → Fin (plusTDatum X R ex).slotWidth)
    (h : (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 ET (CExpr.selectOf (plusX X R ex) wsT hT v')).kindIndex c = some b) :
    (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex
          (keyCodePerm (X := X) (R := R) (ex := ex) psD v c) =
      some (fun i => keySlotPerm hT hD keysT keysD (finSigmaFinEquiv ⟨v, i⟩)
        (b (Fin.cast (plusVarWidth_of_pair hpair) i))) := by
  rcases hpair with htp | hrp
  · exact keyBridgeL_compat_eq v v' hv htp c b h
  · exact keyBridgeL_compat_reader hrp c b h

section Run

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 1000000 in
/-- **E2 for the bridge from the expansion of a record to the disc of its root with the permutations of the lifts**
(`plusRunBridgeL`), from E1, the kind indices of the keyed variables (the same at the same key), the conditions on
the slots `fill z` at the variables of the disc with no key of the expansion, and the names forced by the run,
determined by the blocks at the variables with a key of the disc. -/
theorem plusRunBridgeL_e2_of_kindIdx (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode)
    (h1 : (plusRunBridgeL rotT rotD root t tD fill ok).E1 words)
    (htok : ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']?)
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (hdet : ∀ z z' : plusTextTupleOf t.hE, ok z → ok z' →
      (∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length), keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin t.ps.length, (∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v ≠ some v') →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (plusRunBridgeL rotT rotD root t tD fill ok).E2 words :=
  plusRunBridgeL_e2 rotT rotD root t tD fill ok words h1 (fun v v' hv => plusVarWidth_of_kindIdx (htok v v' hv))
    (fun v v' hv c b h => keyBridgeL_compat htok v v' hv c b h) hfill hdet

set_option maxHeartbeats 1000000 in
/-- **E2 for the bridge from the expansion of a record to the disc of its root with the permutations of the lifts**
(`plusRunBridgeL`), from E1, the keyed pairs (the same kind index, or readers whose slots correspond under the
permutations of the lifts, `ReaderPairOK`), the conditions on
the slots `fill z` at the variables of the disc with no key of the expansion, and the names forced by the run,
determined by the blocks at the variables with a key of the disc. -/
theorem plusRunBridgeL_e2_of_pairs (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode)
    (h1 : (plusRunBridgeL rotT rotD root t tD fill ok).E1 words)
    (hpair : ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
        ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
          (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v v')
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (hdet : ∀ z z' : plusTextTupleOf t.hE, ok z → ok z' →
      (∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length), keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin t.ps.length, (∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v ≠ some v') →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (plusRunBridgeL rotT rotD root t tD fill ok).E2 words :=
  plusRunBridgeL_e2 rotT rotD root t tD fill ok words h1 (fun v v' hv => plusVarWidth_of_pair (hpair v v' hv))
    (fun v v' hv c b h => keyBridgeL_compat_pair hv (hpair v v' hv) c b h) hfill hdet

end Run

end SymPlGH.Paper.Section14Record
