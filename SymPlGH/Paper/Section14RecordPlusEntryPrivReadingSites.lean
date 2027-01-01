module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLAlg
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafHalf

/-!
# The private reading at the island cores (Section 14.10; proof of Lemma 14.23)

The private reading is a reading of an island core at a right lift as soon as its tables ask their clauses on the
slots of the reading (`IslandSlots`); the readers of the decoders, the read caps of the rails and the identities ask
nothing. The one input that a clause sees is that of a leaf: a leaf of an island core reads, between the letters of
the rail, the reads of its decoder (`flowCL_leafPre`), so a clause of a leaf asks its diagonal against the variables of
the decoder only (`strandCompat_islandBody`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaf

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

theorem flowCL_tensor_eq (ρ : H) (f g : CExpr R₀.signature) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g) y t σ =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f (y.take (nVars f))
          (t.take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (y.drop (nVars f))
          (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f)) := rfl

theorem flowCL_comp_eq (ρ : H) (f g : CExpr R₀.signature) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp f g) y t σ =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (y.drop (nVars f))
        (t.drop (nTurns X ws letterCup f))
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
          (t.take (nTurns X ws letterCup f)) σ) := rfl

theorem flowCL_identity_eq (ρ : H) (q : ℕ × Bool) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.identity q) y t σ = σ := rfl

/-- **A decoder with no input reads its outputs but the last**: its output begins with the reads of its variables
after the occurrence. -/
theorem flowCL_decoder (kd : Fin R₀.signature.coupons) (r : ℕ) (hin : R₀.signature.input kd = [])
    {ρ : H} {y t : List (Fin d)} {σ : TSel R₀.readerCount} {tw : TSel R₀.readerCount}
    (htw : readsSel (R₀.signature.output kd).dropLast ((y.drop 1).take (R₀.signature.output kd).dropLast.length) =
      some tw) :
    tw <+: T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (decoderExpr kd r) y t σ := by
  unfold decoderExpr
  rw [hin]
  simp only [LiftedLetters.flowCL]
  have hn1 : nVars (CExpr.select (S := R₀.signature) ([] : List (Fin R₀.letters))) = 0 := rfl
  have hn2 : nVars (CExpr.occ (S := R₀.signature) kd) = 1 := rfl
  have hn3 : nVars (CExpr.select (S := R₀.signature) (R₀.signature.output kd).dropLast) =
      (R₀.signature.output kd).dropLast.length := by simp [nVars, CExpr.varKinds]
  simp only [hn1, hn2, hn3, List.drop_zero, htw, Option.map_some, Option.getD_some, List.append_assoc]
  exact List.prefix_append _ _

/-- **The enlarged leaf of a decoder before its table**: the rail beside the decoder with its rail cap,
between the identities of the strand; the enlarged leaf `decoderLeafC` is it followed by its table. -/
def decoderLeafPre {n : ℕ} {S : CouponSignature n} (kd : Fin S.coupons) (pV pw pe : ℕ × Bool) (pa : ℕ) : CExpr S :=
  .tensor (.identity pV) (.tensor (.comp (.tensor (decoderExpr kd pa) (.identity pV))
    (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))) (.identity (pa, false)))

theorem decoderLeafC_eq {n : ℕ} {S : CouponSignature n} (kd : Fin S.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ)
    (p₁ p₀ : ℕ × Bool) :
    decoderLeafC kd pV pw pe pa l p₁ p₀ = .comp (decoderLeafPre kd pV pw pe pa) (.table l p₁ p₀) := rfl

theorem nVars_decoderExpr {n : ℕ} {S : CouponSignature n} (kd : Fin S.coupons) (r : ℕ) (hin : S.input kd = []) :
    nVars (decoderExpr kd r) = 1 + (S.output kd).dropLast.length := by
  unfold decoderExpr
  simp [nVars, CExpr.varKinds, hin]
  omega

theorem nVars_decoderLeafPre {n : ℕ} {S : CouponSignature n} (kd : Fin S.coupons) (pV pw pe : ℕ × Bool) (pa : ℕ)
    (hin : S.input kd = []) : nVars (decoderLeafPre kd pV pw pe pa) = 1 + (S.output kd).dropLast.length := by
  unfold decoderLeafPre
  rw [← nVars_decoderExpr kd pa hin]
  simp [nVars, CExpr.varKinds]

variable (hactOne : ∀ t, act t 1 = 1)

include hactOne in
/-- **A leaf reads the reads of its decoder between the letters of the rail**: at the input of its table the letter
`j + 1` carries the read `j` of the decoder, the decoder having no input, the strand one letter, and the written word
of the leaf as many letters as the reads. -/
theorem flowCL_decoderLeafPre (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa : ℕ)
    (hin : R₀.signature.input kd = []) (haV : (portWordAt ws pV).length = 1)
    (hZ : (portWordAt ws pw).length = (R₀.signature.output kd).dropLast.length)
    (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount) (hσ : 1 ≤ σ.length) (tw : TSel R₀.readerCount)
    (htw : readsSel (R₀.signature.output kd).dropLast ((y.drop 1).take (R₀.signature.output kd).dropLast.length) =
      some tw) :
    ∀ j < (R₀.signature.output kd).dropLast.length,
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (decoderLeafPre kd pV pw pe pa) y t σ).pos (j + 1) =
        tw.pos j := by
  intro j hj
  set dl := (R₀.signature.output kd).dropLast with hdl
  have htwl : tw.length = dl.length := by
    simpa [TSel.letters] using congrArg List.length (letters_of_readsSel _ _ _ htw)
  have hD := nVars_decoderExpr kd pa hin
  -- the decoder beside the rail
  have hDI : ∀ {ρ' : H} {y' t' : List (Fin d)} {σ' : TSel R₀.readerCount},
      (y'.drop 1).take dl.length = (y.drop 1).take dl.length →
      tw <+: T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ'
        (.tensor (decoderExpr kd pa) (.identity pV)) y' t' σ' := by
    intro ρ' y' t' σ' hy'
    have hy'' : ((y'.take (nVars (decoderExpr kd pa))).drop 1).take dl.length = (y.drop 1).take dl.length := by
      rw [hD, List.drop_take, List.take_take, Nat.add_sub_cancel_left, Nat.min_self, hy']
    rw [flowCL_tensor_eq]
    exact (flowCL_decoder T hreaders code act inProgram outP X ws letterCup couponOutL tabF kd pa hin
      (by rw [hy'']; exact htw)).trans (List.prefix_append _ _)
  -- the identity of the written word passes the reads, the rail cap and the empty word moving nothing
  have hN : ∀ {ρ' : H} {y' t' : List (Fin d)} {σ' : TSel R₀.readerCount}, tw <+: σ' →
      tw <+: T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ'
        (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe))) y' t' σ' := by
    intro ρ' y' t' σ' hp
    rw [flowCL_tensor_eq, flowCL_identity_eq,
      topCL_occFree code act inProgram outP hactOne _ (by rfl), LiftedLetters.moveSel_one]
    refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
    obtain ⟨r, rfl⟩ := hp
    show tw <+: (tw ++ r).take (portWordAt ws pw).length
    rw [hZ, ← htwl, List.take_left' rfl]
  have hM : ∀ {ρ' : H} {y' t' : List (Fin d)} {σ' : TSel R₀.readerCount},
      (y'.drop 1).take dl.length = (y.drop 1).take dl.length →
      tw <+: T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ'
        (.comp (.tensor (decoderExpr kd pa) (.identity pV))
          (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))) y' t' σ' := by
    intro ρ' y' t' σ' hy'
    rw [flowCL_comp_eq]
    refine hN (hDI ?_)
    have hn : nVars (CExpr.tensor (decoderExpr kd pa) (.identity (S := R₀.signature) pV)) = 1 + dl.length := by
      rw [nVars_tensor, hD]; rfl
    rw [hn, List.drop_take, List.take_take, Nat.add_sub_cancel_left, Nat.min_self, hy']
  have hR : tw <+: T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.tensor (.comp (.tensor (decoderExpr kd pa) (.identity pV))
          (.tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))) (.identity (pa, false)))
      (y.drop (nVars (CExpr.identity (S := R₀.signature) pV)))
      (t.drop (nTurns X ws letterCup (CExpr.identity (S := R₀.signature) pV)))
      (σ.drop (inLen ws (CExpr.identity (S := R₀.signature) pV))) := by
    rw [flowCL_tensor_eq]
    refine (hM ?_).trans (List.prefix_append _ _)
    have h0 : nVars (CExpr.identity (S := R₀.signature) pV) = 0 := rfl
    rw [h0, List.drop_zero, List.drop_take, List.take_take]
    congr 1
    have hx : ∀ q, nVars (CExpr.identity (S := R₀.signature) q) = 0 := fun _ => rfl
    have hc : nVars (CExpr.cap (S := R₀.signature) pV) = 0 := rfl
    simp only [nVars_tensor, nVars_comp, hx, hc, hD, ← hdl]
    omega
  obtain ⟨r, hr⟩ := hR
  unfold decoderLeafPre
  rw [flowCL_tensor_eq, ← hr]
  have hm : ∀ (h : RT.Perms) (l : H),
      (T.moveSel R₀.readerCount hreaders h l (σ.take (inLen ws (CExpr.identity (S := R₀.signature) pV)))).length = 1 := by
    intro h l
    rw [length_moveSel, List.length_take]
    show min (portWordAt ws pV).length σ.length = 1
    omega
  rw [flowCL_identity_eq]
  have key : ∀ (m s : TSel R₀.readerCount), m.length = 1 → (m ++ s).pos (j + 1) = s.pos j := by
    intro m s hm1
    rw [show j + 1 = m.length + j by omega, TSel.pos_append_right']
  rw [key _ _ (hm _ _), TSel.pos_append_left' _ _ (by omega)]

end Leaf

section Compat

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The enlarged leaf before its table asks nothing**: its decoder is read at its outputs (no carrying), it has no
input, and its rail cap reads no slot. -/
theorem strandCompat_decoderLeafPre (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa : ℕ)
    (hin : R₀.signature.input kd = []) (hcar : carries kd = false)
    (hcap : turnCoords X letterCup ws (.cap pV) = []) (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (decoderLeafPre kd pV pw pe pa) y t σ := by
  unfold decoderLeafPre decoderExpr
  rw [hin]
  simp only [LiftedLetters.StrandCompatibleCL, occReadNode, occReadLeg, hcar, hcap, Bool.not_false, Bool.or_true,
    Bool.or_false, Bool.false_or, ite_true, if_true, Bool.false_eq_true, ite_false, and_true, true_and, readsSel]
  intro k hk
  simp at hk

variable (leafL : ℕ → Bool) (y t : List (Fin d))

/-- **The slots of the tables of an island core ask their clauses** at the reading `(y, t)`, the right lift `ρ`, the
variables from `vb` and the turn slots from `tb`: every table asks its clause at its own lift (the first arm of a
tensor product at the left lift of the output of the second) on every input whose letters `j + 1` carry, at a leaf (a
label of the class `leafL`), the variables of its decoder (the variables just before the table). -/
def IslandSlots : H → CExpr R₀.signature → ℕ → ℕ → Prop
  | ρ, .comp f g, vb, tb => IslandSlots ρ f vb tb ∧ IslandSlots ρ g (vb + nVars f) (tb + nTurns X ws letterCup f)
  | ρ, .tensor f g, vb, tb => IslandSlots (permLift (outP g) ρ) f vb tb ∧
      IslandSlots ρ g (vb + nVars f) (tb + nTurns X ws letterCup f)
  | ρ, .table l s t', vb, tb => ∀ σ : TSel R₀.readerCount,
      (leafL l = true → ∀ j < (portWordAt ws t').length,
        σ.pos (j + 1) = slotVal y (vb - (portWordAt ws t').length + j)) →
      tabC l s t' ρ ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) σ
  | _, _, _, _ => True

theorem varKinds_decoderLeafC (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool)
    (hin : R₀.signature.input kd = []) :
    CExpr.varKinds (decoderLeafC kd pV pw pe pa l p₁ p₀) =
      none :: (R₀.signature.output kd).dropLast.map some := by
  simp [decoderLeafC, decoderExpr, CExpr.varKinds, hin]

variable (occVal : ℕ → Fin d)

/-- **The private reading is a reading of an enlarged leaf at every right lift** when its table asks its clause on
the reads of its decoder: the decoder is read at its outputs with no input, the strand has one letter, the written word
as many letters as the reads, and the rail cap reads no slot. -/
theorem flowHypsL_decoderLeafC (hactOne : ∀ t, act t 1 = 1) (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ : ℕ × Bool)
    (hin : R₀.signature.input kd = []) (hcar : carries kd = false) (hcap : turnCoords X letterCup ws (.cap pV) = [])
    (haV : (portWordAt ws pV).length = 1)
    (hZ : (portWordAt ws pw).length = (R₀.signature.output kd).dropLast.length)
    (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount)
    (hl : TSel.letters σ = inLettersC X ws (decoderLeafC kd pV pw pe pa l p₁ pw))
    (hlen : vb + nVars (decoderLeafC kd pV pw pe pa l p₁ pw) ≤ y.length)
    (hr : ∀ i a, (CExpr.varKinds (decoderLeafC kd pV pw pe pa l p₁ pw))[i]? = some (some a) →
      slotVal y (vb + i) < R₀.readerCount a)
    (ho : ∀ i, (CExpr.varKinds (decoderLeafC kd pV pw pe pa l p₁ pw))[i]? = some none → y[vb + i]? = some (occVal (vb + i)))
    (hT : tb + nTurns X ws letterCup (decoderLeafC kd pV pw pe pa l p₁ pw) ≤ t.length)
    (hs : IslandSlots outP X ws letterCup tabC leafL y t ρ (decoderLeafC kd pV pw pe pa l p₁ pw) vb tb) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
      (decoderLeafC kd pV pw pe pa l p₁ pw) vb tb y t σ := by
  refine ⟨hl, hlen, hr, ho, hT, ?_⟩
  have hk := varKinds_decoderLeafC kd pV pw pe pa l p₁ pw hin
  have hnp := nVars_decoderLeafPre kd pV pw pe pa hin
  set dl := (R₀.signature.output kd).dropLast with hdl
  have hnv : nVars (decoderLeafC kd pV pw pe pa l p₁ pw) = 1 + dl.length := by
    rw [show nVars (decoderLeafC kd pV pw pe pa l p₁ pw) = (CExpr.varKinds (decoderLeafC kd pV pw pe pa l p₁ pw)).length
      from rfl, hk, List.length_cons, List.length_map]; omega
  have hnt := nTurns_comp X ws letterCup (decoderLeafPre kd pV pw pe pa) (.table l p₁ pw)
  have hnv0 := hnv
  rw [decoderLeafC_eq] at hs hnv ⊢
  simp only [LiftedLetters.StrandCompatibleCL, occReadNode, occReadLeg, Bool.or_false, Bool.false_eq_true, ite_false]
  refine ⟨strandCompat_decoderLeafPre T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF kd pV
    pw pe pa hin hcar hcap ρ _ _ σ, ?_⟩
  rw [hnt, drop_loc]
  apply hs.2
  intro _ j hj
  rw [hZ] at hj
  -- the reads of the decoder
  set yl := (y.drop vb).take (nVars (decoderLeafPre kd pV pw pe pa)) with hyl
  have hyl' : (yl.drop 1).take dl.length = ((y.drop (vb + 1)).take dl.length) := by
    rw [hyl, hnp, List.drop_take, List.take_take, Nat.add_sub_cancel_left, Nat.min_self, List.drop_drop]
  have hylen : ((y.drop (vb + 1)).take dl.length).length = dl.length := by
    simp only [List.length_take, List.length_drop]; omega
  have hsv : ∀ i < dl.length, slotVal ((y.drop (vb + 1)).take dl.length) i = slotVal y (vb + 1 + i) := by
    intro i hi
    rw [slotVal_take _ hi, slotVal_drop]
  obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) dl ((y.drop (vb + 1)).take dl.length)
    (by omega) fun i hi => by
      rw [hsv i hi]
      have := hr (1 + i) dl[i] (by
        rw [hk, Nat.add_comm, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl)
      rw [Nat.add_assoc]; exact this
  have hσ : 1 ≤ σ.length := by
    have := congrArg List.length hl
    simp only [TSel.letters, List.length_map] at this
    rw [this, length_inLettersC]
    simp only [decoderLeafC, decoderLeafPre, inLen]
    omega
  have hp := flowCL_decoderLeafPre T hreaders code act inProgram outP X ws letterCup couponOutL tabF hactOne kd pV pw pe pa hin haV
    hZ ρ yl ((t.drop tb).take (nTurns X ws letterCup (decoderLeafPre kd pV pw pe pa))) σ hσ tw (by rw [hyl']; exact htw)
    j hj
  rw [nVars_comp, take_loc, take_loc, hp, pos_of_readsSel _ _ _ htw j hj, slotPos_eq_slotVal, hsv j hj, hnp, hZ]
  congr 1
  omega

/-! ## Readings assembled from their arms -/

/-- **The hypotheses of a reading but its compatibility**: the letters of the input, the length of the tuple, the
reader values in range, the occurrence values, and the length of the turn tuple. -/
def FlowBase (c : CExpr R₀.signature) (vb tb : ℕ) (σ : TSel R₀.readerCount) : Prop :=
  TSel.letters σ = inLettersC X ws c ∧ vb + nVars c ≤ y.length ∧
    (∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y (vb + i) < R₀.readerCount a) ∧
    (∀ i, (CExpr.varKinds c)[i]? = some none → y[vb + i]? = some (occVal (vb + i))) ∧
    tb + nTurns X ws letterCup c ≤ t.length

theorem flowBase_comp {f g : CExpr R₀.signature} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.comp f g) vb tb σ) :
    FlowBase X ws letterCup y t occVal f vb tb σ ∧ ∀ σ' : TSel R₀.readerCount, TSel.letters σ' = inLettersC X ws g →
      FlowBase X ws letterCup y t occVal g (vb + nVars f) (tb + nTurns X ws letterCup f) σ' := by
  obtain ⟨hl, hlen, hr, ho, hT⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ := flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
  have hnt := nTurns_comp X ws letterCup f g
  exact ⟨⟨hl, hlf, hrf, hof, by omega⟩, fun σ' hσ' => ⟨hσ', by omega, hrg, hog, by omega⟩⟩

theorem flowBase_tensor {f g : CExpr R₀.signature} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.tensor f g) vb tb σ) :
    (∀ σ' : TSel R₀.readerCount, TSel.letters σ' = inLettersC X ws f →
      FlowBase X ws letterCup y t occVal f vb tb σ') ∧ ∀ σ' : TSel R₀.readerCount, TSel.letters σ' = inLettersC X ws g →
      FlowBase X ws letterCup y t occVal g (vb + nVars f) (tb + nTurns X ws letterCup f) σ' := by
  obtain ⟨-, hlen, hr, ho, hT⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
  have hnt := nTurns_tensor X ws letterCup f g
  exact ⟨fun σ' hσ' => ⟨hσ', hlf, hrf, hof, by omega⟩, fun σ' hσ' => ⟨hσ', by omega, hrg, hog, by omega⟩⟩

/-- **A composite read as its arms** (not an occurrence read at its output). -/
theorem flowHypsL_comp_mk {f g : CExpr R₀.signature} (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
    {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.comp f g) vb tb σ)
    (hf : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ f
      ((y.drop vb).take (nVars f)) ((t.drop tb).take (nTurns X ws letterCup f)) σ)
    (hg : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
      ((y.drop (vb + nVars f)).take (nVars g)) ((t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g))
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.comp f g) vb tb y t σ := by
  obtain ⟨hl, hlen, hr, ho, hT⟩ := h
  refine ⟨hl, hlen, hr, ho, hT, ?_⟩
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  simp only [LiftedLetters.StrandCompatibleCL, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc]
  exact ⟨hf, hg⟩

/-- **A tensor product read as its arms**, the first at its moved input. -/
theorem flowHypsL_tensor_mk {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.tensor f g) vb tb σ)
    (hf : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (permLift (outP g) ρ) f ((y.drop vb).take (nVars f)) ((t.drop tb).take (nTurns X ws letterCup f))
      (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))))
    (hg : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
      ((y.drop (vb + nVars f)).take (nVars g)) ((t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g))
      (σ.drop (inLen ws f))) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.tensor f g) vb tb y t σ := by
  obtain ⟨hl, hlen, hr, ho, hT⟩ := h
  refine ⟨hl, hlen, hr, ho, hT, ?_⟩
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  simp only [LiftedLetters.StrandCompatibleCL]
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc]
  exact ⟨hf, hg⟩

theorem flowHypsL_tensor_build {f g : CExpr R₀.signature} {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.tensor f g) vb tb σ)
    (hf : ∀ σ' : TSel R₀.readerCount, FlowBase X ws letterCup y t occVal f vb tb σ' →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal (permLift (outP g) ρ) f vb
        tb y t σ')
    (hg : ∀ σ' : TSel R₀.readerCount,
      FlowBase X ws letterCup y t occVal g (vb + nVars f) (tb + nTurns X ws letterCup f) σ' →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ') :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.tensor f g) vb tb y t σ := by
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := h.1
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  obtain ⟨Bf, Bg⟩ := flowBase_tensor X ws letterCup y t occVal h
  refine flowHypsL_tensor_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal h
    (hf _ (Bf _ ?_)).2.2.2.2.2 (hg _ (Bg _ ?_)).2.2.2.2.2
  · rw [T.letters_moveSel R₀.readerCount hreaders, TSel.letters_take, hlt, ← hn, List.take_left' rfl]
  · rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl]

theorem flowHypsL_comp_build
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    {f g : CExpr R₀.signature} (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
    (htyp : LetTyped X ws (.comp f g)) (hTV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps f)
    {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.comp f g) vb tb σ)
    (hf : FlowBase X ws letterCup y t occVal f vb tb σ →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ f vb tb y t σ)
    (hg : ∀ (σ' : TSel R₀.readerCount),
      FlowBase X ws letterCup y t occVal g (vb + nVars f) (tb + nTurns X ws letterCup f) σ' →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ') :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.comp f g) vb tb y t σ := by
  obtain ⟨Bf, Bg⟩ := flowBase_comp X ws letterCup y t occVal h
  have Hf := hf Bf
  have hV := flowValL_of_hyps (tabOrig := tabOrig) (tabSteps := tabSteps) couponLettersL y t f ρ vb tb σ htyp.1 hTV Hf
  exact flowHypsL_comp_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal hor h
    Hf.2.2.2.2.2 (hg _ (Bg _ (hV.1.trans htyp.2.2))).2.2.2.2.2

theorem flowHypsL_table_mk {l : ℕ} {s t' : ℕ × Bool} {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.table l s t') vb tb σ)
    (hc : tabC l s t' ρ ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.table l s t') vb tb y t σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hc⟩

theorem flowHypsL_identity_mk {q : ℕ × Bool} {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.identity q) vb tb σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.identity q) vb tb y t σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, trivial⟩

/-- **The written word of an enlarged leaf has as many letters as the reads of its decoder** when the leaf is typed by
letters, the strand has one letter and the empty word none. -/
theorem length_portWord_of_letTyped (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ p₀ : ℕ × Bool)
    (hin : R₀.signature.input kd = []) (haV : (portWordAt ws pV).length = 1) (hE : portWordAt ws pe = [])
    (ha : (portWordAt ws (pa, false)).length = 1)
    (htyp : LetTyped X ws (decoderLeafC kd pV pw pe pa l p₁ p₀)) :
    (portWordAt ws pw).length = (R₀.signature.output kd).dropLast.length := by
  have h := htyp.1.2.1.2.2
  have h' := congrArg List.length h
  simp only [decoderExpr, outLettersC, inLettersC, hin, List.length_append, List.length_map, WordNode.dualWord,
    List.length_reverse, hE, List.length_nil] at h'
  omega

variable (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

include couponLettersL in
/-- **The private reading is a reading of the enlarged recursion of a tree at every right lift** when the tables
ask their clauses on its slots (`IslandSlots`), the recursion is typed by letters with its tables valued, the
decoders have no input and are read at their outputs, the strand has one letter read by no cap slot, the empty word no
letter and the leg of the strand one letter. -/
theorem flowHypsL_islandBody (hactOne : ∀ t, act t 1 = 1) (I : IslandPorts R₀.signature)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hdec : ∀ l kd, I.dec l = some kd → R₀.signature.input kd = [] ∧ carries kd = false)
    (hcap : turnCoords X letterCup ws (.cap I.aV) = []) (haV : (portWordAt ws I.aV).length = 1)
    (hE : portWordAt ws I.empty = []) (ha : (portWordAt ws (I.a, false)).length = 1) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr R₀.signature), islandBody I g k = some e →
      ∀ (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws e →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps e →
      FlowBase X ws letterCup y t occVal e vb tb σ → IslandSlots outP X ws letterCup tabC leafL y t ρ e vb tb →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ e vb tb y t σ
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      intro ρ vb tb σ htyp hTV hB hS
      unfold islandBody at h
      cases ha' : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha', hb] at h; simp at h
          | some eb =>
              rw [ha', hb] at h
              cases h
              exact flowHypsL_islandBody hactOne I hDl hSl hDp hdec hcap haV hE ha b _ _ hb ρ vb tb σ htyp hTV hB hS
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha', hb] at h
              cases h
              exact flowHypsL_islandBody hactOne I hDl hSl hDp hdec hcap haV hE ha a _ _ ha' ρ vb tb σ htyp hTV hB hS
          | some eb =>
              rw [ha', hb] at h
              cases h
              refine flowHypsL_comp_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
                occVal couponLettersL tabOrig tabSteps rfl htyp hTV.1 hB (fun hB' =>
                  flowHypsL_table_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal
                    hB' (hS.1 σ fun hl => absurd hl (by rw [hDp]; simp))) (fun σ' hB' => ?_)
              exact flowHypsL_tensor_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
                occVal hB'
                (fun σ'' hB'' => flowHypsL_islandBody hactOne I hDl hSl hDp hdec hcap haV hE ha a _ _ ha' _ _ _ σ''
                  htyp.2.1.1 hTV.2.1 hB'' hS.2.1)
                (fun σ'' hB'' => flowHypsL_islandBody hactOne I hDl hSl hDp hdec hcap haV hE ha b _ _ hb _ _ _ σ''
                  htyp.2.1.2 hTV.2.2 hB'' hS.2.2)
  | .strip Y c, k, e, h => by
      intro ρ vb tb σ htyp hTV hB hS
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      refine flowHypsL_comp_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
        occVal couponLettersL tabOrig tabSteps rfl htyp hTV.1 hB (fun hB' =>
          flowHypsL_table_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal
            hB' (hS.1 σ fun hl => absurd hl (by rw [hSl]; simp))) (fun σ' hB' => ?_)
      refine flowHypsL_tensor_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
        occVal hB' (fun σ'' hB'' => flowHypsL_identity_mk T hreaders code act inProgram outP X ws letterCup couponOutL
          carries tabC tabF y t occVal hB'') (fun σ'' hB'' => ?_)
      exact flowHypsL_tensor_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
        occVal hB''
        (fun σ₂ hB₂ => flowHypsL_islandBody hactOne I hDl hSl hDp hdec hcap haV hE ha c _ _ he' _ _ _ σ₂
          htyp.2.1.2.1 hTV.2.2.1 hB₂ hS.2.2.1)
        (fun σ₂ hB₂ => flowHypsL_identity_mk T hreaders code act inProgram outP X ws letterCup couponOutL
          carries tabC tabF y t occVal hB₂)
  | .dec l Z, k, e, h => by
      intro ρ vb tb σ htyp hTV hB hS
      unfold islandBody at h
      obtain ⟨kd, hkd, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hin, hcar⟩ := hdec l kd hkd
      have hZ := length_portWord_of_letTyped X ws kd I.aV (I.wp k) I.empty I.a (I.labDl Z) (I.wp (k + 1)) (I.wp k)
        hin haV hE ha htyp
      obtain ⟨hl, hlen, hr, ho, hT⟩ := hB
      exact flowHypsL_decoderLeafC T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF leafL y t
        occVal hactOne kd I.aV (I.wp k) I.empty I.a (I.labDl Z) (I.wp (k + 1)) hin hcar hcap haV hZ ρ vb tb σ hl hlen hr
        ho hT hS

include couponLettersL in
/-- **The private reading is a reading of an island core at every right lift** (`islandCore`: the closure, the unit
of the enlarged COPY, the enlarged recursion), its closure and unit asking their clauses. -/
theorem flowHypsL_islandCore (hactOne : ∀ t, act t 1 = 1) (I : IslandPorts R₀.signature)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false)
    (hdec : ∀ l kd, I.dec l = some kd → R₀.signature.input kd = [] ∧ carries kd = false)
    (hcap : turnCoords X letterCup ws (.cap I.aV) = []) (haV : (portWordAt ws I.aV).length = 1)
    (hE : portWordAt ws I.empty = []) (ha : (portWordAt ws (I.a, false)).length = 1)
    {pN : ℕ × Bool} {g : GTree} {e : CExpr R₀.signature} (h : islandCore I pN g = some e)
    (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount) (htyp : LetTyped X ws e)
    (hTV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps e)
    (hB : FlowBase X ws letterCup y t occVal e vb tb σ) (hS : IslandSlots outP X ws letterCup tabC leafL y t ρ e vb tb) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ e vb tb y t σ := by
  unfold islandCore at h
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
  refine flowHypsL_comp_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
    occVal couponLettersL tabOrig tabSteps rfl htyp hTV.1 hB (fun hB' =>
      flowHypsL_table_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal
        hB' (hS.1 σ fun hl => absurd hl (by rw [hCl]; simp))) (fun σ' hB' => ?_)
  exact flowHypsL_comp_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
    occVal couponLettersL tabOrig tabSteps rfl htyp.2.1 hTV.2.1 hB' (fun hB'' =>
      flowHypsL_table_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal
        hB'' (hS.2.1 σ' fun hl => absurd hl (by rw [hCu]; simp)))
    (fun σ'' hB'' => flowHypsL_islandBody T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      leafL y t occVal couponLettersL tabOrig tabSteps hactOne I hDl hSl hDp hdec hcap haV hE ha g 0 body hbody ρ _ _
      σ'' htyp.2.1.2.1 hTV.2.2 hB'' hS.2.2)

/-- **A leg of one letter read beside the empty word reads its input**: a reader or a selection of the letter reads
the position of its input at its variable; the identity reads nothing. -/
theorem flowHypsL_leg (leg : CExpr R₀.signature) (hleg : (∃ a, leg = .read a) ∨ (∃ a, leg = .select [a]) ∨
      ∃ q, leg = .identity q) (pE : ℕ × Bool) {ρ : H} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : FlowBase X ws letterCup y t occVal (.tensor leg (.identity pE)) vb tb σ)
    (hpos : nVars leg = 1 → σ.pos 0 = slotVal y vb) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
      (.tensor leg (.identity pE)) vb tb y t σ := by
  refine flowHypsL_tensor_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal h
    ?_ trivial
  have h1 : topCL code act inProgram outP (CExpr.identity (S := R₀.signature) pE)
      ((y.drop (vb + nVars leg)).take (nVars (CExpr.identity (S := R₀.signature) pE))) ρ = 1 := rfl
  rw [h1, LiftedLetters.moveSel_one]
  obtain ⟨-, hlen, hr, -, -⟩ := h
  rcases hleg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨q, rfl⟩
  · have hn : nVars (CExpr.read (S := R₀.signature) a) = 1 := rfl
    have hl : vb < y.length := by
      have : nVars (CExpr.tensor (CExpr.read (S := R₀.signature) a) (.identity pE)) = 1 := rfl
      omega
    have hp := hpos hn
    simp only [LiftedLetters.StrandCompatibleCL, hn, List.head?_take, List.head?_drop]
    rw [List.getElem?_eq_getElem hl]
    show TSel.pos _ 0 = _
    rw [TSel.pos_take' _ (by show 0 < 1; omega), hp]
    simp [slotVal, List.getElem?_eq_getElem hl]
  · have hn : nVars (CExpr.select (S := R₀.signature) [a]) = 1 := rfl
    have hl : vb < y.length := by
      have : nVars (CExpr.tensor (CExpr.select (S := R₀.signature) [a]) (.identity pE)) = 1 := rfl
      omega
    have hp := hpos hn
    have hra : (y[vb]'hl).val < R₀.readerCount a := by
      have := hr 0 a rfl
      simpa [slotVal, List.getElem?_eq_getElem hl] using this
    have hy : (y.drop vb).take 1 = [y[vb]'hl] := by
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hl]; rfl
    simp only [LiftedLetters.StrandCompatibleCL, hn, hy, readsSel, hra, dite_true, Option.map_some]
    intro k hk
    simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    rw [TSel.pos_take' _ (by show 0 < 1; omega), hp]
    simp [TSel.pos, slotVal, List.getElem?_eq_getElem hl]
  · trivial

include couponLettersL in
/-- **The private reading is a reading of the evaluation of a detached node at every right lift** (`evalIsland`: the
island core after the leg of the bank wire of one letter, beside the identity of the empty word) when the tables ask
their clauses on its slots and the leg of the bank wire, if it reads, reads the position of the input there. -/
theorem flowHypsL_islandEval (hactOne : ∀ t, act t 1 = 1) (I : IslandPorts R₀.signature)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false)
    (hdec : ∀ l kd, I.dec l = some kd → R₀.signature.input kd = [] ∧ carries kd = false)
    (hcap : turnCoords X letterCup ws (.cap I.aV) = []) (haV : (portWordAt ws I.aV).length = 1)
    (hE : portWordAt ws I.empty = []) (ha : (portWordAt ws (I.a, false)).length = 1)
    {pN : ℕ × Bool} {g : GTree} {c : CExpr R₀.signature} (hc : islandCore I pN g = some c)
    (leg : CExpr R₀.signature) (hleg : (∃ a, leg = .read a) ∨ (∃ a, leg = .select [a]) ∨ ∃ q, leg = .identity q)
    (pE pE' : ℕ × Bool) (hpE : portWordAt ws pE = [])
    (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount)
    (htyp : LetTyped X ws (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)))
    (hTV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps
      (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)))
    (hB : FlowBase X ws letterCup y t occVal (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)) vb tb σ)
    (hS : IslandSlots outP X ws letterCup tabC leafL y t ρ (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c))
      vb tb)
    (hpos : nVars leg = 1 → σ.pos 0 = slotVal y vb) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
      (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)) vb tb y t σ := by
  have hin0 : inLen ws (CExpr.identity (S := R₀.signature) pE) = 0 := by simp [inLen, hpE]
  have hv0 : nVars (CExpr.identity (S := R₀.signature) pE) = 0 := rfl
  obtain ⟨-, Bg⟩ := flowBase_tensor X ws letterCup y t occVal hB
  have hl : TSel.letters (σ.drop (inLen ws (CExpr.identity (S := R₀.signature) pE))) =
      inLettersC X ws (.comp (.tensor leg (.identity pE')) c) := by
    rw [hin0, List.drop_zero]
    have := hB.1
    simpa [inLettersC, hpE] using this
  refine flowHypsL_tensor_mk T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal hB
    trivial ?_
  refine (flowHypsL_comp_build T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t
    occVal couponLettersL tabOrig tabSteps rfl htyp.2 hTV.2.1 (Bg _ hl) (fun hB' => ?_)
    (fun σ' hB' => flowHypsL_islandCore T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      leafL y t occVal couponLettersL tabOrig tabSteps hactOne I hDl hSl hDp hCl hCu hdec hcap haV hE ha hc ρ _ _ σ'
      htyp.2.2.1 hTV.2.2 hB' hS.2.2)).2.2.2.2.2
  refine flowHypsL_leg T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF y t occVal leg hleg pE'
    hB' fun hn => ?_
  rw [hin0, List.drop_zero, hv0, Nat.add_zero]
  exact hpos hn

/-- **A reading of a subterm at its offsets is a reading at its slices**, its variables and turn slots from `0`. -/
theorem flowHypsL_local {ρ : H} {c : CExpr R₀.signature} {vb tb : ℕ} {σ : TSel R₀.readerCount}
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF (fun i => occVal (vb + i)) ρ c
      0 0 ((y.drop vb).take (nVars c)) ((t.drop tb).take (nTurns X ws letterCup c)) σ := by
  obtain ⟨hl, hlen, hr, ho, hT, hc⟩ := h
  have hyl : ((y.drop vb).take (nVars c)).length = nVars c := by simp; omega
  have htl : ((t.drop tb).take (nTurns X ws letterCup c)).length = nTurns X ws letterCup c := by simp; omega
  refine ⟨hl, by omega, fun i a hi => ?_, fun i hi => ?_, by omega, ?_⟩
  · have hlt : i < nVars c := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.zero_add, slotVal_loc _ _ _ hlt]
    exact hr i a hi
  · have hlt : i < nVars c := (List.getElem?_eq_some_iff.mp hi).1
    rw [Nat.zero_add, List.getElem?_take_of_lt hlt, List.getElem?_drop]
    exact ho i hi
  · simp only [List.drop_zero, List.take_take, Nat.min_self]
    exact hc

end Compat

end SymPlGH.Paper.Section14Record
