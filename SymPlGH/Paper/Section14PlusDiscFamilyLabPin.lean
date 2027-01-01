module

public import SymPlGH.Paper.Section14PlusLivePin

/-!
# Pinning the uncoloured readers from decoded blocks (Lemma 14.36)

For a tuple pulled from another text the labels are known, even when
membership of the entire tuple in the domain is unknown. The proofs of
`plusCodes_readsRange`, `plusRootLab_agrees` and `plusLivePin` only use the
decoded blocks. We record this explicitly to avoid a stronger bridge premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype
section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X R ex) (plusWp X R ex ws) c
/-- The consistent labellings at the root lift. -/
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) 1
/-- The record with lifts. -/
local notation "𝐫𝐞𝐜" => twRecord (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔) (routeMat (plusCore X R ex) 𝐟 𝐜)
  (plusTwist X R ex) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫))

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}


/-- The codes read off a labelled tuple name its blocks. -/
theorem plusCodes_names_lab {z : 𝒵} {cz : Fin ps.length → Fin 𝐝} (hl : plusLab ws hE z = some cz) :
    PlusNames ws hE z (plusCodes ws hE z) := by
  rw [plusCodes_of_lab hl]
  exact (plusLab_eq_some_iff ws hE z cz).mp hl

theorem plusCodes_readsRange_of_names {z : 𝒵}
    (hz : PlusNames ws hE z (plusCodes ws hE z)) :
    ReadsRange c (List.ofFn (plusCodes ws hE z)) := by
  have hlenV : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds (plusX X R ex) ws c hE
  refine ⟨by rw [List.length_ofFn, ← hlenV], fun i a hi => ?_⟩
  have hv : i < (CExpr.varKinds c).length := (List.getElem?_eq_some_iff.mp hi).1
  have hip : i < ps.length := hlenV ▸ hv
  have hlen : (List.range (CExpr.varKinds c).length).length = (CExpr.varKinds c).length := List.length_range
  have hps : (List.range (CExpr.varKinds c).length).Pairwise (· < ·) := List.pairwise_lt_range
  have hk := coordKind_getD (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c _ hps (i, 0) (by rw [hlen]; exact hv) hi
  have hk' := coordKind_liftKind (𝐓𝐋𝐔) (plusX X R ex) ws hE a hps hlen hv hk
  have hst : (varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c (i, 0)).2 = a := by
    simp only [varStart, hi]
    split <;> simp_all
  have hsel : ((CExpr.selectOf (plusX X R ex) ws hE ⟨i, hip⟩ : Fin _) : ℕ) = ps.getD i 0 := by
    rw [CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem]
  have hkk : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨i, hip⟩) =
      .reader ((𝐓𝐋𝐔).lo (varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c (i, 0)).1
        (varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c (i, 0)).2) := by
    rw [← kindAt_val_eq_liftKindAt, hsel]
    exact hk'
  obtain ⟨r, hri, hrx⟩ : ∃ r : Fin (Fintype.card ((𝐓𝐋𝐔).RdVar E (CExpr.selectOf (plusX X R ex) ws hE))),
      (𝐓𝐋𝐔).rdIdx E (CExpr.selectOf (plusX X R ex) ws hE) r = ⟨i, hip⟩ ∧
        (𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X R ex) ws hE) r =
          (𝐓𝐋𝐔).lo (varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c (i, 0)).1
            (varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a c (i, 0)).2 := by
    have hri : (𝐓𝐋𝐔).rdIdx E (CExpr.selectOf (plusX X R ex) ws hE) (Fintype.equivFin _ ⟨⟨i, hip⟩, _, hkk⟩) =
        ⟨i, hip⟩ := by
      unfold LiftedLetters.rdIdx
      rw [Equiv.symm_apply_apply]
    refine ⟨_, hri, ?_⟩
    have h1 := (𝐓𝐋𝐔).liftKindAt_rdIdx E (CExpr.selectOf (plusX X R ex) ws hE)
      (Fintype.equivFin _ ⟨⟨i, hip⟩, _, hkk⟩)
    rw [hri] at h1
    exact (LabShape.reader.inj (hkk.symm.trans h1)).symm
  obtain ⟨is, hc, -⟩ := (𝐓𝐋𝐔).blocksOf_rdIdx_of_decodes (plusTD_laws X R ex) (le_refl _) E
    (CExpr.selectOf (plusX X R ex) ws hE) (𝐜𝐨𝐝𝐞) hz r
  rw [hri] at hc
  have hget : (List.ofFn (plusCodes ws hE z))[i]? = some (plusCodes ws hE z ⟨i, hip⟩) := by
    rw [List.getElem?_ofFn]
    simp [hip]
  rw [hget, Option.map_some, Option.getD_some, hc]
  have hrc : (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X R ex) ws hE) r) =
      (plusRD X R ex).readerCount a := by
    rw [hrx]
    refine ((𝐡𝐫) _ _).trans ?_
    rw [hst]
  exact lt_of_lt_of_eq is.isLt hrc

theorem plusRootLab_agrees_of_names (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝)
    (hid : 𝒵 → ℕ → Fin 𝐝) {z : 𝒵} (hz : PlusNames ws hE z (plusCodes ws hE z)) :
    Agrees (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z) ps (List.ofFn (plusCodes ws hE z)) := by
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds (plusX X R ex) ws c hE
  have hkv := SymPlGH.Record.Direct.kindIdx_vars (plusX X R ex) ws c hE
  have hRR := plusCodes_readsRange_of_names hz
  have hN := hz
  refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  have hjk : j < (CExpr.varKinds c).length := by rw [hlk]; exact hj
  have hka : (Expr.kindIdx E)[ps[j]]? = some (kindCode (CExpr.varKinds c)[j]) :=
    (List.forall₂_iff_get.mp hkv).2 j hjk hj
  have hpres : plusRootPres ws hE hid z ps[j] = some (plusCodes ws hE z ⟨j, hj⟩) := by
    have := plusRootPres_sel (ws := ws) (hE := hE) hid z ⟨j, hj⟩
    rwa [List.get_eq_getElem] at this
  cases hv : (CExpr.varKinds c)[j] with
  | none =>
      rw [hv] at hka
      -- the occurrence sits at a coupon of the expansion
      have hlo : j < (CExpr.occLifts (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c).length := by
        rw [CExpr.length_occLifts]; exact hjk
      have hs := (CExpr.occLifts_isSome (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c j _
        (List.getElem?_eq_getElem hlo)).mp (by rw [List.getElem?_eq_getElem hjk, hv])
      obtain ⟨⟨k', ρ'⟩, ho⟩ := Option.isSome_iff_exists.mp hs
      have ho' : (CExpr.occLifts (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) 1 c)[j]? = some (some (k', ρ')) := by
        rw [List.getElem?_eq_getElem hlo, ho]
      obtain ⟨p, hp, hcp⟩ := occLifts_couponLifts (𝐓𝐋𝐔).σ (plusX X R ex) ws
        (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
        (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) c hE 1 j k' ρ' ho'
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
      subst hp
      have hc' := getElem?_encode_fillL_coupon (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex) hr
        (plusRootPres ws hE hid z) 1 E _ hcp
      dsimp only at hc'
      change (Expr.encode (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z))[ps[j]]? = _
      unfold plusRootLab
      rw [hc', hpres]
      -- the label of an occurrence is the code of a list
      have hsel : ((CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩ : Fin _) : ℕ) = ps[j] := by
        rw [CExpr.selectOf_apply, List.get_eq_getElem]
      have hkind : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩) = .perm := by
        rw [← kindAt_val_eq_liftKindAt, hsel]
        exact kindAt_perm_of_kindIdx (𝐓𝐋𝐔) 1 E _ hka
      have hκ : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨j, hj⟩)).kindIndex =
          .perm := by
        rw [LiftedLetters.kindShape_kindIndex_liftKindAt, hkind]
      obtain ⟨g, -, hg, -⟩ := LiftedLetters.kindBlocks_perm (plusTD_laws X R ex) (le_refl _) (𝐜𝐨𝐝𝐞) hκ (hN ⟨j, hj⟩)
      rw [hg]
      simp [decMember_code]
  | some a =>
      rw [hv] at hka
      change (Expr.encode (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE hid z))[ps[j]]? = _
      unfold plusRootLab
      rw [getElem?_encode_fillL_reader (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex) hr
        (plusRootPres ws hE hid z) 1 E _ a hka, hpres]
      have hlt := hRR.2 j a (by rw [List.getElem?_eq_getElem hjk, hv])
      rw [List.getElem?_ofFn] at hlt
      simp only [hj] at hlt
      have hlt' : (plusCodes ws hE z ⟨j, hj⟩).val < (plusRD X R ex).readerCount a := by
        simpa using hlt
      simp only [Option.map_some, Option.getD_some, decSlot, hlt', ↓reduceDIte, Option.some.injEq]
      exact Fin.ext rfl

theorem plusTurn_eq_discTurns_of_names (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) {z : 𝒵}
    (hz : PlusNames ws hE z (plusCodes ws hE z))
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X R ex a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X R ex a = false)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E) (hc : (𝐂𝐎𝐍𝐒) E ℓ)
    (hy : Agrees (𝐜𝐨𝐝𝐞) hr E ℓ ps (List.ofFn (plusCodes ws hE z))) (hne : plusRecord X R ex E ℓ ≠ 0)
    {m : ℕ} (hm : m < (𝐰𝐜).length) (hch : (plusChainAt X R ex ws c m).isSome) :
    (Expr.encode (𝐜𝐨𝐝𝐞) hr E ℓ)[(𝐰𝐜)[m]]? = (plusDiscTurns ws hE z)[m]? := by
  have hwc : ∀ p ∈ 𝐰𝐜, p < Expr.arity E := fun p hp =>
    readSlots_lt _ p (plusWordCoords_sub_readSlots X R ex ws c hE p hp)
  obtain ⟨t, hw⟩ := exists_agrees_of_lt (𝐜𝐨𝐝𝐞) hr E ℓ _ hwc
  have htl : t.length = (𝐰𝐜).length := (List.Forall₂.length_eq hw).symm
  have ht' : t.length = nTurns (plusX X R ex) ws (𝐜𝐮) c := htl
  have hmt : m < t.length := htl ▸ hm
  have hwm : (Expr.encode (𝐜𝐨𝐝𝐞) hr E ℓ)[(𝐰𝐜)[m]]? = some t[m] := by
    have := (List.forall₂_iff_get.mp hw).2 m hm hmt
    simpa using this
  rw [hwm]
  have hpw := plusPosWit X R ex (𝐜𝐨𝐝𝐞) hr ws hE ℓ (List.ofFn (plusCodes ws hE z)) t hc hy hw hne
  have hin : inLettersC (plusX X R ex) ws c = [] :=
    (SymPlGH.Evaluation.Odd.Record.EvenProg.inLettersC_spec (plusX X R ex) ws c hE).symm
  obtain ⟨v, H, hchain⟩ := witVal_chain (fun a => plusSm_dual X R ex a) c
    (letTyped_of_expandVars _ ws c hE) (plusTablesPassL X R ex ws (𝐜𝐮) c hE) (plusCapsReadC X R ex ws (𝐜𝐮) c)
    (plusCrossMask X R ex ws c hE) hin 1 _ t (plusCodes_readsRange_of_names hz) ht' hpw
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hch
  obtain ⟨x₀, x₁, h0, hlc, h1⟩ := plusChainAt_spec hp
  have hu : TgtUnsummed (plusSm X R ex) (plusX X R ex) ws c 0 x₀ :=
    tgtUnsummed_of_var h0 (fun a ha => hread _ a ha) (fun ls hl => hsel _ ls hl)
  have hv1 := hchain x₀ x₁ p.1 p.2 h0 hu hlc
  have e := H.2.2.2.2.2.2 x₁ m _ h1 hv1
  have hd : 0 < 𝐝 := Fin.pos (t[m])
  have hsv : slotVal t m = (t[m]).val := by simp [slotVal, List.getElem?_eq_getElem hmt]
  rw [hsv] at e
  unfold plusDiscTurns
  rw [dite_eq_left_of_eq_true (eq_true hd), List.getElem?_map, List.getElem?_range (ht' ▸ hmt), Option.map_some, hp]
  refine congrArg some (Fin.ext ?_)
  change (t[m]).val = _ % 𝐝
  exact (Nat.mod_eq_of_lt (t[m]).isLt).symm.trans (congrArg (· % 𝐝) e.symm)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (wsr : WordProgram)

/-- **At every turn coordinate off the colour turns, a labelling with a nonzero record has the code of the labelling of
the root with the names of the runs** (Lemma 14.55 (b)), when every turn coordinate off the colour turns has a chain
and the readers and reader layers read unsummed letters. -/
theorem plusLivePin_of_names (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) {z : 𝒵}
    (hz : PlusNames ws hE z (plusCodes ws hE z))
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X R ex a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X R ex a = false)
    (hlinked : ∀ m (hm : m < (𝐰𝐜).length), plusColourCoords X R ex Cat wsr ws c (𝐰𝐜)[m] = false →
      (plusChainAt X R ex ws c m).isSome)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E) (hc : (𝐂𝐎𝐍𝐒) E ℓ)
    (hy : Agrees (𝐜𝐨𝐝𝐞) hr E ℓ ps (List.ofFn (plusCodes ws hE z))) (hne : plusRecord X R ex E ℓ ≠ 0)
    (j : ℕ) (hj : j ∈ 𝐰𝐜) (hjq : plusColourCoords X R ex Cat wsr ws c j = false) :
    (Expr.encode (𝐜𝐨𝐝𝐞) hr E ℓ)[j]? =
      (Expr.encode (𝐜𝐨𝐝𝐞) hr E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z))[j]? := by
  set m := (𝐰𝐜).idxOf j with hmdef
  have hm : m < (𝐰𝐜).length := List.idxOf_lt_length_iff.mpr hj
  have hjm : (𝐰𝐜)[m] = j := List.getElem_idxOf hm
  have hpin := plusTurn_eq_discTurns_of_names hr hz hread hsel ℓ hc hy hne hm (hlinked m hm (by rw [hjm]; exact hjq))
  rw [hjm] at hpin
  -- the coordinate is a reader slot off the variables
  have hrs : j ∈ readSlots E := plusWordCoords_sub_readSlots X R ex ws c hE j hj
  obtain ⟨a, ha⟩ := kindIdx_of_mem_readSlots E j hrs
  have hnp : j ∉ ps := fun hp => disjoint_vars_wordCoords ws (fun J hJ _ _ h' p hp => readSlots_lt _ p
    (by rwa [plusWp_eq_readSlots X R ex ws J hJ h'] at hp)) c hE j hp hj
  obtain ⟨b, hb⟩ := liftKinds_reader_of_kindIdx (𝐓𝐋𝐔) 1 E j a ha
  have hk : (𝐓𝐋𝐔).kindAt 1 E j = .reader b := by
    unfold LiftedLetters.kindAt
    rw [List.getD_eq_getElem?_getD, hb]
    rfl
  obtain ⟨i, hi⟩ := encode_of_kindIdx_reader (𝐜𝐨𝐝𝐞) hr E ℓ j a ha
  rw [hi] at hpin ⊢
  have hname : plusHiddenName ws hE (plusDiscTurns ws hE) z j = Expr.readerLetter hr i := by
    unfold plusHiddenName
    rw [← hmdef, ← hpin]
    rfl
  change some (Expr.readerLetter hr i) = (Expr.encode (𝐜𝐨𝐝𝐞) hr E (SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ
    (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex)
    (plusRootPres ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z) 1 E))[j]?
  rw [getElem?_encode_fillL_reader (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex) hr
    _ 1 E j a ha, plusRootPres_hidden _ z (by rwa [exists_get_iff_mem]) hk, hname]
  have hlt : (Expr.readerLetter hr i).val < (plusRD X R ex).readerCount a := i.isLt
  simp only [Option.map_some, Option.getD_some, decSlot, hlt, ↓reduceDIte]
  rfl


/-- The root test for any tuple that decodes. -/
theorem plusColourRoot_iff_lab (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) {z : 𝒵}
    {cz : Fin ps.length → Fin 𝐝}
    (hl : plusLab ws hE z = some cz)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X R ex a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X R ex a = false)
    (hlinked : ∀ m (hm : m < (𝐰𝐜).length), plusColourCoords X R ex Cat wsr ws c (𝐰𝐜)[m] = false →
      (plusChainAt X R ex ws c m).isSome) :
    (∑ μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads (plusColourCoords X R ex Cat wsr ws c) E),
      if LiftedDrop.DropAgreesL (𝐜𝐨𝐝𝐞) hr (plusColourCoords X R ex Cat wsr ws c) E ps (List.ofFn cz) μ then
        (𝐫𝐞𝐜) (dropReads (plusColourCoords X R ex Cat wsr ws c) E) μ else 0) ≠ 0 ↔
      (𝐫𝐞𝐜) (dropReads (plusColourCoords X R ex Cat wsr ws c) E)
        (dropLab (plusColourCoords X R ex Cat wsr ws c) E
          (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z)) ≠ 0 := by
  have hz := plusCodes_names_lab hl
  have hcz := plusCodes_of_lab hl
  subst hcz
  refine LiftedDrop.sum_dropAgreesL_twRecord_ne_zero_iff_root (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) hr (plusTwist_lawsAct X R ex)
    (plusTwistsLetters X R ex) (𝐡𝐫) (plusColourCoords X R ex Cat wsr ws c) E ps
    (fun j => j ∈ 𝐰𝐜 ∧ plusColourCoords X R ex Cat wsr ws c j = false) (plusColourCoords_vars X R ex hE) _
    (fun j hj => plusColourCoords_cover X R ex hE 1 j hj) _ (plusRootLab_agrees_of_names hr _ hz) fun ℓ hc hy hne => ?_
  exact ⟨plusRootLab_consistent_of hr _ z ℓ hc hy,
    fun j hj => plusLivePin_of_names Cat wsr hr hz hread hsel hlinked ℓ hc hy hne j hj.1 hj.2⟩


end Plus

end SymPlGH.Paper.Section14Record
