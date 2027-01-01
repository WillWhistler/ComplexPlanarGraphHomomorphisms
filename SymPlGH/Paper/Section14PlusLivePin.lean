module

public import SymPlGH.Paper.Section14PlusRootLabFacts
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14RecordPlusEntryLiveLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveStarts
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsKinds

/-!
# A labelling with a nonzero record reads the turns of the chains (proof of Lemma 14.36, the root; Lemma 14.55 (b))

A labelling of a closed expansion of `D⁺`, consistent at the root lift, reading the labels named by a tuple at the
variables of the text, with a nonzero record, witnesses positions at its letters (`plusPosWit`). Along a chain of
letters from the letter of a reader of a text variable read unsummed, the position at the end is the slot of the
variable moved along the chain (`witVal_chain`); at a turn coordinate carried by that letter the labelling reads this
slot, which is the turn of `plusDiscTurns` (`plusTurn_eq_discTurns`). So at every turn coordinate off the colour turns
with a chain the labelling has the code of the labelling of the root with the names of the runs
(`plusLivePin`), and the sum of the records of the expression with the colour readers replaced over the images
agreeing with the labels does not vanish exactly when the record at the image of the labelling of the root does not
vanish (`plusColourRoot_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## Reader slots -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- A reader slot has the kind index of a reader. -/
theorem kindIdx_of_mem_readSlots : ∀ {u v : List (Fin n)} (e : Expr S u v) (j : ℕ), j ∈ readSlots e →
    ∃ a : Fin n, (Expr.kindIdx e)[j]? = some a.succ
  | _, _, .coupon _, _, h => absurd h List.not_mem_nil
  | _, _, .id _, _, h => absurd h List.not_mem_nil
  | _, _, .read a, j, h => by
      have hj : j = 1 := List.mem_singleton.mp h
      subst hj
      exact ⟨a, rfl⟩
  | _, _, .comp f g, j, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha⟩ := kindIdx_of_mem_readSlots f i hi
        refine ⟨a, ?_⟩
        rw [Expr.getElem?_kindIdx_comp, List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact readSlots_lt f i hi)]
        exact ha
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha⟩ := kindIdx_of_mem_readSlots g i hi
        refine ⟨a, ?_⟩
        rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega, Expr.getElem?_kindIdx_comp,
          List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx, Nat.add_sub_cancel]
        exact ha
  | _, _, .tensor f g, j, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha⟩ := kindIdx_of_mem_readSlots f i hi
        refine ⟨a, ?_⟩
        rw [Expr.getElem?_kindIdx_tensor,
          List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact readSlots_lt f i hi)]
        exact ha
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha⟩ := kindIdx_of_mem_readSlots g i hi
        refine ⟨a, ?_⟩
        rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega, Expr.getElem?_kindIdx_tensor,
          List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx, Nat.add_sub_cancel]
        exact ha

/-- **At a label of the kind index of a reader of `a`, the code is the letter of a slot of `a`.** -/
theorem encode_of_kindIdx_reader : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (p : ℕ)
    (a : Fin n), (Expr.kindIdx e)[p]? = some a.succ →
      ∃ i : Fin (readers a), (Expr.encode code hr e ℓ)[p]? = some (Expr.readerLetter hr i)
  | _, _, .coupon _, _, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp [Expr.kindIdx] at h
  | _, _, .id _, _, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp [Expr.kindIdx] at h
  | _, _, .read b, ℓ, p, a, h => by
      rcases p with _ | _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp only [Expr.kindIdx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Fin.succ_inj] at h
        subst h
        exact ⟨ℓ.2, rfl⟩
      · simp [Expr.kindIdx] at h
  | _, _, .comp f g, ℓ, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      rw [Expr.getElem?_kindIdx_comp] at h
      change ∃ i, (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[p + 1]? = _
      simp only [List.getElem?_cons_succ]
      by_cases hp : p < Expr.arity f
      · rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hp)]
        exact encode_of_kindIdx_reader f ℓ.2.1 p a h
      · rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode]
        exact encode_of_kindIdx_reader g ℓ.2.2 _ a h
  | _, _, .tensor f g, ℓ, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      rw [Expr.getElem?_kindIdx_tensor] at h
      change ∃ i, (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[p + 1]? = _
      simp only [List.getElem?_cons_succ]
      by_cases hp : p < Expr.arity f
      · rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hp)]
        exact encode_of_kindIdx_reader f ℓ.2.1 p a h
      · rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode]
        exact encode_of_kindIdx_reader g ℓ.2.2 _ a h

end Generic

/-! ## The turns of a labelling with a nonzero record -/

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

/-- **A labelling with a nonzero record reads the turns of the chains** (Lemma 14.55 (b), Lemmas 14.23 and 14.47): at a
closed expansion of `D⁺` whose readers and reader layers read unsummed letters, on `Inv`, a labelling consistent at the
root lift, reading the labels named by the tuple at the variables of the text, with a nonzero record, reads at every
turn coordinate with a chain (`plusChainAt`) the turn of `plusDiscTurns`. -/
theorem plusTurn_eq_discTurns (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) (words : List GroupWordNode) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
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
    (plusCrossMask X R ex ws c hE) hin 1 _ t (plusCodes_readsRange hz) ht' hpw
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
theorem plusLivePin (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) (words : List GroupWordNode) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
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
  have hpin := plusTurn_eq_discTurns hr words hz hread hsel ℓ hc hy hne hm (hlinked m hm (by rw [hjm]; exact hjq))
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

/-- **The colour summands summed at the root** (Lemma 14.36 at the root, with the colour readers replaced): at a
closed expansion of `D⁺` whose readers and reader layers read unsummed letters and whose turn coordinates off the
colour turns have chains, on `Inv`, at a tuple naming the labels `cz`, the sum of the records of the expression with
the readers at the colour turns replaced by identities, over the images agreeing with `cz`, does not vanish exactly
when the record at the image of the labelling of the root with the names of the runs does not vanish. -/
theorem plusColourRoot_iff (hr : ∀ a, (plusRD X R ex).readerCount a ≤ 𝐝) (words : List GroupWordNode) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) {cz : Fin ps.length → Fin 𝐝}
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
  have hcz := plusCodes_of_lab hl
  subst hcz
  refine LiftedDrop.sum_dropAgreesL_twRecord_ne_zero_iff_root (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) hr (plusTwist_lawsAct X R ex)
    (plusTwistsLetters X R ex) (𝐡𝐫) (plusColourCoords X R ex Cat wsr ws c) E ps
    (fun j => j ∈ 𝐰𝐜 ∧ plusColourCoords X R ex Cat wsr ws c j = false) (plusColourCoords_vars X R ex hE) _
    (fun j hj => plusColourCoords_cover X R ex hE 1 j hj) _ (plusRootLab_agrees hr words _ hz) fun ℓ hc hy hne => ?_
  exact ⟨plusRootLab_consistent_of hr _ z ℓ hc hy,
    fun j hj => plusLivePin Cat wsr hr words hz hread hsel hlinked ℓ hc hy hne j hj.1 hj.2⟩

end Plus

end SymPlGH.Paper.Section14Record
