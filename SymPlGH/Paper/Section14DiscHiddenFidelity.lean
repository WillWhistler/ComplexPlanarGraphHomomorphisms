module

public import SymPlGH.Paper.Section14DiscHiddenTurns
public import SymPlGH.Paper.Section14RecordPlusEntryLiveChains

/-!
# The live turns of the root of an expansion are the turns of its chains (Lemma 14.55 (b), Lemmas 14.23 and 14.47)

* `turn_eq_chain_of_lettersOK`: **at a turn coordinate with a chain of letters from the reader of a text variable,
  every turn tuple whose reading has the facts of its leaves carries the slot of the variable moved along the chain**.
  The chain is asked for at this one coordinate only.
* `turn_eq_chain_of_compatible`: the same for every turn tuple compatible at the lift with a text tuple in range.
* `plusDiscTurns_fidelity`: **at every turn coordinate of the root with a chain, every turn tuple compatible at the
  root lift with the codes of a tuple reads the turn of `plusDiscTurns`** (Lemma 14.55 (b)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## A turn with a chain -/

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **A turn with a chain carries the slot of its variable moved along the chain**: at a turn coordinate `k` with a
chain of letters from the letter of a reader of the text variable `v` to a letter carrying `k`, every turn tuple `t`
whose reading at the right lift `ρ` has the facts of its leaves and copies the slots of its free selections has at `k`
the slot of `v` moved along the chain. -/
theorem turn_eq_chain_of_lettersOK (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t [])
    {k v : ℕ} {steps : List (FlowStep × Bool)}
    (hch : ∃ x₀ x₁ : ℕ × ℕ, (x₀, v) ∈ varLetters c 0 0 ∧ LetterChainOK ws passes c x₀ steps x₁ ∧
      (x₁, k) ∈ turnLetters X ws letterCup tabTurns c 0 0)
    (hk : k < t.length) :
    (t[k]).val = chainTransport T code act inProgram outP X ws ρ c y steps (slotVal y v) % d := by
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hch
  have hv0 := var_mem ρ c 0 0 0 y t [] h x₀ v h0
  have hv1 := chain_val ρ c y t h hS steps x₀ x₁ _ hc hv0
  have hv2 := turn_mem ρ c 0 0 0 y t [] h x₁ k h1
  have e := letterVal_unique ρ c 0 0 0 y t [] h x₁ _ _ hv1 hv2
  rw [e]
  have hv : slotVal t k = (t[k]).val := by simp [slotVal, List.getElem?_eq_getElem hk]
  rw [hv]
  exact (Nat.mod_eq_of_lt (t[k]).isLt).symm

/-- **A turn with a chain carries the slot of its variable moved along the chain, at a compatible reading**: for a
closed compressed expression typed by letters, whose tables have their values, pass the letters they continue and
carry their turn slots, and whose caps read their slots, at a turn coordinate `k` with a chain of letters from the
letter of a reader of the text variable `v` to a letter carrying `k`, every turn tuple compatible at the right lift
`ρ` with a text tuple `y` in range has at `k` the slot of `v` moved along the chain. -/
theorem turn_eq_chain_of_compatible (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = nTurns X ws letterCup c)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    {k v : ℕ} {steps : List (FlowStep × Bool)}
    (hch : ∃ x₀ x₁ : ℕ × ℕ, (x₀, v) ∈ varLetters c 0 0 ∧ LetterChainOK ws passes c x₀ steps x₁ ∧
      (x₁, k) ∈ turnLetters X ws letterCup tabTurns c 0 0)
    (hk : k < t.length) :
    (t[k]).val = chainTransport T code act inProgram outP X ws ρ c y steps (slotVal y v) % d := by
  have hd : 0 < d := Fin.pos (t[k])
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, ← ht, List.take_length]
  have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t
      [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht]; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hc
  have hL := lettersOK_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 0 [] htyp hV hP hC hH
  have hS := selsOK_of_hyps couponLettersL y t c ρ 0 0 [] htyp hV hH
  exact turn_eq_chain_of_lettersOK ρ c y t hL hS hch hk

end Generic

/-! ## The turns of the root -/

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

attribute [local instance] Classical.propDecidable

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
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

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

/-- The turn tuple of the chains has one turn per turn coordinate, or none without labels. -/
theorem length_plusDiscTurns (z : 𝒵) :
    (plusDiscTurns ws hE z).length = if 0 < 𝐝 then nTurns (plusX X R ex) ws (𝐜𝐮) c else 0 := by
  unfold plusDiscTurns
  split_ifs <;> simp

/-- **The turns of the root with a chain are the live turns, at a reading with the facts of its leaves**
(Lemma 14.55 (b)): at every turn coordinate `m` of the root with a chain (`plusChainAt`), every turn tuple whose
reading at the root lift, from the codes of a tuple, has the facts of its leaves and copies the slots of its free
selections reads at `m` the turn of `plusDiscTurns`. -/
theorem plusDiscTurns_fidelity_of_lettersOK
    {hreaders : ∀ l a, (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo l a) = (plusRD X R ex).readerCount a}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (plusRD X R ex).signature.coupons →
      (plusTDatum X R ex).Perms → TSel (plusRD X R ex).readerCount → TSel (plusRD X R ex).readerCount}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin 𝐝) →
      TSel (plusRD X R ex).readerCount → TSel (plusRD X R ex).readerCount}
    (z : 𝒵) (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜).length)
    (h : LettersOK (𝐓𝐋𝐔) hreaders (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (𝐜𝐮) couponOutL tabF (plusPasses ws) plusTabTurns 1 c 0 0 0
      (List.ofFn (plusCodes ws hE z)) t [])
    (hS : SelsOK (𝐓𝐋𝐔) hreaders (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (𝐜𝐮) couponOutL tabF 1 c 0 0
      (List.ofFn (plusCodes ws hE z)) t [])
    {m : ℕ} (hm : (plusChainAt X R ex ws c m).isSome) :
    t[m]? = (plusDiscTurns ws hE z)[m]? := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hm
  have ht' : t.length = nTurns (plusX X R ex) ws (𝐜𝐮) c := ht
  by_cases hk : m < t.length
  · have hd : 0 < 𝐝 := Fin.pos (t[m])
    have e := turn_eq_chain_of_lettersOK 1 c _ t h hS (plusChainAt_spec hp) hk
    rw [List.getElem?_eq_getElem hk]
    unfold plusDiscTurns
    rw [dite_eq_left_of_eq_true (eq_true hd), List.getElem?_map, List.getElem?_range (ht' ▸ hk), Option.map_some, hp]
    exact congrArg some (Fin.ext e)
  · rw [List.getElem?_eq_none (by omega), eq_comm, List.getElem?_eq_none]
    rw [length_plusDiscTurns]
    split_ifs <;> omega

/-- **The codes of a tuple of `Inv` are in range of their readers**: at a reader variable of the text of letter `a`,
the code named by the tuple is a slot of `a`. -/
theorem plusCodes_readsRange {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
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
    (CExpr.selectOf (plusX X R ex) ws hE) (𝐜𝐨𝐝𝐞) (plusCodes_names hz) r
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

/-- **The turns of the root with a chain are the live turns** (Lemma 14.55 (b), Lemmas 14.23 and 14.47): at every turn
coordinate `m` of the root with a chain from the reader of a variable of the text (`plusChainAt`), every turn tuple
of one turn per turn coordinate that is strand-compatible at the root lift with the codes of a tuple, these in range of
their readers, reads at `m` the turn of `plusDiscTurns`. -/
theorem plusDiscTurns_fidelity (carries : Fin (plusRD X R ex).signature.coupons → Bool) (z : 𝒵)
    (hy : ReadsRange c (List.ofFn (plusCodes ws hE z))) (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜).length)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (𝐜𝐮) (plusCouponOutLS X R ex) carries
      (plusTabC X R ex ws) (plusTabF X R ex ws) 1 c (List.ofFn (plusCodes ws hE z)) t [])
    {m : ℕ} (hm : (plusChainAt X R ex ws c m).isSome) :
    t[m]? = (plusDiscTurns ws hE z)[m]? := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hm
  have ht' : t.length = nTurns (plusX X R ex) ws (𝐜𝐮) c := ht
  have hin : inLettersC (plusX X R ex) ws c = [] :=
    (SymPlGH.Evaluation.Odd.Record.EvenProg.inLettersC_spec (plusX X R ex) ws c hE).symm
  by_cases hk : m < t.length
  · have hd : 0 < 𝐝 := Fin.pos (t[m])
    have e := turn_eq_chain_of_compatible (plusCouponOutLS_letters X R ex) c
      (letTyped_of_expandVars _ ws c hE) (plusTablesValL X R ex ws (𝐜𝐮) c hE) (plusTablesPassL X R ex ws (𝐜𝐮) c hE)
      (plusCapsReadC X R ex ws (𝐜𝐮) c) hin 1 _ t hy ht' hc (plusChainAt_spec hp) hk
    rw [List.getElem?_eq_getElem hk]
    unfold plusDiscTurns
    rw [dite_eq_left_of_eq_true (eq_true hd), List.getElem?_map, List.getElem?_range (ht' ▸ hk), Option.map_some, hp]
    exact congrArg some (Fin.ext e)
  · rw [List.getElem?_eq_none (by omega), eq_comm, List.getElem?_eq_none]
    rw [length_plusDiscTurns]
    split_ifs <;> omega

/-- **The turns of the root with a chain are the live turns on `Inv`** (Lemma 14.55 (b), Lemmas 14.23 and 14.47): at
every tuple of `Inv` and every turn coordinate `m` of the root with a chain (`plusChainAt`), every turn tuple of one
turn per turn coordinate that is strand-compatible at the root lift with the codes of the tuple reads at `m` the turn
of `plusDiscTurns`. -/
theorem plusDiscTurns_fidelity_inv (carries : Fin (plusRD X R ex).signature.coupons → Bool)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
    (t : List (Fin 𝐝)) (ht : t.length = (𝐰𝐜).length)
    (hc : (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (𝐜𝐮) (plusCouponOutLS X R ex) carries
      (plusTabC X R ex ws) (plusTabF X R ex ws) 1 c (List.ofFn (plusCodes ws hE z)) t [])
    {m : ℕ} (hm : (plusChainAt X R ex ws c m).isSome) :
    t[m]? = (plusDiscTurns ws hE z)[m]? :=
  plusDiscTurns_fidelity carries z (plusCodes_readsRange hz) t ht hc hm

end Plus

end SymPlGH.Paper.Section14Record
