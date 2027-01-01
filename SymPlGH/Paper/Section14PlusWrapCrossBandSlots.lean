module

public import SymPlGH.Paper.Section14PlusWrapCrossInner
public import SymPlGH.Paper.Section14PlusWrapCrossBandGateFacts

/-!
# The slots of a crossing wrap by a string, at a closed text (Lemma 14.51, Lemma 14.36 Rule 2)

At a key of the list of the fold of `Δ` whose disc is a crossing wrap `.wrap p (x :: Xs) χ da`, at a tuple whose codes
lie in the route domain, the slots `CrossBandSlotsOn` follow from the facts of the gate at the expansions of the key
(`CrossBandGateFacts`): the readers of the cups and of the crossings read the numbers of the right letters
(`BandCupsReads`), the typed crossings have their laws (`PlusGateChi`), the left numbers moved back are the right
numbers, and the matchings of the right letters are defined with the lift and the station `ς'`, `c'`. The rest is
proved here: the identity of the port, the colour readers of the cups and the crossings replaced by kind
(`plusCross_cup_kindDrops`, `plusCross_chi_kindDrops`), the lines of the string, the consistency of the gate labels,
the positions of the right letters, and the front of the wrapped disc.

* `crossBandSlotsOn_of`: **the slots of a crossing wrap by a string**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

section Lists

variable {n : ℕ} {readers : Fin n → ℕ}

theorem getElem?_frontOfNums : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) (m : ℕ),
    (frontOfNums ls f)[m]? = ls[m]?.map (fun a => (⟨a, f m a⟩ : Σ a : Fin n, Fin (readers a)))
  | [], _, _ => rfl
  | a :: w, f, 0 => rfl
  | a :: w, f, m + 1 => by
      simp only [frontOfNums, List.getElem?_cons_succ]
      exact getElem?_frontOfNums w (fun k => f (k + 1)) m

/-- The number at the place `k` from the end of a front read off numbers. -/
theorem pos_reverse_frontOfNums (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) {k : ℕ} (hk : k < ls.length) :
    TSel.pos (frontOfNums ls f).reverse k =
      (f (ls.length - 1 - k) (ls[ls.length - 1 - k]'(by omega))).val := by
  have hl : (frontOfNums ls f).length = ls.length := by
    have := congrArg List.length (frontOfNums_letters ls f)
    simpa [TSel.letters] using this
  unfold TSel.pos
  rw [List.getElem?_reverse (by rw [hl]; exact hk), hl, getElem?_frontOfNums,
    List.getElem?_eq_getElem (by omega)]
  rfl

end Lists

section WordPerm

variable {H : Type} [Group H]

theorem wordPerm_eq_one_of_mem {n : ℕ} (σ : Fin n → H) : ∀ (w : List (Fin n)), (∀ a ∈ w, σ a = 1) → wordPerm σ w = 1
  | [], _ => rfl
  | a :: w, h => by
      rw [wordPerm_cons, h a List.mem_cons_self, wordPerm_eq_one_of_mem σ w (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        mul_one]

end WordPerm

section Band

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)
local notation "𝐃𝐢" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))


variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

set_option maxHeartbeats 4400000 in
/-- **The slots of a crossing wrap by a string** (Lemma 14.51, the hypothesis `hW` of
`plusKeyDiscSumOn_crossBand_inner_ne_zero_iff_rd`): at a key of the list of the fold of `Δ` whose disc is a crossing
wrap `.wrap p (x :: Xs) χ da` with a front of old letters, at a tuple whose codes lie in the route domain, with the
numbers of the fronts of the keys read from the front variables of their positions, the facts of the gate at the
expansions of the key (`CrossBandGateFacts`) give the slots `CrossBandSlotsOn`, at the choices `oL k = ns (k + 1)`,
`oR k = ns (|Xs| - k)` of the numbers `ns` of the right letters (`crossRightNums`). -/
theorem crossBandSlotsOn_of {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃𝐢} {leaf : 𝐃𝐢 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐢} {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {ς' : Equiv.Perm 𝐕} {c' : Fin (𝐌).blocks}
    (hF : CrossBandGateFacts X frZ (r₀ := r₀) t k p chi da x Xs z ς' c') :
    CrossBandSlotsOn X (plusHidOn X) frZ (r₀ := r₀) t k p chi da x Xs z ς' c' := by
  intro wP wP' Cw up vd eP cupE chiE ed pd h₁ lab W o hD hχ hP hC hsh hdisc
  have hR := (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hc.symm).trans t.hE
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (plusHidOn X r₀ t) h hv hd hR hmem hfold hdisc
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  rw [hk] at hvk hfold
  obtain ⟨hdv, -, -, -, -, hcol, -⟩ := hvk
  have hPP := hP
  rw [hws] at hPP
  have hPid : Expr.IdOnly eP := plusIdOnly_of_expand_idPorts (concreteCat X) r₀.program _ _ hPP
  obtain rfl := Expr.IdOnly.eq eP hPid
  obtain ⟨pχ, hχ'⟩ := hχ
  have hCC := hC
  have hχ₁ := hχ'
  rw [hws] at hCC hχ₁
  have hun : Expr.Untwisted (𝐓𝐋𝐔).σ chiE := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) _ _
    (forced_flatten_of_shape (concreteCat X) r₀.program hsh) hχ₁
  have hcu : Expr.Untwisted (𝐓𝐋𝐔).σ cupE := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) _ _
    (forced_cupPorts (concreteCat X) r₀.program _) hCC
  obtain ⟨hGF, h0, hoL', hchain, hlift, hst⟩ := hF wP Cw up vd eP cupE chiE ed pd h₁ lab W o hun hD ⟨pχ, hχ'⟩ hP hC
    hdisc
  -- the letters of the string
  have hfk : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters ∧
      a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    have hao : a.1 ∈ (concreteCat X).oldNames := hfold a (List.mem_append_left _ ha)
    have ha' := routeNames_old X (routeTyping X) _ hao
    exact ⟨mem_nameLetters.mpr ha', mem_nameLetters.mpr ha', hao⟩
  -- the input word of the wrapped disc is of colour letters
  have hs' : (Δ.term (𝐊 r₀)).sub (k.2.1 ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hsub, hk]; simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hdv
  have hDD := hD
  rw [hws] at hDD
  have hx := Option.some.inj (hDD.symm.trans h₀)
  have hup : up = da.port.map (𝐥𝐨) := congrArg (fun y => y.1.1) hx
  have hU : wordPerm (𝐓𝐋𝐔).σ up = 1 := by
    rw [hup]
    refine wordPerm_eq_one_of_mem _ _ (fun b hb => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, c₀, rfl⟩ := hcol a ha
    exact plusX_σ_strand X (routeTyping X) (concExtra X) s _ (by cases c₀ <;> rfl)
  -- the lines and the colour bits of the string
  have hlin : ∀ a ∈ x :: Xs, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 a)) ∧
      (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter a))) := fun a ha l =>
    ⟨plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
      (hofront _ (List.mem_append_left _ (List.mem_map_of_mem ha))),
     plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
      (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
        rw [bandRightW_eq_reverse, List.mem_reverse]
        exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) ha))))⟩
  have hPc : ∀ a ∈ x :: Xs, colF (concreteCat X) (𝐥𝐨 a) = false ∧ colF (concreteCat X) (𝐥𝐨 (dualLetter a)) = false :=
    fun a ha => ⟨plus_colF_old X (hfk a ha).1 (hfk a ha).2.2, plus_colF_old X (hfk a ha).2.1 (hfk a ha).2.2⟩
  have hsig0 := hCC.symm.trans (plus_cupPorts_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program
    (x :: Xs) (List.cons_ne_nil _ _) (fun a ha => (hfk a ha).1))
  have hsig := (Prod.mk.inj (Option.some.inj hsig0)).1
  have hK := plusCross_cup_kindDrops X t hws hc (k := k) hsub hk eP cupE chiE
    ed h₁ hC hdisc
  -- the consistency of the labels of the gate
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (plusHidOn X r₀ t) hdom hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  have hc2 := assocLabels_consistent k.2.2.1 _ _ _ _ (plus_consistent_castComp X k.2.2.1 _ h₁ _ _ _ hc1)
  have hc3 := plus_consistent_castGate X k.2.2.1 (cbBand_hQ X x Xs up) (List.append_assoc (bandLeftW (𝐥𝐨) (x :: Xs)) up
      (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))).symm _ _ _ hc2
  -- the front of the wrapped disc
  have hm : (Disc.wrap p (x :: Xs) chi da, k.2.1) ∈ discPrunedFamily leaf Δ := by
    rw [← hk]; exact (mem_plusDiscList.mp hmem).1
  have hl := plusCross_inner_length_on X r₀ hws h hv hd hm hD
  have a0 : Fin (𝐓𝐃).letters := (𝐓𝐋𝐔).lo 1 (𝐥𝐨 x)
  refine ⟨List.replicate (Xs.length + (up.length + Xs.length)) a0, List.replicate Xs.length a0,
    List.replicate up.length a0,
    fun m => some (crossRightNums X frZ r₀ t k z x Xs vd.length (m + 1)),
    fun m => some (crossRightNums X frZ r₀ t k z x Xs vd.length (Xs.length - m)),
    by simp, by simp, by simp, ?_, fun k' hk' => Or.inr (congrArg some (hoL' k' hk')), fun k' hk' => Or.inr ?_,
    hchain, hlift, hst, ?_⟩
  · exact plus_wrapYGateRange_band X (routeTyping X) (concExtra X) k.2.2.1 x Xs (fun i => (𝐜𝐪 r₀) (i + o)) eP hPid
      cupE chiE ed h₁ (cbBand_hQ X x Xs up) hU hcu hun _ hc3.1 hlin hsig (colF (concreteCat X)) hK hPc
      (crossRightNums X frZ r₀ t k z x Xs vd.length)
      (fun μP hμP => (hGF μP hμP).1) (fun μP hμP => (hGF μP hμP).2) _ _ _ _ _ (by simp) (by simp) (by simp) _ _
      h0 rfl (fun _ _ => rfl) (fun _ _ => rfl)
  · refine congrArg some ?_
    rw [pos_reverse_frontOfNums _ _ (by rw [List.length_map]; exact hk')]
    simp only [List.length_map]
    unfold crossRightNums
    have e1 : Xs.length - k' = (Xs.length - 1 - k') + 1 := by omega
    rw [e1, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
    erw [List.getElem_map]
    exact congrArg (fun a => (frZ r₀ t k z
      ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - (Xs.length - 1 - k' + 1)))
      (𝐥𝐨 (dualLetter a))).val) (_root_.getElem_congr_idx (by rw [List.length_map]))
  · rw [hfr, hfr]
    exact plusCross_inner_front_on X r₀ t (plusHidOn X r₀ t) hm vd hl.le z


end Band

end SymPlGH.Paper.Section14Record
