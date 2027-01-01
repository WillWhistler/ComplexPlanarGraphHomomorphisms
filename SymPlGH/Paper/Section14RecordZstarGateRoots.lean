module

public import SymPlGH.Paper.Section14RecordZstarGateOrientKit

/-!
# The roots of the kept readers of the private expression at the kit (Section 14.10,
Lemma 14.46; Lemma 14.37)

A letter of the private expression with no step inside its leaf to another letter and with one port at most along the
bands is a base letter (`kBaseW_of`). A dual letter of the source of a local tensor (`kRootLike_occ`), of a table that
is no crossing, strip or leaf (`kRootLike_table`), and the new current of a transport table read forwards
(`kRootLike_transport`) are root letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {B : KitBlocks X} {V : KitBanks B}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐩𝐬" => privPasses X (𝐑) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐨𝐤" => chainDartOK (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c

variable (rail : Letter → Bool) (ws : WordProgram)


variable {rail ws}
variable (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
variable (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
  (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))

/-- **A letter with no step inside its leaf to another letter and at most one port along the bands is a base
letter.** -/
theorem kBaseW_of {e : ℕ × ℕ} (hno : ∀ z, z ≠ e → ¬ KInt rail ws c z e ∧ ¬ KInt rail ws c e z)
    (hle : (bandPortList ws c 0).count e ≤ 1) : KBaseW rail ws c e := by
  intro Hh _ Tt dd code act inProgram outP ρ y
  refine dart_degree_one (fun dt h b hv ht => ?_) hle
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp only at hv ht <;> subst hv
  · exact (hno z ht).2 (Or.inr (Or.inr h))
  · exact (hno z ht).2 (Or.inr (Or.inr h))
  · simp [chainDartBand] at b
  · simp [chainDartBand] at b
  · exact (hno z ht).1 (Or.inl ⟨o, j, h⟩)
  · exact (hno z ht).2 (Or.inl ⟨o, j, h⟩)
  · exact (hno z ht).1 (Or.inr (Or.inl ⟨o, h⟩))
  · exact (hno z ht).2 (Or.inr (Or.inl ⟨o, h⟩))

include hrail hE in
/-- **The steps inside a leaf**: a crossing of a table, a reader step, or a share step of a strip. -/
theorem kInt_cases {a b : ℕ × ℕ} (h : KInt rail ws c a b) (hne : a ≠ b) :
    (∃ l s t j, (a.1, CExpr.table l s t) ∈ leavesFrom c 0 ∧ j < (portWordAt ws t).length ∧
        privPasses X (𝐑) (coreLeafL (𝐤)) ws l s t j ∧
        tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        ((a = (a.1, tableCont ws s (portWordAt ws s).length j) ∧ b = (a.1, (portWordAt ws s).length + j)))) ∨
      (∃ a', ((a.1, CExpr.read a') ∈ leavesFrom c 0 ∨ (a.1, CExpr.select [a']) ∈ leavesFrom c 0) ∧ b.1 = a.1) ∨
      (∃ l s t, (a.1, CExpr.table l s t) ∈ leavesFrom c 0 ∧ coreStripL (𝐤) l = true ∧ b.1 = a.1) := by
  rcases h with ⟨o, j, l, s, t, hm, hj, hp, rfl, rfl⟩ | ⟨o, ⟨a', ha⟩, rfl, rfl⟩ | hsh
  · exact Or.inl ⟨l, s, t, j, hm, hj, hp, (privCross_kit rail ws c hE o l s t j hm hj hp).1, rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨a', ?_, rfl⟩)
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (freeSelects_mem_leaves c 0 ha)
  · obtain ⟨l, s, t, pp, pp', hm, hstr, hpe, hqe, -⟩ :=
      kind3_leaf hrail c hE (dt := (a, (none, true), b)) hsh rfl (fun e => hne e.symm)
    refine Or.inr (Or.inr ⟨l, s, t, hm, hstr, ?_⟩)
    simp only at hpe hqe
    rw [hqe]

include hrail hE in
theorem kInt_fst {a b : ℕ × ℕ} (h : KInt rail ws c a b) (hne : a ≠ b) : b.1 = a.1 := by
  rcases kInt_cases hrail c hE h hne with ⟨l, s, t, j, -, -, -, -, -, hb⟩ | ⟨a', -, hb⟩ | ⟨l, s, t, -, -, hb⟩
  · rw [hb]
  · exact hb
  · exact hb

include hrail hE in
/-- No step inside a leaf leaves a letter of a leaf that is no table, reader or selection. -/
theorem kNoInt_of {e : ℕ × ℕ}
    (hd : ∀ a b, KInt rail ws c a b → a ≠ b → a.1 = e.1 → (a = e ∨ b = e) → False) :
    ∀ z, z ≠ e → ¬ KInt rail ws c z e ∧ ¬ KInt rail ws c e z := by
  intro z hz
  refine ⟨fun h => hd z e h hz ?_ (Or.inr rfl), fun h => hd e z h (fun h' => hz h'.symm) rfl (Or.inl rfl)⟩
  exact (kInt_fst hrail c hE h hz).symm

include hrail hE in
/-- **A letter of a local tensor is a root letter when it is a head.** -/
theorem kRootLike_occ {p : ℕ} {kk : Fin (plusRD X (𝐑) (𝐱)).signature.coupons} (hm : (p, CExpr.occ kk) ∈ leavesFrom c 0)
    {e : ℕ × ℕ} (he : e.1 = p) (hh : KHead rail ws c e) : KRootLike rail ws c e := by
  have hno := kNoInt_of hrail c hE (e := e) (by
    intro a b hab hne hp _
    rw [he] at hp
    rcases kInt_cases hrail c hE hab hne with ⟨l, s, t, j, hm', -⟩ | ⟨a', ha | ha, -⟩ | ⟨l, s, t, hm', -⟩
    · rw [hp] at hm'; cases leaf_unique hm' hm
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at hm'; cases leaf_unique hm' hm)
  exact ⟨hh, hno, kBaseW_of c hno (by
    rw [count_portList_leaf c 0 hm e he]
    exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inr ⟨kk, rfl⟩))) _ e)⟩

include hrail hE in
/-- **A letter of a table that is no crossing, strip or leaf is a root letter when it is a head.** -/
theorem kRootLike_table {p l : ℕ} {s t : ℕ × Bool} (hm : (p, CExpr.table l s t) ∈ leavesFrom c 0)
    (htr : l ≠ plusTrLabel X (𝐑)) (hst : coreStripL (𝐤) l = false) (hlf : coreLeafL (𝐤) l = false)
    {e : ℕ × ℕ} (he : e.1 = p) (hh : KHead rail ws c e) : KRootLike rail ws c e := by
  have hno := kNoInt_of hrail c hE (e := e) (by
    intro a b hab hne hp _
    rw [he] at hp
    rcases kInt_cases hrail c hE hab hne with ⟨l', s', t', j, hm', -, hpp, -⟩ | ⟨a', ha | ha, -⟩ |
      ⟨l', s', t', hm', hs', -⟩
    · rw [hp] at hm'
      obtain ⟨rfl, rfl, rfl⟩ : l' = l ∧ s' = s ∧ t' = t := by
        have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this; exact this
      rcases hpp with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact htr h1
      · rw [hlf] at h1; cases h1
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at hm'
      obtain ⟨rfl, rfl, rfl⟩ : l' = l ∧ s' = s ∧ t' = t := by
        have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this; exact this
      rw [hst] at hs'; cases hs')
  exact ⟨hh, hno, kBaseW_of c hno (by
    rw [count_portList_leaf c 0 hm e he]
    exact count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) _ e)⟩

include hrail hE in
/-- **The new current of a transport table is a root letter when it is a head.** -/
theorem kRootLike_transport {p : ℕ} {s t : ℕ × Bool} (hm : (p, CExpr.table (plusTrLabel X (𝐑)) s t) ∈ leavesFrom c 0)
    (hh : KHead rail ws c (p, (portWordAt ws s).length)) : KRootLike rail ws c (p, (portWordAt ws s).length) := by
  have hno := kNoInt_of hrail c hE (e := (p, (portWordAt ws s).length)) (by
    intro a b hab hne hp hab'
    simp only at hp
    rcases kInt_cases hrail c hE hab hne with ⟨l', s', t', j, hm', -, hpp, hcl, ha, hb⟩ | ⟨a', ha | ha, -⟩ |
      ⟨l', s', t', hm', hs', -⟩
    · rw [hp] at hm'
      obtain ⟨rfl, rfl, rfl⟩ : l' = plusTrLabel X (𝐑) ∧ s' = s ∧ t' = t := by
        have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this; exact this
      have hj : 0 < j := by
        rcases hpp with ⟨-, hj, -⟩ | ⟨h1, -⟩
        · exact hj
        · rw [coreLeafL_trLabel] at h1; cases h1
      rcases hab' with rfl | rfl
      · have := congrArg Prod.snd ha; simp only at this; omega
      · have := congrArg Prod.snd hb; simp only at this; omega
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at ha; cases leaf_unique ha hm
    · rw [hp] at hm'
      obtain ⟨rfl, rfl, rfl⟩ : l' = plusTrLabel X (𝐑) ∧ s' = s ∧ t' = t := by
        have := leaf_unique hm' hm; simp only [CExpr.table.injEq] at this; exact this
      exact plusStripL_ne_trLabel X _ hs' rfl)
  exact ⟨hh, hno, kBaseW_of c hno (by
    rw [count_portList_leaf c 0 hm _ rfl]
    exact count_leafPorts_le_one (Or.inl ⟨_, s, t, rfl⟩) _ _)⟩

variable (rail ws) in
/-- **A root leaf**: a local tensor, or a table that is no crossing, strip or leaf. -/
def KRootKind (d : CExpr (plusRD X (𝐑) (𝐱)).signature) : Prop :=
  (∃ kk, d = .occ kk) ∨ ∃ l s t, d = .table l s t ∧ l ≠ plusTrLabel X (𝐑) ∧ coreStripL (𝐤) l = false ∧
    coreLeafL (𝐤) l = false

variable (rail ws) in
/-- **The two shapes of a reader of the private expression**: its target joined by a band to a dual letter of the
source of a root leaf; or a forward reader whose source is joined by a band to the new current of a transport table,
read forwards. -/
def KReadShape (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (o : ℕ) (a : Fin (plusRD X (𝐑) (𝐱)).letters) : Prop :=
  (∃ (Tl Sr : List (ℕ × ℕ)) (k p : ℕ) (d : CExpr (plusRD X (𝐑) (𝐱)).signature) (m : ℕ),
      (Tl, Sr) ∈ compPairs ws c 0 ∧ Tl[k]? = some (o, 1) ∧ Sr[k]? = some (p, m) ∧ (p, d) ∈ leavesFrom c 0 ∧
      KRootKind d ∧ BitIn (𝐗) ws plusOb true d m) ∨
    (∃ (Tl Sr : List (ℕ × ℕ)) (k p : ℕ) (s t : ℕ × Bool), (Tl, Sr) ∈ compPairs ws c 0 ∧
      Tl[k]? = some (p, (portWordAt ws s).length) ∧ Sr[k]? = some (o, 0) ∧
      (p, CExpr.table (plusTrLabel X (𝐑)) s t) ∈ leavesFrom c 0 ∧
      BitOut (𝐗) ws plusOb false (.table (plusTrLabel X (𝐑)) s t) 0 ∧ plusOb a = false)

include hrail hE in
/-- **A reader of one of the two shapes has a root.** -/
theorem kKeptAt_of_readShape {o : ℕ} {a : Fin (plusRD X (𝐑) (𝐱)).letters} (hm : (o, CExpr.read a) ∈ leavesFrom c 0)
    (h : KReadShape rail ws c o a) : ∃ e, KKeptAt rail ws c e (o, 1) := by
  rcases h with ⟨Tl, Sr, k, p, d, m, hmem, hT, hS, hpd, hkind, hbit⟩ | ⟨Tl, Sr, k, p, s, t, hmem, hT, hS, hpt, hbit, hob⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hat : isAtomL d = true := by
      rcases hkind with ⟨kk, rfl⟩ | ⟨l, s, t, rfl, -⟩ <;> rfl
    have hml : m < (inLettersC (𝐗) ws d).length := (List.getElem?_eq_some_iff.mp hbit.choose_spec.1).1
    have hsv : srcV ws d p m = (p, m) := srcV_atom hat hml
    have hh : KHead rail ws c (p, m) := ⟨p, d, hpd, hat, Or.inl ⟨m, hbit, hsv⟩⟩
    have hr : KRootLike rail ws c (p, m) := by
      rcases hkind with ⟨kk, rfl⟩ | ⟨l, s, t, rfl, htr, hst, hlf⟩
      · exact kRootLike_occ hrail c hE hpd rfl hh
      · exact kRootLike_table hrail c hE hpd htr hst hlf rfl hh
    exact ⟨(p, m), Or.inr (Or.inl ⟨hr, ⟨p, d, m, hpd, hat, hml, hsv.symm⟩, o, a, i, k, Tl, Sr, hm, rfl, hi, hT, hS⟩)⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hol : 0 < (outLettersC (𝐗) ws (CExpr.table (plusTrLabel X (𝐑)) s t)).length :=
      (List.getElem?_eq_some_iff.mp hbit.choose_spec.1).1
    have htv : tgtV ws (CExpr.table (S := (plusRD X (𝐑) (𝐱)).signature) (plusTrLabel X (𝐑)) s t) p 0 =
        (p, (portWordAt ws s).length) := by
      rw [tgtV_atom rfl hol]; simp [inLettersC]
    have hh : KHead rail ws c (p, (portWordAt ws s).length) := ⟨p, _, hpt, rfl, Or.inr ⟨0, hbit, htv⟩⟩
    have hr := kRootLike_transport hrail c hE hpt hh
    exact ⟨_, Or.inr (Or.inr ⟨hr, ⟨p, _, 0, hpt, Or.inr ⟨_, s, t, rfl⟩, hol, htv.symm⟩, o, a, i, k, Tl, Sr, hm, rfl, hob,
      hi, hT, hS⟩)⟩

include hrail hE in
/-- **Every kept reader of the private expression has a root** when every reader has one of the two shapes, no
selection is a free selection of one letter, and the kept variables of the selections are at forward letters. -/
theorem kit_hkept (src : List (Option ℕ))
    (hrd : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → KReadShape rail ws c o a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a, (o, CExpr.select [a]) ∉ freeSelects c 0)
    (hmask : ∀ o ls j v, (o, CExpr.select ls) ∈ leavesFrom c 0 → ((o, ls.length + j), v) ∈ varLetters c 0 0 →
      src[v]? ≠ some none → BitOut (𝐗) ws plusOb false (.select ls) j) :
    ∀ (j : ℕ) (x : ℕ × ℕ), src[j]? ≠ some none → (x, j) ∈ varLetters c 0 0 → ∃ e, KKeptAt rail ws c e x := by
  intro j x hk hv
  rcases varLetters_leaf c 0 0 x j hv with ⟨a, ha, hx2⟩ | ⟨ls, j', hl, hj', hx2⟩
  · obtain ⟨x1, x2⟩ := x
    simp only at ha hx2
    subst hx2
    exact kKeptAt_of_readShape hrail c hE ha (hrd x1 a ha)
  · obtain ⟨x1, x2⟩ := x
    simp only at hl hx2
    subst hx2
    have hb := hmask x1 ls j' j hl hv hk
    have hlen : j' < (outLettersC (𝐗) ws (CExpr.select ls)).length := (List.getElem?_eq_some_iff.mp hb.choose_spec.1).1
    have ht : tgtV ws (CExpr.select ls) x1 j' = (x1, ls.length + j') := by
      rw [tgtV_atom rfl hlen]; rfl
    exact ⟨_, Or.inl ⟨rfl, x1, ls, j', hl, hsel x1 ls hl, hb, ht.symm⟩⟩

end Kit

end SymPlGH.Paper.Section14Record
