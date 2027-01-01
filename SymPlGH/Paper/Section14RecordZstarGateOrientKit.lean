module

public import SymPlGH.Paper.Section14RecordZstarGateOrient
public import SymPlGH.Paper.Section14RecordZstarGatePrivBase
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos
public import SymPlGH.Even.Direct.TD.TDRouteShapes

/-!
# The orientation of the private expression at the kit and the kept readers (Section 14.10,
Lemma 14.46; Lemma 14.37)

At the kit the letters of the private expression carry the orientation bit of their datum letters (`plusOb`). A
letter is a **head** (`KHead`) when it is a dual letter of the source or a forward letter of the target of a local
tensor, a crossing, a reader or a selection. Every step of a chain inside a leaf between two letters ends at a head
(`kHead_internal`). With a parent function of the expression, a letter `a` **precedes** a letter `x` (`KOrient`) when
`a` is the parent of `x`, or `x` is a head joined to `a` inside its leaf. Every step of a chain is oriented
(`kStep_orient`) and every letter has at most one predecessor (`kOrient_uniq`).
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


/-- **The orientation bit of a letter of the private expression**: the orientation of its datum letter. -/
def plusOb (a : Fin (plusRD X (𝐑) (𝐱)).letters) : Bool :=
  orientOf (m := (routeKeyData X (𝐑)).names.length) a

@[simp] theorem plusOb_lo (a : Letter) : plusOb (plusLo X (𝐑) (𝐱) a) = a.2 :=
  orientOf_nameLetter _ _

@[simp] theorem plusOb_dual (b : Fin (plusRD X (𝐑) (𝐱)).letters) :
    plusOb ((plusRD X (𝐑) (𝐱)).dual b) = !plusOb b := by
  show orientOf (dualAt b) = !orientOf b
  unfold dualAt
  exact orientOf_nameLetter _ _

/-- **A head of the private expression**: a dual letter of the source or a forward letter of the target of a local
tensor, a crossing, a reader or a selection. -/
def KHead (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (x : ℕ × ℕ) : Prop :=
  ∃ p d, (p, d) ∈ leavesFrom c 0 ∧ isAtomL d = true ∧
    ((∃ k, BitIn (𝐗) ws plusOb true d k ∧ srcV ws d p k = x) ∨
      (∃ k, BitOut (𝐗) ws plusOb false d k ∧ tgtV ws d p k = x))

/-- **A step inside a leaf**: a crossing, a reader or a share step. -/
def KInt (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (p q : ℕ × ℕ) : Prop :=
  (∃ o j, StepJoins ws (𝐩𝐬) c (.cross o j) p q) ∨ (∃ o, StepJoins ws (𝐩𝐬) c (.read o) p q) ∨
    ShareJoins (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐭𝐭) c p q

/-- **A step of a chain**: a step of the flow or a share step. -/
def KStp (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (p q : ℕ × ℕ) : Prop :=
  (∃ st, StepJoins ws (𝐩𝐬) c st p q) ∨ ShareJoins (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐭𝐭) c p q

/-- **`a` precedes `x`** for the parent function `P`: `a` is the parent of `x`, or `x` is a head joined to `a` by a
step inside its leaf. -/
def KOrient (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (P : ℕ × ℕ → Option (ℕ × ℕ)) (a x : ℕ × ℕ) : Prop :=
  P x = some a ∨ (a ≠ x ∧ (KInt rail ws c a x ∨ KInt rail ws c x a) ∧ KHead rail ws c x)

theorem srcV_table_atom {o l : ℕ} {s t : ℕ × Bool} {k : ℕ} (hk : k < (portWordAt ws s).length) :
    srcV ws (CExpr.table (S := (plusRD X (𝐑) (𝐱)).signature) l s t) o k = (o, k) := by
  simp [srcV, runSrc, lettersAt, hk]

theorem tgtV_table_atom {o l : ℕ} {s t : ℕ × Bool} {k : ℕ} (hk : k < (portWordAt ws t).length) :
    tgtV ws (CExpr.table (S := (plusRD X (𝐑) (𝐱)).signature) l s t) o k = (o, (portWordAt ws s).length + k) := by
  simp [tgtV, runTgt, hk]

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
theorem strip_pair_at {α β : Type} (A : List α) (far du : α → β) (Q t : List β)
    (hv : A.map far ++ (Q ++ (A.map du).reverse) = t) (p : ℕ) (hp : p < (t.length - Q.length) / 2) :
    ∃ a, t[p]? = some (far a) ∧
      t[(t.length - Q.length) / 2 + Q.length + ((t.length - Q.length) / 2 - 1 - p)]? = some (du a) := by
  subst hv
  have hm : ((A.map far ++ (Q ++ (A.map du).reverse)).length - Q.length) / 2 = A.length := by simp; omega
  rw [hm] at hp ⊢
  refine ⟨A[p], ?_, ?_⟩
  · rw [List.getElem?_append_left (by simpa using hp)]
    simp [hp]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map]
    have hidx : A.length - 1 - (A.length + Q.length + (A.length - 1 - p) - A.length - Q.length) = p := by omega
    rw [hidx]
    simp [hp]

variable {rail ws}
variable (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
variable (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
  (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))

include hE in
/-- **The two letters of the target of a strip joined by a share step have opposite orientations.** -/
theorem kit_strip_ob {o l : ℕ} {s t : ℕ × Bool} (hm : (o, CExpr.table l s t) ∈ leavesFrom c 0)
    (hl : coreStripL (𝐤) l = true) {p p' : ℕ}
    (hp : p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2)
    (hp' : p' = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
      (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - p)) :
    ∃ b b', (portWordAt ws t)[p]? = some b ∧ (portWordAt ws t)[p']? = some b' ∧ b'.2 = !b.2 := by
  obtain ⟨e, he⟩ := table_entry_of_leaf c 0 hE hm
  obtain ⟨W, -, -, hQ, hv, -⟩ := plusIslandTableI_stripEntry X B V l _ _ e hl he
  have hinner : innerPort (portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
      (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (𝐑)))) W ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))) =
      (portWordAt ws s).map (plusLo X (𝐑) (𝐱)) := innerPort_portNext_leg _ _ _ _ hQ _
  rw [hinner] at hv
  have hls : ((portWordAt ws t).map (plusLo X (𝐑) (𝐱))).length - ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length =
      (portWordAt ws t).length - (portWordAt ws s).length := by simp
  obtain ⟨a, g1, g2⟩ := strip_pair_at _ _ _ _ _ hv p (by rw [hls]; exact hp)
  rw [hls, List.length_map, ← hp'] at g2
  have hlen := congrArg List.length hv
  have hpl : p < (portWordAt ws t).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at g1
    cases g1
  have hpl' : p' < (portWordAt ws t).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at g2
    cases g2
  refine ⟨_, _, List.getElem?_eq_getElem hpl, List.getElem?_eq_getElem hpl', ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hpl, Option.map_some] at g1
  rw [List.getElem?_map, List.getElem?_eq_getElem hpl', Option.map_some] at g2
  have e1 := plusOb_lo (X := X) (B := B) (V := V) (portWordAt ws t)[p]
  have e2 := plusOb_lo (X := X) (B := B) (V := V) (portWordAt ws t)[p']
  rw [Option.some.inj g1] at e1
  rw [Option.some.inj g2] at e2
  rw [← e1, ← e2]
  exact plusOb_dual _

include hrail hE in
/-- **A step inside a leaf between two letters ends at a head.** -/
theorem kHead_internal {p q : ℕ × ℕ} (h : KInt rail ws c p q) (hne : p ≠ q) :
    KHead rail ws c p ∨ KHead rail ws c q := by
  rcases h with ⟨o, j, l, s, t, hm, hj, hp, rfl, rfl⟩ | ⟨o, ⟨a, ha⟩, rfl, rfl⟩ | hsh
  · obtain ⟨hcl, hb⟩ := privCross_kit rail ws c hE o l s t j hm hj hp
    have hbt := List.getElem?_eq_getElem hj
    cases hbo : ((portWordAt ws t)[j]).2
    · right
      refine ⟨o, .table l s t, hm, rfl, Or.inr ⟨j, ⟨plusLo X (𝐑) (𝐱) (portWordAt ws t)[j], ?_, by simp [hbo]⟩, ?_⟩⟩
      · simp [outLettersC, hbt]; rfl
      · exact tgtV_table_atom ws hj
    · left
      refine ⟨o, .table l s t, hm, rfl, Or.inl ⟨tableCont ws s (portWordAt ws s).length j,
        ⟨plusLo X (𝐑) (𝐱) (portWordAt ws t)[j], ?_, by simp [hbo]⟩, ?_⟩⟩
      · simp only [inLettersC, List.getElem?_map, ← hb, hbt, Option.map_some]; rfl
      · exact srcV_table_atom ws hcl
  · have hd : ∃ d, (o, d) ∈ leavesFrom c 0 ∧ isAtomL d = true ∧ inLettersC (𝐗) ws d = [a] ∧
        outLettersC (𝐗) ws d = [a] ∧ srcV ws d o 0 = (o, 0) ∧ tgtV ws d o 0 = (o, 1) := by
      rcases ha with ha | ha
      · exact ⟨_, ha, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, freeSelects_mem_leaves c 0 ha, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨d, hm, hat, hin, hout, hs, ht⟩ := hd
    cases hbo : plusOb a
    · left
      exact ⟨o, d, hm, hat, Or.inr ⟨0, ⟨a, by simp [hout], hbo⟩, ht⟩⟩
    · right
      exact ⟨o, d, hm, hat, Or.inl ⟨0, ⟨a, by simp [hin], hbo⟩, hs⟩⟩
  · obtain ⟨l, s, t, pp, pp', hm, hstr, hpe, hqe, hrel⟩ :=
      kind3_leaf hrail c hE (dt := (p, (none, true), q)) hsh rfl (fun e => hne e.symm)
    simp only at hm hpe hqe
    have key : ∀ {u u' : ℕ}, u < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 →
        u' = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - u) →
        KHead rail ws c (p.1, (portWordAt ws s).length + u) ∨ KHead rail ws c (p.1, (portWordAt ws s).length + u') := by
      intro u u' hu hu'
      obtain ⟨b, b', hb, hb', hbb⟩ := kit_strip_ob c hE hm hstr hu hu'
      have hul := (List.getElem?_eq_some_iff.mp hb).1
      have hul' := (List.getElem?_eq_some_iff.mp hb').1
      cases hbo : b.2
      · left
        refine ⟨p.1, .table l s t, hm, rfl, Or.inr ⟨u, ⟨plusLo X (𝐑) (𝐱) b, ?_, by simp [hbo]⟩, ?_⟩⟩
        · simp [outLettersC, hb]; rfl
        · exact tgtV_table_atom ws hul
      · right
        refine ⟨p.1, .table l s t, hm, rfl, Or.inr ⟨u', ⟨plusLo X (𝐑) (𝐱) b', ?_, by simp [hbb, hbo]⟩, ?_⟩⟩
        · simp [outLettersC, hb']; rfl
        · exact tgtV_table_atom ws hul'
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hpe, hqe]
      exact key h1 h2
    · rw [hpe, hqe]
      exact (key h1 h2).symm

variable {c} in
/-- **A head has no parent.** -/
theorem kHead_none {S T : ℕ → ℕ × ℕ} {P : ℕ × ℕ → Option (ℕ × ℕ)} (hP : ParentOK (𝐗) ws plusOb c 0 S T P)
    {x : ℕ × ℕ} (hx : KHead rail ws c x) : P x = none := by
  obtain ⟨p, d, hm, hat, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩⟩ := hx
  · exact (hP.2.2.2 p d hm hat).1 k hk
  · exact (hP.2.2.2 p d hm hat).2 k hk

variable {c} in
/-- A step inside a leaf gives a dart inside the leaf from each of its letters. -/
theorem kInt_dart {a x : ℕ × ℕ} (h : KInt rail ws c a x ∨ KInt rail ws c x a) :
    ∃ dt : ChainDart, 𝐨𝐤 dt ∧ chainDartBand dt = false ∧ dt.1 = x ∧ dt.2.2 = a := by
  rcases h with (⟨o, j, h⟩ | ⟨o, h⟩ | h) | (⟨o, j, h⟩ | ⟨o, h⟩ | h)
  · exact ⟨(x, (some (.cross o j), false), a), h, rfl, rfl, rfl⟩
  · exact ⟨(x, (some (.read o), false), a), h, rfl, rfl, rfl⟩
  · obtain ⟨k, h1, h2, u1, u2⟩ := h
    exact ⟨(x, (none, true), a), ⟨k, h2, h1, u2, u1⟩, rfl, rfl, rfl⟩
  · exact ⟨(x, (some (.cross o j), true), a), h, rfl, rfl, rfl⟩
  · exact ⟨(x, (some (.read o), true), a), h, rfl, rfl, rfl⟩
  · exact ⟨(x, (none, true), a), h, rfl, rfl, rfl⟩

include hrail hE in
/-- **Every step of a chain is oriented.** -/
theorem kStep_orient {S T : ℕ → ℕ × ℕ} {P : ℕ × ℕ → Option (ℕ × ℕ)} (hP : ParentOK (𝐗) ws plusOb c 0 S T P)
    {p q : ℕ × ℕ} (h : KStp rail ws c p q) :
    p = q ∨ KOrient rail ws c P p q ∨ KOrient rail ws c P q p := by
  have hint : KInt rail ws c p q → p = q ∨ KOrient rail ws c P p q ∨ KOrient rail ws c P q p := fun hi => by
    by_cases hpq : p = q
    · exact Or.inl hpq
    rcases kHead_internal hrail c hE hi hpq with hh | hh
    · exact Or.inr (Or.inr (Or.inr ⟨fun e => hpq e.symm, Or.inr hi, hh⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hpq, Or.inl hi, hh⟩))
  rcases h with ⟨st, hst⟩ | hsh
  · rcases st with ⟨i, k⟩ | ⟨o, j⟩ | o
    · obtain ⟨Tl, Sr, hi, hT, hS⟩ := hst
      rcases hP.2.2.1 i Tl Sr k p q hi hT hS with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inl (Or.inl e))
    · exact hint (Or.inl ⟨o, j, hst⟩)
    · exact hint (Or.inr (Or.inl ⟨o, hst⟩))
  · exact hint (Or.inr (Or.inr hsh))

include hrail hE in
/-- **Every letter has at most one predecessor.** -/
theorem kOrient_uniq {S T : ℕ → ℕ × ℕ} {P : ℕ × ℕ → Option (ℕ × ℕ)} (hP : ParentOK (𝐗) ws plusOb c 0 S T P)
    {Hh : Type} [Group Hh] (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh) {dd : ℕ}
    (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd)
    (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms → (plusTDatum X (𝐑) (𝐱)).Perms)
    (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh) (y : List (Fin dd))
    {a b x : ℕ × ℕ} (ha : KOrient rail ws c P a x) (hb : KOrient rail ws c P b x) : a = b := by
  rcases ha with ha | ⟨hax, hia, hha⟩ <;> rcases hb with hb | ⟨hbx, hib, hhb⟩
  · exact Option.some.inj (ha.symm.trans hb)
  · rw [kHead_none hP hhb] at ha; cases ha
  · rw [kHead_none hP hha] at hb; cases hb
  · obtain ⟨d₁, h₁, b₁, s₁, t₁⟩ := kInt_dart hia
    obtain ⟨d₂, h₂, b₂, s₂, t₂⟩ := kInt_dart hib
    have hs := privInternal_same hrail c hE h₁ h₂ b₁ b₂ s₁ s₂ (by rw [t₁]; exact hax) (by rw [t₂]; exact hbx)
      (Tt := Tt) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (ρ := ρ) (y := y)
    rw [← t₁, ← t₂]
    exact hs.2.1

variable {c} in
/-- A letter carrying a turn coordinate stands at a leaf that is no selection. -/
theorem turnLetters_not_select {x : ℕ × ℕ} {k : ℕ} (h : (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐭𝐭) c 0 0) :
    ∃ d, (x.1, d) ∈ leavesFrom c 0 ∧ ∀ ls, d ≠ CExpr.select ls := by
  obtain ⟨o', e, tb', he, -, H⟩ := turnLetters_leaf (𝐗) ws (𝐜𝐮) (𝐭𝐭) c 0 0 x k h
  have hl : ∀ q, e = CExpr.cup q ∨ e = CExpr.cap q → leafCount e = 1 := by
    intro q hq; rcases hq with rfl | rfl <;> rfl
  rcases H with ⟨q, i, rfl, hi, rfl, -⟩ | ⟨q, i, rfl, hi, rfl, -⟩ | ⟨l, s, t, p, rfl, -, rfl, -⟩
  · have hr := runTgt_range ws _ o' _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem _ _ hi]
    have h1 : (runTgt ws (CExpr.cup q) o')[i].1.1 = o' := by simp only [leafCount] at hr; omega
    rw [h1]; exact ⟨_, he, fun ls h => by cases h⟩
  · have hr := runSrc_range ws _ o' _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem _ _ hi]
    have h1 : (runSrc ws (CExpr.cap q) o')[i].1.1 = o' := by simp only [leafCount] at hr; omega
    rw [h1]; exact ⟨_, he, fun ls h => by cases h⟩
  · exact ⟨_, he, fun ls h => by cases h⟩

variable (rail ws) in
/-- **A base letter**: any two darts from it to other letters have the same ends and moves, at every reading. -/
def KBaseW (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (e : ℕ × ℕ) : Prop :=
  ∀ (Hh : Type) [Group Hh] (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh) (dd : ℕ)
    (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd)
    (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms → (plusTDatum X (𝐑) (𝐱)).Perms)
    (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh) (y : List (Fin dd)),
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₂

variable (rail ws) in
/-- **A root letter**: a head with no step inside its leaf to another letter, and a base letter. -/
def KRootLike (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (e : ℕ × ℕ) : Prop :=
  KHead rail ws c e ∧ (∀ z, z ≠ e → ¬ KInt rail ws c z e ∧ ¬ KInt rail ws c e z) ∧ KBaseW rail ws c e

variable (rail ws) in
/-- **The letter `x` of a kept reader with its root `e`**: the target of a selection that is no free selection (its
own root); the target of a reader joined by a band to the source of a local tensor, a crossing, a reader or a selection
(the root); or the target of a forward reader whose source is joined by a band to the target of a local tensor or a
crossing (the root). -/
def KKeptAt (c : CExpr (plusRD X (𝐑) (𝐱)).signature) (e x : ℕ × ℕ) : Prop :=
  (e = x ∧ ∃ o ls j, (o, CExpr.select ls) ∈ leavesFrom c 0 ∧ (∀ a, (o, CExpr.select [a]) ∉ freeSelects c 0) ∧
      BitOut (𝐗) ws plusOb false (.select ls) j ∧ x = tgtV ws (.select ls) o j) ∨
  (KRootLike rail ws c e ∧ (∃ p d k, (p, d) ∈ leavesFrom c 0 ∧ isAtomL d = true ∧
      k < (inLettersC (𝐗) ws d).length ∧ e = srcV ws d p k) ∧
    ∃ (o : ℕ) (a : Fin (plusRD X (𝐑) (𝐱)).letters) (i k : ℕ) (Tl Sr : List (ℕ × ℕ)), (o, CExpr.read a) ∈ leavesFrom c 0 ∧ x = (o, 1) ∧
      (compPairs ws c 0)[i]? = some (Tl, Sr) ∧ Tl[k]? = some x ∧ Sr[k]? = some e) ∨
  (KRootLike rail ws c e ∧ (∃ p d j, (p, d) ∈ leavesFrom c 0 ∧ ((∃ k, d = .occ k) ∨ ∃ l s t, d = .table l s t) ∧
      j < (outLettersC (𝐗) ws d).length ∧ e = tgtV ws d p j) ∧
    ∃ (o : ℕ) (a : Fin (plusRD X (𝐑) (𝐱)).letters) (i k : ℕ) (Tl Sr : List (ℕ × ℕ)), (o, CExpr.read a) ∈ leavesFrom c 0 ∧ x = (o, 1) ∧ plusOb a = false ∧
      (compPairs ws c 0)[i]? = some (Tl, Sr) ∧ Tl[k]? = some e ∧ Sr[k]? = some (o, 0))

variable {c} in
theorem kRoot_of_rootLike {S T : ℕ → ℕ × ℕ} {P : ℕ × ℕ → Option (ℕ × ℕ)} (hP : ParentOK (𝐗) ws plusOb c 0 S T P)
    {e : ℕ × ℕ} (h : KRootLike rail ws c e) : ∀ z, ¬ KOrient rail ws c P z e := by
  rintro z (hz | ⟨hne, hi, -⟩)
  · rw [kHead_none hP h.1] at hz; cases hz
  · rcases hi with hi | hi
    · exact (h.2.1 z hne).1 hi
    · exact (h.2.1 z hne).2 hi

include hE in
/-- **A kept letter is reached from its root, which has no predecessor.** -/
theorem kKeptAt_root {S T : ℕ → ℕ × ℕ} {P : ℕ × ℕ → Option (ℕ × ℕ)} (hP : ParentOK (𝐗) ws plusOb c 0 S T P)
    {e x : ℕ × ℕ} (h : KKeptAt rail ws c e x) :
    (∀ z, ¬ KOrient rail ws c P z e) ∧ Relation.ReflTransGen (KOrient rail ws c P) e x := by
  rcases h with ⟨rfl, o, ls, j, hm, hnf, hb, rfl⟩ | ⟨hr, -, o, a, i, k, Tl, Sr, -, -, hi, hT, hS⟩ |
    ⟨hr, -, o, a, i, k, Tl, Sr, hm, rfl, hbit, hi, hT, hS⟩
  · have hj := (List.getElem?_eq_some_iff.mp hb.choose_spec.1).1
    have hx : tgtV ws (.select ls) o j = (o, ls.length + j) := by
      rw [tgtV_atom (X := 𝐗) rfl hj]; rfl
    refine ⟨?_, Relation.ReflTransGen.refl⟩
    rintro z (hz | ⟨hne, hi, -⟩)
    · rw [kHead_none hP ⟨o, _, hm, rfl, Or.inr ⟨j, hb, rfl⟩⟩] at hz; cases hz
    · rw [hx] at hi hne
      have notTab : ∀ l s t, (o, CExpr.table l s t) ∉ leavesFrom c 0 := fun l s t h => by
        cases leaf_unique h hm
      have notRead : ∀ a, (o, CExpr.read a) ∉ leavesFrom c 0 := fun a h => by cases leaf_unique h hm
      have notFree : ∀ a, (o, CExpr.select [a]) ∉ freeSelects c 0 := hnf
      rcases hi with (⟨o', j', l, s, t, hm', -, -, -, h2⟩ | ⟨o', ⟨a, ha⟩, -, h2⟩ | ⟨k, -, h2, -, -⟩) |
        (⟨o', j', l, s, t, hm', -, -, h2, -⟩ | ⟨o', ⟨a, ha⟩, h2, -⟩ | ⟨k, h2, -, -, -⟩)
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2; exact notTab _ _ _ hm'
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2
        rcases ha with ha | ha
        · exact notRead _ ha
        · exact notFree _ ha
      · obtain ⟨d, hd, hns⟩ := turnLetters_not_select h2
        exact hns ls (leaf_unique hd hm)
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2; exact notTab _ _ _ hm'
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2
        rcases ha with ha | ha
        · exact notRead _ ha
        · exact notFree _ ha
      · obtain ⟨d, hd, hns⟩ := turnLetters_not_select h2
        exact hns ls (leaf_unique hd hm)
  · refine ⟨kRoot_of_rootLike hP hr, Relation.ReflTransGen.single (Or.inl ?_)⟩
    rcases hP.2.2.1 i Tl Sr k x e hi hT hS with h | h
    · exact h
    · rw [kHead_none hP hr.1] at h; cases h
  · refine ⟨kRoot_of_rootLike hP hr, ?_⟩
    have h1 : KOrient rail ws c P e (o, 0) := by
      rcases hP.2.2.1 i Tl Sr k e (o, 0) hi hT hS with h | h
      · rw [kHead_none hP hr.1] at h; cases h
      · exact Or.inl h
    have h2 : KOrient rail ws c P (o, 0) (o, 1) :=
      Or.inr ⟨by simp, Or.inr (Or.inr (Or.inl ⟨o, ⟨a, Or.inl hm⟩, rfl, rfl⟩)),
        ⟨o, _, hm, rfl, Or.inr ⟨0, ⟨a, rfl, hbit⟩, rfl⟩⟩⟩
    exact (Relation.ReflTransGen.single h1).tail h2

variable {c} in
/-- A letter of the source and a letter of the target of local tensors, crossings, readers or selections differ. -/
theorem src_ne_tgt_atom {p p' : ℕ} {d d' : CExpr (plusRD X (𝐑) (𝐱)).signature} (hm : (p, d) ∈ leavesFrom c 0)
    (hm' : (p', d') ∈ leavesFrom c 0) (hat : isAtomL d = true) (hat' : isAtomL d' = true) {k j : ℕ}
    (hk : k < (inLettersC (𝐗) ws d).length) (hj : j < (outLettersC (𝐗) ws d').length) :
    srcV ws d p k ≠ tgtV ws d' p' j := by
  rw [srcV_atom hat hk, tgtV_atom hat' hj]
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl := leaf_unique hm hm'
  omega

include hE in
/-- **A root carries at most one kept letter**, at a reading `Tt`. -/
theorem kKeptAt_unique {Hh : Type} [Group Hh] (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh)
    {dd : ℕ} (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd)
    (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms → (plusTDatum X (𝐑) (𝐱)).Perms)
    (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh) (y : List (Fin dd))
    {e x x' : ℕ × ℕ} (h : KKeptAt rail ws c e x) (h' : KKeptAt rail ws c e x') : x = x' := by
  -- the three kinds of roots
  have sel_tgt : ∀ {o ls j}, (o, CExpr.select ls) ∈ leavesFrom c 0 → BitOut (𝐗) ws plusOb false (.select ls) j →
      j < (outLettersC (𝐗) ws (CExpr.select ls)).length := fun _ hb =>
    (List.getElem?_eq_some_iff.mp hb.choose_spec.1).1
  rcases h with ⟨rfl, o, ls, j, hm, -, hb, rfl⟩ | ⟨hr, ⟨p, d, k, hpd, hat, hk, rfl⟩, o, a, i, kk, Tl, Sr, -, rfl, hi, hT, hS⟩ |
      ⟨hr, ⟨p, d, j, hpd, hd, hj, rfl⟩, o, a, i, kk, Tl, Sr, hmo, rfl, -, hi, hT, hS⟩ <;>
    rcases h' with ⟨he, o', ls', j', hm', -, hb', rfl⟩ |
      ⟨hr', ⟨p', d', k', hpd', hat', hk', he⟩, o', a', i', kk', Tl', Sr', -, rfl, hi', hT', hS'⟩ |
      ⟨hr', ⟨p', d', j', hpd', hd', hj', he⟩, o', a', i', kk', Tl', Sr', hmo', rfl, -, hi', hT', hS'⟩
  · exact he
  · exact absurd he.symm (src_ne_tgt_atom hpd' hm hat' rfl hk' (sel_tgt hm hb))
  · rw [tgtV_atom (X := 𝐗) rfl (sel_tgt hm hb), tgtV_atom (X := 𝐗) (by rcases hd' with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) hj']
      at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rcases hd' with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases leaf_unique hpd' hm
  · exact absurd he (src_ne_tgt_atom hpd hm' hat rfl hk (sel_tgt hm' hb'))
  · -- two readers on the source of one root
    have hne : (o, 1) ≠ srcV ws d p k := fun e' => by
      have := compPairs_lt ws c 0 i kk Tl Sr _ _ hi hT hS; rw [← e'] at this; simp at this
    have hne' : (o', 1) ≠ srcV ws d p k := fun e' => by
      have := compPairs_lt ws c 0 i' kk' Tl' Sr' _ _ hi' hT' hS'; rw [← e'] at this; simp at this
    have hs := hr.2.2 Hh Tt dd code act inProgram outP ρ y (srcV ws d p k, (some (.band i kk), false), (o, 1))
      (srcV ws d p k, (some (.band i' kk'), false), (o', 1)) ⟨Tl, Sr, hi, hT, hS⟩ ⟨Tl', Sr', hi', hT', hS'⟩
      rfl rfl hne hne'
    exact hs.2.1
  · exact absurd he (src_ne_tgt_atom hpd hpd' hat (by rcases hd' with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) hk hj')
  · rw [tgtV_atom (X := 𝐗) rfl (sel_tgt hm' hb'), tgtV_atom (X := 𝐗) (by rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) hj]
      at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases leaf_unique hpd hm'
  · exact absurd he.symm (src_ne_tgt_atom hpd' hpd hat' (by rcases hd with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl) hk' hj)
  · -- two readers after the target of one root
    have hne : (o, 0) ≠ tgtV ws d p j := fun e' => by
      have := compPairs_lt ws c 0 i kk Tl Sr _ _ hi hT hS; rw [← e'] at this; simp at this
    have hne' : (o', 0) ≠ tgtV ws d p j := fun e' => by
      have := compPairs_lt ws c 0 i' kk' Tl' Sr' _ _ hi' hT' hS'; rw [← e'] at this; simp at this
    have hs := hr.2.2 Hh Tt dd code act inProgram outP ρ y (tgtV ws d p j, (some (.band i kk), true), (o, 0))
      (tgtV ws d p j, (some (.band i' kk'), true), (o', 0)) ⟨Tl, Sr, hi, hT, hS⟩ ⟨Tl', Sr', hi', hT', hS'⟩
      rfl rfl hne hne'
    have e2 := hs.2.1
    simp only [Prod.mk.injEq] at e2
    rw [e2.1]

variable {c} in
/-- **A chain with share steps is a chain of steps.** -/
theorem kSteps_of_letterChainS : ∀ (s : List (Option FlowStep × Bool)) (x x' : ℕ × ℕ),
    LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s x' →
      Relation.ReflTransGen (fun a b => KStp rail ws c a b ∨ KStp rail ws c b a) x x'
  | [], x, x', h => by
      have e : x = x' := h
      subst e; exact Relation.ReflTransGen.refl
  | (some st, true) :: rest, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      exact Relation.ReflTransGen.head (Or.inl (Or.inl ⟨st, hz⟩)) (kSteps_of_letterChainS rest z x' hr)
  | (some st, false) :: rest, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      exact Relation.ReflTransGen.head (Or.inr (Or.inl ⟨st, hz⟩)) (kSteps_of_letterChainS rest z x' hr)
  | (none, _) :: rest, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      exact Relation.ReflTransGen.head (Or.inl (Or.inr hz)) (kSteps_of_letterChainS rest z x' hr)

include hrail hE in
/-- **Two kept readers joined by a chain are one** (Lemma 14.46): when every kept reader of the
private expression at the kit has a root (`KKeptAt`), two kept readers whose letters are joined by a chain with share
steps carry one variable. -/
theorem kit_kept_one {Hh : Type} [Group Hh] (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh)
    {dd : ℕ} (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd)
    (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms → (plusTDatum X (𝐑) (𝐱)).Perms)
    (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh) (y : List (Fin dd)) (src : List (Option ℕ))
    (hkept : ∀ (j : ℕ) (x : ℕ × ℕ), src[j]? ≠ some none → (x, j) ∈ varLetters c 0 0 → ∃ e, KKeptAt rail ws c e x) :
    ∀ (j₀ j₁ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)), src[j₀]? ≠ some none →
      src[j₁]? ≠ some none → (x₀, j₀) ∈ varLetters c 0 0 → (x₁, j₁) ∈ varLetters c 0 0 →
      LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x₀ s x₁ → j₀ = j₁ := by
  intro j₀ j₁ x₀ x₁ s hk₀ hk₁ hv₀ hv₁ hch
  obtain ⟨P, hP⟩ := exists_parentOK (X := 𝐗) (ws := ws) (ob := plusOb) (fun a => plusOb_lo a) c 0
    (fun _ => (0, 0)) (fun _ => (0, 0)) (letTyped_of_expandVars (𝐗) ws c hE)
  obtain ⟨e₀, h₀⟩ := hkept j₀ x₀ hk₀ hv₀
  obtain ⟨e₁, h₁⟩ := hkept j₁ x₁ hk₁ hv₁
  obtain ⟨r₀, p₀⟩ := kKeptAt_root c hE hP h₀
  obtain ⟨r₁, p₁⟩ := kKeptAt_root c hE hP h₁
  have huniq : ∀ a b x, KOrient rail ws c P a x → KOrient rail ws c P b x → a = b := fun a b x ha hb =>
    kOrient_uniq hrail c hE hP Tt code act inProgram outP ρ y ha hb
  have hreach := reach_of_steps (KOrient rail ws c P) (KStp rail ws c)
    (fun p q h => kStep_orient hrail c hE hP h) huniq r₀ p₀ (kSteps_of_letterChainS s x₀ x₁ hch)
  have he := eq_of_reach_roots (KOrient rail ws c P) huniq r₀ r₁ hreach p₁
  subst he
  have hx := kKeptAt_unique c hE Tt code act inProgram outP ρ y h₀ h₁
  subst hx
  exact varLetters_unique c 0 0 hv₀ hv₁

include hrail hE in
/-- **A kept letter is reached from a base letter** (the property of the starts used for the moves of chains): a
root of a kept letter is a base letter joined to it by a chain. -/
theorem kKeptAt_base {e x : ℕ × ℕ} (h : KKeptAt rail ws c e x) :
    KBaseW rail ws c e ∧ ∃ s₀, LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c e s₀ x := by
  rcases h with ⟨rfl, o, ls, j, hm, hnf, hb, rfl⟩ | ⟨hr, -, o, a, i, k, Tl, Sr, -, -, hi, hT, hS⟩ |
    ⟨hr, -, o, a, i, k, Tl, Sr, hm, rfl, -, hi, hT, hS⟩
  · have hj := (List.getElem?_eq_some_iff.mp hb.choose_spec.1).1
    have hx : tgtV ws (.select ls) o j = (o, ls.length + j) := by
      rw [tgtV_atom (X := 𝐗) rfl hj]; rfl
    refine ⟨fun Hh _ Tt dd code act inProgram outP ρ y => ?_, [], rfl⟩
    rw [hx]
    exact privBase_sel hrail c hE (e := (o, ls.length + j)) hm hnf
  · exact ⟨hr.2.2, [(some (.band i k), false)], x, ⟨Tl, Sr, hi, hT, hS⟩, rfl⟩
  · exact ⟨hr.2.2, [(some (.band i k), true), (some (.read o), false)], (o, 0), ⟨Tl, Sr, hi, hT, hS⟩, (o, 1),
      ⟨⟨a, Or.inl hm⟩, rfl, rfl⟩, rfl⟩

include hrail hE in
/-- **Chains from a kept reader carry one move**: two chains with share steps from the letter of a kept reader to one
letter have the same move. -/
theorem kKeptAt_transport_eq {e x : ℕ × ℕ} (h : KKeptAt rail ws c e x) {Hh : Type} [Group Hh]
    (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh) {dd : ℕ}
    (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd)
    (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms → (plusTDatum X (𝐑) (𝐱)).Perms)
    (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh) (y : List (Fin dd)) {z : ℕ × ℕ}
    {s s' : List (Option FlowStep × Bool)}
    (hs : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s z)
    (hs' : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s' z) :
    chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s = chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s' := by
  obtain ⟨hb, s₀, h₀⟩ := kKeptAt_base hrail c hE h
  exact chainTransportS_eq (fun o l s t j hm hj hp => (privCross_kit rail ws c hE o l s t j hm hj hp).1) e
    (fun v _ _ => privDegree_kit hrail c hE v) (hb Hh Tt dd code act inProgram outP ρ y) h₀ hs hs'

end Kit

end SymPlGH.Paper.Section14Record
