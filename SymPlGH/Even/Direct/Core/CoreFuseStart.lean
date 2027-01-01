module

public import SymPlGH.Even.Direct.Core.CoreFuseLoop
public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.GatherFuseRecord
public import SymPlGH.Even.Direct.Core.CoreNesting

/-!
# The fusion of a disk with ledgers of its scale

Lemmas 14.20, 14.23 and 14.37 (Section 14): the nodes of a disk start the
fusion with their payloads read off the context and the tables (`initPayL`, `fuseStartL`); the elimination, the
closing and the last rotation give the fused node (`fusedNodeL`), whose owner replaces the disk after the words of the
fusion (`fusedOwnerL`, `fuseWriteL`). For the context of the disk (`fuseCtx`), on a disk the fusion takes, these are
the fused node, its owner and the writer of the fusion, with the value of the ledger for the scale
(`fusedNodeL_eq`, `fusedOwnerL_eq`, `fuseWriteL_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Record SymPlGH.Record.Direct

/-! ## The first two leaves of a recipe -/

/-- A leaf with its vacuum coupon replaced by the identity of its word. -/
def splitLeaf : Expr → Expr
  | .coupon _ _ y => .identity y
  | e => e

/-- **The first `n` leaves of a recipe split** (`splitLeaf`), with the number of leaves still to split. -/
def splitLeaves : ℕ → Expr → Expr × ℕ
  | n, .comp f g => (.comp (splitLeaves n f).1 (splitLeaves (splitLeaves n f).2 g).1,
      (splitLeaves (splitLeaves n f).2 g).2)
  | n, .tensor f g => (.tensor (splitLeaves n f).1 (splitLeaves (splitLeaves n f).2 g).1,
      (splitLeaves (splitLeaves n f).2 g).2)
  | 0, e => (e, 0)
  | n + 1, e => (splitLeaf e, n)

/-- The token of a split leaf. -/
def splitTok (t : Token) : Token := if t.1 = 0 then (1, t.2.2.2, 0, 0) else t

/-- The factor of a leaf token: the label of a coupon, none otherwise. -/
def leafFactor (t : Token) : Option ℕ := if t.1 = 0 then some t.2.1 else none

/-- The first `n` leaf tokens of a list split. -/
def splitToks : ℕ → List Token → List Token
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, t :: l => if t.1 < 4 then splitTok t :: splitToks n l else t :: splitToks (n + 1) l

/-- Splitting the tokens of the empty list gives the empty list. -/
theorem splitToks_nil : ∀ n : ℕ, splitToks n [] = []
  | 0 => rfl
  | _ + 1 => rfl

/-- Splitting the tokens keeps an internal token. -/
theorem splitToks_internal (n : ℕ) {t : Token} (ht : ¬ t.1 < 4) (l : List Token) :
    splitToks n (t :: l) = t :: splitToks n l := by
  cases n with
  | zero => simp [splitToks]
  | succ n => simp [splitToks, ht]

/-- Splitting the tokens of a serialized expression is serializing the expression with split leaves. -/
theorem serialize_splitLeaves : ∀ (e : Expr) (n : ℕ) (l : List Token),
    splitToks n (e.serialize ++ l) = (splitLeaves n e).1.serialize ++ splitToks (splitLeaves n e).2 l
  | .comp f g, n, l => by
    simp only [Expr.serialize, List.append_assoc, splitLeaves]
    rw [serialize_splitLeaves f n, serialize_splitLeaves g, List.singleton_append,
      splitToks_internal _ (by decide)]
    simp only [List.singleton_append]
  | .tensor f g, n, l => by
    simp only [Expr.serialize, List.append_assoc, splitLeaves]
    rw [serialize_splitLeaves f n, serialize_splitLeaves g, List.singleton_append,
      splitToks_internal _ (by decide)]
    simp only [List.singleton_append]
  | .coupon a b y, 0, l => by simp [splitToks, splitLeaves]
  | .coupon a b y, n + 1, l => by simp [Expr.serialize, splitToks, splitLeaves, splitLeaf, splitTok]
  | .identity w, 0, l => by simp [splitToks, splitLeaves]
  | .identity w, n + 1, l => by simp [Expr.serialize, splitToks, splitLeaves, splitLeaf, splitTok]
  | .cup w, 0, l => by simp [splitToks, splitLeaves]
  | .cup w, n + 1, l => by simp [Expr.serialize, splitToks, splitLeaves, splitLeaf, splitTok]
  | .cap w, 0, l => by simp [splitToks, splitLeaves]
  | .cap w, n + 1, l => by simp [Expr.serialize, splitToks, splitLeaves, splitLeaf, splitTok]

/-- The serialization of an expression is nonempty. -/
theorem serialize_ne_nil (e : Expr) : e.serialize ≠ [] := by
  cases e <;> simp [Expr.serialize]

/-- A composite has at least two tokens. -/
theorem two_le_length_serialize_comp (f g : Expr) : 2 ≤ (f.serialize ++ g.serialize).length := by
  have hf := List.length_pos_iff.mpr (serialize_ne_nil f)
  have hg := List.length_pos_iff.mpr (serialize_ne_nil g)
  rw [List.length_append]
  omega

/-- **The first two tokens of a recipe are leaves.** -/
theorem take_two_leaves : ∀ e : Expr, ∀ t ∈ e.serialize.take 2, t.1 < 4
  | .comp f g, t, ht => by
    simp only [Expr.serialize] at ht
    rw [List.take_append_of_le_length (two_le_length_serialize_comp f g), List.take_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact take_two_leaves f t ht
    · exact take_two_leaves g t (List.take_subset_take_left _ (by omega) ht)
  | .tensor f g, t, ht => by
    simp only [Expr.serialize] at ht
    rw [List.take_append_of_le_length (two_le_length_serialize_comp f g), List.take_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact take_two_leaves f t ht
    · exact take_two_leaves g t (List.take_subset_take_left _ (by omega) ht)
  | .coupon _ _ _, t, ht => by simp [Expr.serialize] at ht; subst ht; simp
  | .identity _, t, ht => by simp [Expr.serialize] at ht; subst ht; simp
  | .cup _, t, ht => by simp [Expr.serialize] at ht; subst ht; simp
  | .cap _, t, ht => by simp [Expr.serialize] at ht; subst ht; simp

/-- Splitting the first two tokens of a list of leaf tokens splits each of them. -/
theorem splitToks_two (l : List Token) (h : ∀ t ∈ l.take 2, t.1 < 4) :
    splitToks 2 l = (l.take 2).map splitTok ++ l.drop 2 := by
  match l, h with
  | [], _ => simp [splitToks]
  | [t], h =>
    have h₁ := h t (by simp)
    simp [splitToks, h₁]
  | t₁ :: t₂ :: l, h =>
    have h₁ := h t₁ (by simp)
    have h₂ := h t₂ (by simp)
    simp [splitToks, h₁, h₂]

/-- **The tokens of a recipe with its first two leaves split.** -/
theorem serialize_splitLeaves_two (e : Expr) :
    (splitLeaves 2 e).1.serialize = (e.serialize.take 2).map splitTok ++ e.serialize.drop 2 := by
  have h := serialize_splitLeaves e 2 []
  rw [List.append_nil, splitToks_nil, List.append_nil] at h
  rw [← h, splitToks_two _ (take_two_leaves e)]

section Mirror

variable (tab : FuseTables) {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k) (c : FCtx)

/-- **The payload of a node of a disk at the start of the fusion**, read off the context and the tables: a vacuum is
the identity of the word of its port, the factor of its shore; another coupon is its state on the row word; an owner is
its recipe with its first two leaves split, their vacua its factors. -/
def initPayL (i : ℕ) (v : MacroVertex) : PayL G k :=
  match v.1 with
  | .inl l =>
    if l ∈ tab.vacT then (.identity (c.pa (v.2.headD (0, false))), some l, none, 1)
    else if l ∈ tab.vacF then (.identity (c.pa (v.2.headD (0, false))), none, some l, 1)
    else (.coupon l c.1 (c.rowAddr i), none, none, 1)
  | .inr r => ((splitLeaves 2 r).1, leafFactor (r.serialize.getD 0 (5, 0, 0, 0)),
      leafFactor (r.serialize.getD 1 (5, 0, 0, 0)), 1)

/-- The nodes of a disk at the start of the fusion. -/
def fuseStartL (O : List MacroVertex) : List (NodeL G k) := O.mapIdx fun i v => (v.2, initPayL tab c i v)

/-- The juxtaposition of the nodes left by the elimination. -/
def fusedClosedL (O : List MacroVertex) (IO : List ℕ) : NodeL G k :=
  closeL tab lt c (eliminateL tab lt c IO.length (fuseStartL (G := G) (k := k) tab c O))

/-- **The fused node of a disk**, rotated to start at the first boundary port. -/
def fusedNodeL (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : NodeL G k :=
  rotKL tab lt c ((fusedClosedL tab lt c O IO).1.idxOf (Bd.headD (0, false))) (fusedClosedL tab lt c O IO)

/-- **The owner of the fused disk.** -/
def fusedOwnerL (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : MacroVertex :=
  (.inr (ownerRecipeL tab c (fusedNodeL tab lt c O IO Bd).2), (fusedNodeL tab lt c O IO Bd).1)

/-- **The writer of the fusion of a disk**, read off the tables. -/
def fuseWriteL (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : Macro :=
  (m.extendWords (fuseMoreTab tab m O IO Bd)).replaceRegion O
    [fusedOwnerL tab lt (fuseCtx tab m O IO Bd) O IO Bd] IO []

end Mirror

/-! ## The start is the start of the fusion -/

section Start

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {G : Type} [CommGroup G]
  {k : ℕ} (val : ScalarLedger G k →* K) {tab : FuseTables} {c : FCtx} {F : FuseAddrs} {ws : WordProgram}
  {pa : ℕ × Bool → ℕ} {cross : List ℕ}

/-- Splitting the leaves of the owner splits its two vacuum leaves. -/
theorem splitLeaves_owner {vb va J₀ : Expr} (hb : vb.serialize.length = 1) (ha : va.serialize.length = 1) :
    (splitLeaves 2 (.comp (.tensor vb va) J₀)).1 =
      .comp (.tensor (ReplayTable.FoldedExtraction.factorSplit vb).2 (ReplayTable.FoldedExtraction.factorSplit va).2)
        J₀ := by
  have leaf : ∀ e : Expr, e.serialize.length = 1 → ∀ n, splitLeaves (n + 1) e = (splitLeaf e, n) ∧
      splitLeaf e = (ReplayTable.FoldedExtraction.factorSplit e).2 := by
    intro e he n
    cases e with
    | comp f g =>
      have := two_le_length_serialize_comp f g
      simp only [Expr.serialize, List.length_append, List.length_singleton] at he this
      omega
    | tensor f g =>
      have := two_le_length_serialize_comp f g
      simp only [Expr.serialize, List.length_append, List.length_singleton] at he this
      omega
    | coupon _ _ _ => exact ⟨rfl, rfl⟩
    | identity _ => exact ⟨rfl, rfl⟩
    | cup _ => exact ⟨rfl, rfl⟩
    | cap _ => exact ⟨rfl, rfl⟩
  obtain ⟨b1, b2⟩ := leaf vb hb 1
  obtain ⟨a1, a2⟩ := leaf va ha 0
  have hJ : splitLeaves 0 J₀ = (J₀, 0) := by
    induction J₀ with
    | comp f g ihf ihg => simp only [splitLeaves, ihf, ihg]
    | tensor f g ihf ihg => simp only [splitLeaves, ihf, ihg]
    | coupon _ _ _ => rfl
    | identity _ => rfl
    | cup _ => rfl
    | cap _ => rfl
  simp only [splitLeaves, b1, a1, hJ, b2, a2]

/-- Under an admissible environment, the initial payload with ledgers has the initial normal form. -/
theorem EnvOK.initPayL_eq (env : EnvOK X tab c F ws pa cross) {rowAddr : ℕ → ℕ} (hrow : c.rowAddr = rowAddr)
    {i : ℕ} {v : MacroVertex} {ws' : WordProgram} {word : ℕ → Word} (hv : X.FuseNode ws' word v) :
    toNF val (initPayL (G := G) (k := k) tab c i v) = ReplayTable.FoldedExtraction.initPay T F pa rowAddr i v := by
  have he₀ : c.1 = F.e₀ := by rw [← env.addrs]; rfl
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, -⟩ | ⟨s, ω, r, hvr, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    simp only [initPayL, ReplayTable.FoldedExtraction.initPay, env.tabOK.vacT, env.tabOK.vacF, env.pa, hrow, he₀]
    split_ifs <;> simp [toNF]
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    simp only [initPayL, ReplayTable.FoldedExtraction.initPay, env.tabOK.vacT, env.tabOK.vacF, env.pa, hrow, he₀]
    split_ifs <;> simp [toNF]
  · simp only at hr
    subst hr
    have single : ∀ {s : Bool} {e : Expr}, T.OpenFactor ws' s e → e.serialize.length = 1 := by
      intro s e h
      rcases h with (⟨w, rfl, -⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩ <;> rfl
    have tokb : ∀ {s : Bool} {e : Expr}, T.OpenFactor ws' s e →
        leafFactor (e.serialize.getD 0 (5, 0, 0, 0)) = (ReplayTable.FoldedExtraction.factorSplit e).1 := by
      intro s e h
      rcases h with (⟨w, rfl, -⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩ <;> rfl
    have hs : (Expr.comp (.tensor vb va) J₀).serialize = vb.serialize ++ va.serialize ++ [(5, 0, 0, 0)] ++
        J₀.serialize ++ [(4, 0, 0, 0)] := by simp [Expr.serialize]
    have g0 : (Expr.comp (.tensor vb va) J₀).serialize.getD 0 (5, 0, 0, 0) = vb.serialize.getD 0 (5, 0, 0, 0) := by
      rw [hs]
      rcases hb with (⟨w, rfl, -⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩ <;> rfl
    have g1 : (Expr.comp (.tensor vb va) J₀).serialize.getD 1 (5, 0, 0, 0) = va.serialize.getD 0 (5, 0, 0, 0) := by
      rw [hs]
      rcases hb with (⟨w, rfl, -⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩ <;>
        rcases ha with (⟨w', rfl, -⟩ | ⟨l', -, x', y', rfl⟩) | ⟨w', rfl⟩ <;> rfl
    simp only [initPayL, ReplayTable.FoldedExtraction.initPay, toNF, map_one]
    rw [splitLeaves_owner (single hb) (single ha), g0, g1, tokb hb, tokb ha]

end Start

/-! ## The fused node is the fused node of the fusion -/

section Fused

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {G : Type} [CommGroup G]
  {k : ℕ} (val : ScalarLedger G k →* K) (tab : FuseTables) (lt : ScaleLedgers G k)

/-- The factors of the start of a node the fusion takes are of their shores. -/
theorem factorOK_initPay {ws : WordProgram} {word : ℕ → Word} {F : FuseAddrs} {pa : ℕ × Bool → ℕ}
    {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v) :
    T.FactorOK true (ReplayTable.FoldedExtraction.initPay T F pa rowAddr i v).fb ∧
      T.FactorOK false (ReplayTable.FoldedExtraction.initPay T F pa rowAddr i v).fa := by
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    have e : ReplayTable.FoldedExtraction.initPay T F pa rowAddr i (.inl l, ports) =
        ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [ReplayTable.FoldedExtraction.initPay, hnt, hnf]
    rw [e]
    exact ⟨T.factorOK_none true, T.factorOK_none false⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    by_cases ht : ω ∈ T.vacua true
    · have e : ReplayTable.FoldedExtraction.initPay T F pa rowAddr i (.inl ω, [(r, false)]) =
          ⟨.identity (pa (r, false)), some ω, none, 1⟩ := by
        simp [ReplayTable.FoldedExtraction.initPay, ht]
      rw [e]
      exact ⟨fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false⟩
    · have hf : ω ∈ T.vacua false := by
        cases s with
        | false => exact hω
        | true => exact absurd hω ht
      have e : ReplayTable.FoldedExtraction.initPay T F pa rowAddr i (.inl ω, [(r, false)]) =
          ⟨.identity (pa (r, false)), none, some ω, 1⟩ := by
        simp [ReplayTable.FoldedExtraction.initPay, ht, hf]
      rw [e]
      exact ⟨T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf⟩
  · simp only at hr
    subst hr
    exact ⟨ReplayTable.FoldedExtraction.factorOK_factorSplit hb, ReplayTable.FoldedExtraction.factorOK_factorSplit ha⟩

variable {X val tab lt}

/-- **The context of a disk reads the fusion**, the ledgers its scales, and the ports of the disk fit. -/
theorem fuse_loop_env (htab : tab.Correct T X) (hlt : lt.Correct X val) (m : Macro) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    LoopEnv X val tab lt (fuseCtx tab m O IO Bd) (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
      (X.fusePA m O IO Bd) (X.fuseCross m.1 X.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)
        (ReplayTable.FoldedExtraction.fuseRows m O))
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (IO ++ Bd.map Prod.fst) := by
  have hc : FuseCtxOK T X tab m IO Bd := ⟨htab, wf, in_names, fun e he => (oldBased e he).1⟩
  obtain ⟨fits, pf, -⟩ := X.fuseWrite_inputs m O IO Bd wf hn in_names oldBased
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have portName : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun v hv q hq => wf.ports v (inO v hv) q hq
  have ribLt : ∀ e ∈ m.2.1.map Prod.fst, m.address e < m.1.length := fun e he => m.address_lt wf e he
  have rib : ∀ r ∈ ReplayTable.FoldedExtraction.fuseRibs m IO Bd, r < m.1.length := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact ribLt e (in_names e he)
  have rowsLt : ∀ row ∈ ReplayTable.FoldedExtraction.fuseRows m O, ∀ c ∈ row,
      c.1 < m.1.length + (X.vacLetters.length + 1) := by
    intro row hrow c hc'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
    have := ribLt q.1 (portName v hv q hq)
    simp only; omega
  refine ⟨⟨htab, addrs_eq O hc, funext (pa_eq O hc), fun x hx L hL => ?_, fun x hx => ?_⟩, fits, pf, hlt⟩
  · rw [entryOf_eq O hc x]
    obtain ⟨hmem, haddr⟩ := X.fuseEntryOf_spec hx
    rw [tr_eq O hc hmem hL]
    congr 1
    rw [← X.word_fuseCrossAddr rib rowsLt hmem, haddr]
    rfl
  · rw [emptyAt_iff O x, entryOf_eq O hc x, hc.tab.vacLetters_eq]
    obtain ⟨hmem, haddr⟩ := X.fuseEntryOf_spec hx
    have e := X.word_fuseCrossAddr rib rowsLt hmem
    rw [haddr] at e
    rw [show (m.1 ++ X.fuseMoreOf m O IO Bd).word x = _ from e]
    unfold portWord
    split
    · simp [WordNode.dualWord]
    · rfl

/-- **The fused node of a disk, with the ledger of its scale**, is the fused node of the fusion, on a disk the fusion
takes. -/
theorem fusedNodeL_eq (htab : tab.Correct T X) (hlt : lt.Correct X val) (m : Macro) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    mapSnd (toNF val) (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd) = X.fusedNode m O IO Bd ∧
      FuseNodeOK T (IO ++ Bd.map Prod.fst) (X.fusedNode m O IO Bd) := by
  have hc : FuseCtxOK T X tab m IO Bd := ⟨htab, wf, in_names, fun e he => (oldBased e he).1⟩
  have L := fuse_loop_env htab hlt m O IO Bd wf hn in_names oldBased
  have hstart : (fuseStartL (G := G) (k := k) tab (fuseCtx tab m O IO Bd) O).map (mapSnd (toNF val)) =
      X.fuseStart m O IO Bd := by
    unfold fuseStartL ReplayTable.FoldedExtraction.fuseStart
    rw [map_mapIdx_eq]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    have hn' : n < O.length := by simpa using h1
    simp only [List.getElem_mapIdx, mapSnd]
    rw [L.env.initPayL_eq val (funext (rowAddr_eq O hc)) (kinds _ (List.getElem_mem hn'))]
  have startOK : ∀ x ∈ X.fuseStart m O IO Bd, FuseNodeOK T (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact ⟨port_in _ hvO, factorOK_initPay X (kinds _ hvO)⟩
  rw [← hstart] at startOK
  have helim := L.eliminateL_eq IO.length _ startOK
  have elimOK := FuseNodeOK.eliminateNF L.fits L.pf IO.length _ startOK
  rw [← helim] at elimOK
  have hclose := L.closeL_eq _ elimOK
  have closeOK := FuseNodeOK.closeNF L.fits _ elimOK
  rw [← hclose] at closeOK
  set c := fuseCtx tab m O IO Bd with hc'
  set kk := (fusedClosedL tab lt c O IO).1.idxOf (Bd.headD (0, false)) with hkk
  have closeOK' : FuseNodeOK T (IO ++ Bd.map Prod.fst) (mapSnd (toNF val) (fusedClosedL tab lt c O IO)) := closeOK
  have hrot := L.rotKL_eq kk (fusedClosedL tab lt c O IO) closeOK'
  have rotOK : FuseNodeOK T (IO ++ Bd.map Prod.fst) (X.rotKNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
      (X.fusePA m O IO Bd) kk (mapSnd (toNF val) (fusedClosedL tab lt c O IO))) :=
    FuseNodeOK.rotKNF L.fits L.pf kk _ closeOK'
  have hclosed : mapSnd (toNF val) (fusedClosedL tab lt c O IO) = X.fusedClosed m O IO Bd := by
    unfold fusedClosedL ReplayTable.FoldedExtraction.fusedClosed
    rw [hclose, helim, hstart]
  have hrow : (fusedClosedL tab lt c O IO).1 = (X.fusedClosed m O IO Bd).1 := by rw [← hclosed]
  have e : mapSnd (toNF val) (fusedNodeL tab lt c O IO Bd) = X.fusedNode m O IO Bd := by
    unfold fusedNodeL ReplayTable.FoldedExtraction.fusedNode
    rw [← hkk, hrot, hclosed, hkk, hrow]
  refine ⟨e, ?_⟩
  rw [← e]
  show FuseNodeOK T _ (mapSnd (toNF val) (rotKL tab lt c kk (fusedClosedL tab lt c O IO)))
  rw [hrot]
  exact rotOK

/-- **The owner of the fused disk** is the owner of the fusion. -/
theorem fusedOwnerL_eq (htab : tab.Correct T X) (hlt : lt.Correct X val) (m : Macro) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    fusedOwnerL tab lt (fuseCtx tab m O IO Bd) O IO Bd = X.fusedOwner m O IO Bd := by
  have L := fuse_loop_env htab hlt m O IO Bd wf hn in_names oldBased
  obtain ⟨e, ok⟩ := fusedNodeL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased
  have e1 : (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).1 = (X.fusedNode m O IO Bd).1 := by rw [← e]
  have e2 : toNF val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2 = (X.fusedNode m O IO Bd).2 := by
    rw [← e]
  have ok' : T.FactorOK true (toNF val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2).fb ∧
      T.FactorOK false (toNF val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2).fa := by
    rw [e2]
    exact ok.2
  unfold fusedOwnerL ReplayTable.FoldedExtraction.fusedOwner
  rw [L.env.ownerRecipeL_eq val (payRep_toNF val _) ok'.1 ok'.2, e2, e1]

/-- **The writer of the fusion of a disk, read off the tables**, is the writer of the fusion. -/
theorem fuseWriteL_eq (htab : tab.Correct T X) (hlt : lt.Correct X val) (m : Macro) (O : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    fuseWriteL tab lt m O IO Bd = X.fuseWrite m O IO Bd := by
  have hc : FuseCtxOK T X tab m IO Bd := ⟨htab, wf, in_names, fun e he => (oldBased e he).1⟩
  unfold fuseWriteL ReplayTable.FoldedExtraction.fuseWrite
  rw [fuseMoreTab_eq O hc, fusedOwnerL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased]

end Fused

end SymPlGH.Record.Direct.CoreProg
