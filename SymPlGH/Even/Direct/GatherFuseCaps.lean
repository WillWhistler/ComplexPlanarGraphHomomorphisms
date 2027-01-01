module

public import SymPlGH.Even.Direct.PureCaps
public import SymPlGH.Even.Direct.GatherFuseRecord

/-!
# The caps the fusion writes close old words

Lemmas 14.23 and 14.37. The body fusion
(Section 14) closes two adjacent ports of a node by the genuine cap of the word at the second port, a ribbon word of the
disk (`capNFPay`); it rotates a port to the end by the snake of a ribbon word of the disk (`rotPay`); and it bends the
legs of the transports and of the splittings of the currents (Section 14) by genuine caps of
one-letter words of currents
of vacua (`tauOpt`, `vjoinE`). So every cap the fusion writes closes a word of old letters, and every cap of the recipe
of the fused owner either is a cap of an owner of the disk or closes a word of old letters
(`ReplayTable.FoldedExtraction.fusedOwner_capsIn`). Old letters lying off the rails, the fused owner of a disk whose
owners have pure caps has pure caps (`ReplayTable.FoldedExtraction.fusedOwner_pureCaps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Generic

variable {P : ℕ → Prop}

/-- Identity expressions have their caps closing words in `P`, for every `P`. -/
theorem idsE_capsIn (e₀ : ℕ) : ∀ as : List ℕ, (idsE e₀ as).CapsIn P
  | [] => trivial
  | _ :: as => ⟨trivial, idsE_capsIn e₀ as⟩

/-- A bend whose cap word satisfies `P` closes words in `P`. -/
theorem bendE_capsIn {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (hs : P s₁) (hβ : β.CapsIn P) :
    (bendE e₀ s₁ is os β).CapsIn P :=
  ⟨⟨idsE_capsIn e₀ is, hβ⟩, ⟨hs, idsE_capsIn e₀ os⟩⟩

/-- An input bend closes words in `P` when its body does. -/
theorem bendInE_capsIn {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (hg : g.CapsIn P) : (bendInE e₀ c d us g).CapsIn P :=
  ⟨⟨idsE_capsIn e₀ us, trivial⟩, ⟨hg, trivial⟩⟩

/-- An output bend whose cap word satisfies `P` closes words in `P`. -/
theorem bendOutE_capsIn {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (hc : P c) (hf : f.CapsIn P) :
    (bendOutE e₀ c d vs f).CapsIn P :=
  ⟨⟨trivial, hf⟩, ⟨hc, idsE_capsIn e₀ vs⟩⟩

/-- Rotating past closes words in `P` when its cap word and parts do. -/
theorem rotPastE_capsIn {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (ha : P a) (hT : T.CapsIn P)
    (hJ : J.CapsIn P) : (rotPastE e₀ a a' us rs T J).CapsIn P :=
  ⟨⟨⟨⟨idsE_capsIn e₀ us, trivial⟩, ⟨hT, trivial⟩⟩, ⟨trivial, ⟨hJ, trivial⟩⟩⟩, ⟨ha, ⟨idsE_capsIn e₀ rs, trivial⟩⟩⟩

/-- Capping closes words in `P` when its cap word and body do. -/
theorem capAtE_capsIn {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (ha' : P a') (hJ : J.CapsIn P) :
    (capAtE e₀ a' ls rs J).CapsIn P :=
  ⟨hJ, ⟨idsE_capsIn e₀ ls, ⟨ha', idsE_capsIn e₀ rs⟩⟩⟩

/-- The transition closes words in `P` when its cap word satisfies `P`. -/
theorem tauE_capsIn {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ} (hc' : P c') :
    (T.tauE e₀ x a b c m c' m').CapsIn P :=
  bendOutE_capsIn hc' (bendInE_capsIn trivial)

/-- The current split closes words in `P` when its cap word satisfies `P`. -/
theorem currentSplitE_capsIn {e₀ c s₁ pw l r lab : ℕ} (hs : P s₁) :
    (ReplayTable.currentSplitE e₀ c s₁ pw l r lab).CapsIn P :=
  bendE_capsIn hs trivial

end Generic

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ} {Q : ℕ → Prop}

/-- **The one-letter word of the current of a vacuum reads an old letter.** -/
theorem oldAt_letter (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) (b : Bool) :
    ∀ a ∈ ws.word (F.letter (X.vacLetter ω) b), a.1 ∈ T.oldLetters := by
  intro a ha
  rw [fits.letter s ω hω b, List.mem_singleton] at ha
  rw [ha]
  exact X.letterOld s ω hω

/-- The optional identity closes words in `Q`. -/
theorem capsIn_idOpt (o : Option ℕ) : (X.idOpt F o).CapsIn Q := by
  cases o <;> trivial

/-- The optional vacuum expression closes words in `Q`. -/
theorem capsIn_vexprE (o : Option ℕ) : (X.vexprE F o).CapsIn Q := by
  cases o <;> trivial

variable (hold : ∀ w, (∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) → Q w)

include hold

/-- The optional transition at a crossing closes words in `Q`. -/
theorem capsIn_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : (X.tauOpt F ws x o).CapsIn Q := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  cases o with
  | none => trivial
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact trivial
    rw [X.tauOpt_of_ne hE]
    obtain ⟨hω', lω'⟩ := X.transportMem s ω (h ω rfl) (ws.word x) oldX basedX
    refine tauE_capsIn T (hold _ fun a ha => ?_)
    have := X.oldAt_letter fits hω' false a
    rw [lω'] at this
    exact this ha

/-- The pair transition at a crossing closes words in `Q`. -/
theorem capsIn_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) : (X.pairTransE F ws x fb fa).CapsIn Q :=
  ⟨⟨X.capsIn_idOpt _, X.capsIn_tauOpt hold fits hx ha⟩, ⟨X.capsIn_tauOpt hold fits hx hb, X.capsIn_idOpt _⟩⟩

/-- Joining a vacuum closes words in `Q`. -/
theorem capsIn_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) : (X.vjoinE F ω o).CapsIn Q := by
  cases o with
  | none =>
    show (X.idOpt F (some ω)).CapsIn Q
    exact X.capsIn_idOpt _
  | some ω₂ =>
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ (h ω₂ rfl) ω hω
    refine currentSplitE_capsIn (hold _ fun a ha => ?_)
    have := X.oldAt_letter fits hC false a
    rw [lC] at this
    exact this ha

/-- Prepending a vacuum closes words in `Q`. -/
theorem capsIn_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.vprependE F ws o s fb fa).CapsIn Q := by
  cases o with
  | none => exact ⟨X.capsIn_idOpt _, X.capsIn_idOpt _⟩
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true => exact ⟨X.capsIn_vjoinE hold fits hω hb, X.capsIn_idOpt _⟩
    | false =>
      have hx := fits.crossLetter false ω hω
      exact ⟨⟨X.capsIn_idOpt _, X.capsIn_vjoinE hold fits hω ha⟩, ⟨X.capsIn_tauOpt hold fits hx hb, X.capsIn_idOpt _⟩⟩

/-- The vacuum normal form of admissible factors closes words in `Q`. -/
theorem capsIn_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → (X.vnormE F ws fs).CapsIn Q
  | [], _ => trivial
  | (o,s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ho : T.FactorOK s o := h (o,s) List.mem_cons_self
    obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
    exact ⟨X.capsIn_vprependE hold fits ho hb ha, ⟨X.capsIn_idOpt _, capsIn_vnormE fits fs hfs⟩⟩

omit hold in
variable (Q) in
/-- **The payload of a node of the fusion with its caps in `Q`**: every cap of its map is at an address with `Q`, its
factors are of their shores. -/
def PayCaps (pay : NFPay K) : Prop :=
  pay.map.CapsIn Q ∧ T.FactorOK true pay.fb ∧ T.FactorOK false pay.fa

omit hold in
variable (Q) in
/-- **A node of the fusion with its caps in `Q`**: its ports lie on the ribbons `es` and the caps of its payload are at
addresses with `Q`. -/
def NodeCaps (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ PayCaps (T := T) Q x.2

variable {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {es : List ℕ}

/-- Rotating a payload keeps its caps closing words in `Q`. -/
theorem capsIn_rotPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    (hp : p.1 ∈ es) {rest : List (ℕ × Bool)} {pay : NFPay K} (h : PayCaps (T := T) Q pay) :
    PayCaps (T := T) Q (X.rotPay F ws pa p rest pay) := by
  obtain ⟨hm, hb, ha⟩ := h
  have hx : pa (p.1,!p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  exact ⟨rotPastE_capsIn (hold _ (fits.crossOld _ (pf.cross p.1 hp p.2)).1)
    (X.capsIn_pairTransE hold fits hx hb ha) hm, X.factorOK_crossF hb oldX basedX, X.factorOK_crossF ha oldX basedX⟩

/-- Capping a payload keeps its caps closing words in `Q`. -/
theorem capsIn_capNFPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {q' : ℕ × Bool}
    (hq' : q'.1 ∈ es) {L R : List (ℕ × Bool)} {pay : NFPay K} (h : PayCaps (T := T) Q pay) :
    PayCaps (T := T) Q (capNFPay F pa q' L R pay) :=
  ⟨capAtE_capsIn (hold _ (fits.crossOld _ (pf.cross q'.1 hq' q'.2)).1) h.1, h.2.1, h.2.2⟩

/-- The tensor of payloads keeps the caps closing words in `Q`. -/
theorem capsIn_tensorPay (fits : T.FuseFits X F ws cross) {pay₁ pay₂ : NFPay K}
    (h₁ : PayCaps (T := T) Q pay₁) (h₂ : PayCaps (T := T) Q pay₂) :
    PayCaps (T := T) Q (X.tensorPay F ws pay₁ pay₂) := by
  have hfs : FactorsOK T [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2
  obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits _ hfs
  exact ⟨⟨X.capsIn_vnormE hold fits _ hfs, ⟨h₁.1, h₂.1⟩⟩, hb, ha⟩

/-- Iterated rotation keeps the caps closing words in `Q`. -/
theorem NodeCaps.rotKNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), NodeCaps (T := T) Q es x → NodeCaps (T := T) Q es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    refine NodeCaps.rotKNF fits pf k _ ⟨fun q hq => ?_, X.capsIn_rotPay hold fits pf (h.1 p List.mem_cons_self) h.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hq]; exact h.1 p List.mem_cons_self

/-- Fusing two nodes keeps the caps closing words in `Q`. -/
theorem NodeCaps.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeCaps (T := T) Q es x)
    (hy : NodeCaps (T := T) Q es y) : NodeCaps (T := T) Q es (X.fuseNF F ws pa p x y) := by
  have hx' := NodeCaps.rotKNF X hold fits pf (x.1.idxOf p) x hx
  have hy' := NodeCaps.rotKNF X hold fits pf (y.1.idxOf (Direct.mate p) + 1) y hy
  have hL : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast, q.1 ∈ es :=
    fun q hq => hy'.1 q (List.dropLast_subset _ hq)
  have hR : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.tail_subset _ hq)
  refine ⟨fun q hq => ?_, X.capsIn_capNFPay hold fits pf (hx.1 p hp) (X.capsIn_tensorPay hold fits hy'.2 hx'.2)⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hL q hq
  · exact hR q hq

/-- Capping a loop keeps the caps closing words in `Q`. -/
theorem NodeCaps.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeCaps (T := T) Q es x) :
    NodeCaps (T := T) Q es (X.capLoopNF F ws pa p x) := by
  have hx' := NodeCaps.rotKNF X hold fits pf (x.1.idxOf p) x hx
  have hD : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.drop_subset _ _ hq)
  have hm : (Direct.mate p).1 ∈ es := by simpa [Direct.mate] using hx.1 p hp
  exact ⟨hD, X.capsIn_capNFPay hold fits pf hm hx'.2⟩

/-- An elimination step keeps the caps closing words in `Q`. -/
theorem NodeCaps.elimStepNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, NodeCaps (T := T) Q es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, NodeCaps (T := T) Q es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,hp,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NodeCaps.fuseNF X hold fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,hp,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NodeCaps.capLoopNF X hold fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The nodes of the elimination keep their caps in `Q`.** -/
theorem NodeCaps.eliminateNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, NodeCaps (T := T) Q es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, NodeCaps (T := T) Q es x
  | 0, _, h => h
  | k + 1, _, h => NodeCaps.eliminateNF fits pf k _ (NodeCaps.elimStepNF X hold fits pf h)

/-- Closing the nodes keeps the caps closing words in `Q`. -/
theorem NodeCaps.closeNF (fits : T.FuseFits X F ws cross) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, NodeCaps (T := T) Q es x) →
      NodeCaps (T := T) Q es (X.closeNF F ws nodes)
  | [], _ => ⟨fun q hq => absurd hq List.not_mem_nil, trivial, T.factorOK_none true, T.factorOK_none false⟩
  | x :: xs, h => by
    have ih := NodeCaps.closeNF fits xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨fun q hq => ?_, X.capsIn_tensorPay hold fits hx.2 ih.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact ih.1 q hq

omit hold in
/-- **The owner of a node keeps the caps of its map**: the vacuum coupons of its factors write no cap. -/
theorem capsIn_ownerRecipe {pay : NFPay K} (h : PayCaps (T := T) Q pay) : (X.ownerRecipe F pay).CapsIn Q :=
  ⟨⟨X.capsIn_vexprE _, X.capsIn_vexprE _⟩, h.1⟩

end ReplayTable.FoldedExtraction

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {Q : ℕ → Prop}

/-- The second part of a factor split closes words in `Q` when the expression does. -/
theorem capsIn_factorSplit {e : Expr} (h : e.CapsIn Q) : (factorSplit e).2.CapsIn Q := by
  cases e with
  | coupon l x y => trivial
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion with the caps of its recipe**: a coupon and a vacuum write no cap, an owner
keeps the caps of its recipe. -/
theorem nodeCaps_initPay {ws : WordProgram} {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ}
    {word : ℕ → Word} {es : List ℕ} {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v)
    (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrec : ∀ recipe, v.1 = .inr recipe → recipe.CapsIn Q) :
    NodeCaps (T := T) Q es (v.2, initPay T F pa rowAddr i v) := by
  refine ⟨hports, ?_⟩
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact ⟨trivial, T.factorOK_none true, T.factorOK_none false⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨trivial, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false⟩
    · have hf : ω ∈ T.vacua false := by
        cases s with
        | false => exact hω
        | true => exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨trivial, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf⟩
  · simp only at hr
    subst hr
    have h := hrec _ rfl
    exact ⟨⟨⟨capsIn_factorSplit h.1.1, capsIn_factorSplit h.1.2⟩, h.2⟩, factorOK_factorSplit hb,
      factorOK_factorSplit ha⟩

variable (X)

/-- **Every cap of the fused owner is a cap of an owner of the disk or closes a word of old letters** (Section 14):
when the words of old letters of the program of the fusion have `Q` and the recipes of the owners of the disk have their
caps in `Q`, so has the recipe of the fused owner. -/
theorem fusedOwner_capsIn (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (hold : ∀ w, (∀ a ∈ (m.1 ++ X.fuseMoreOf m O IO Bd).word w, a.1 ∈ T.oldLetters) → Q w)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.CapsIn Q) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).CapsIn Q := by
  obtain ⟨fits, pf, -⟩ := X.fuseWrite_inputs m O IO Bd wf hn in_names oldBased
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have portName : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun v hv q hq => wf.ports v (inO v hv) q hq
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst,
      macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  have kinds' : ∀ v ∈ O, X.FuseNode (m.1 ++ X.fuseMoreOf m O IO Bd)
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) v := by
    intro v hv
    refine FuseNode.congr_word X (FuseNode.append X (kinds v hv) (wf.recipes v (inO v hv)) _) fun q hq => ?_
    exact wordSame q.1 (portName v hv q hq)
  have start : ∀ x ∈ X.fuseStart m O IO Bd, NodeCaps (T := T) Q (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact nodeCaps_initPay (kinds' _ hvO) (port_in _ hvO) (hrec _ hvO)
  have closed := NodeCaps.closeNF X hold fits _ (NodeCaps.eliminateNF X hold fits pf IO.length _ start)
  have node := NodeCaps.rotKNF X hold fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) _ closed
  exact X.capsIn_ownerRecipe node.2

/-- **The fused owner of a disk whose owners have pure caps has pure caps** (Lemmas 14.23 and 14.37), when the old
letters lie off the rails: the caps the fusion writes close words of old letters, and the caps of the owners of the disk
keep their words. -/
theorem fusedOwner_pureCaps (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst) {rail : Letter → Bool}
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (pure : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.PureCaps m.1 rail) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).PureCaps (m.1 ++ X.fuseMoreOf m O IO Bd) rail := by
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  refine X.fusedOwner_capsIn m O IO Bd wf hn kinds in_names oldBased port_in
    (fun w hw => pureWord_of_off fun a ha => oldOff a (hw a ha)) fun v hv recipe hr => ?_
  exact (pure v hv recipe hr).append (wf.recipes v (inO v hv) recipe hr) _

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
