module

public import SymPlGH.Even.Direct.CapsOutCores
public import SymPlGH.Even.Direct.GatherFuseCaps

/-!
# The caps the fusion writes outside the island cores

See Section 14. The body
fusion (Section 14) builds the map of the fused owner around the maps of the nodes of its disk, each kept whole: it
closes two adjacent ports by the genuine cap of a ribbon word of the disk, rotates a port to the end by the snake of a
ribbon word of the disk, and bends the legs of the transports and of the splittings of the currents by genuine caps of
one-letter words of currents of vacua (Section 14). So every cap of the fused owner outside the island cores either is a
cap outside the island cores of an owner of the disk or closes a word of old letters
(`ReplayTable.FoldedExtraction.fusedOwner_capsOutIn`), as every cap of the fused owner is a cap of an owner of the disk
or closes a word of old letters (`ReplayTable.FoldedExtraction.fusedOwner_capsIn`). Old letters lying off the rails, the
fused owner of a disk whose owners have their caps outside the island cores off the rails has its caps outside the
island cores off the rails (`ReplayTable.FoldedExtraction.fusedOwner_capsOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Generic

variable {core : ℕ → Bool} {P : ℕ → Prop}

/-- Identity expressions have their caps outside the cores. -/
theorem idsE_capsOutIn (e₀ : ℕ) : ∀ as : List ℕ, (idsE e₀ as).CapsOutIn core P
  | [] => Expr.capsOutIn_identity e₀
  | _ :: as => Expr.CapsOutIn.tensor (Expr.capsOutIn_identity _) (idsE_capsOutIn e₀ as)

/-- A bend has its caps outside the cores when its cap word and body do. -/
theorem bendE_capsOutIn {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (hs : P s₁) (hβ : β.CapsOutIn core P) :
    (bendE e₀ s₁ is os β).CapsOutIn core P :=
  Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (idsE_capsOutIn e₀ is) hβ)
    (Expr.CapsOutIn.tensor (Expr.CapsOutIn.cap hs) (idsE_capsOutIn e₀ os))

/-- An input bend has its caps outside the cores when its body does. -/
theorem bendInE_capsOutIn {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (hg : g.CapsOutIn core P) :
    (bendInE e₀ c d us g).CapsOutIn core P :=
  Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (idsE_capsOutIn e₀ us) (Expr.capsOutIn_cup c))
    (Expr.CapsOutIn.tensor hg (Expr.capsOutIn_identity d))

/-- An output bend has its caps outside the cores when its cap word and body do. -/
theorem bendOutE_capsOutIn {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (hc : P c) (hf : f.CapsOutIn core P) :
    (bendOutE e₀ c d vs f).CapsOutIn core P :=
  Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (Expr.capsOutIn_identity d) hf)
    (Expr.CapsOutIn.tensor (Expr.CapsOutIn.cap hc) (idsE_capsOutIn e₀ vs))

/-- Rotating past has its caps outside the cores when its cap word and parts do. -/
theorem rotPastE_capsOutIn {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (ha : P a) (hT : T.CapsOutIn core P)
    (hJ : J.CapsOutIn core P) : (rotPastE e₀ a a' us rs T J).CapsOutIn core P :=
  Expr.CapsOutIn.comp
    (Expr.CapsOutIn.comp
      (Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (idsE_capsOutIn e₀ us) (Expr.capsOutIn_cup a'))
        (Expr.CapsOutIn.tensor hT (Expr.capsOutIn_identity a)))
      (Expr.CapsOutIn.tensor (Expr.capsOutIn_identity a')
        (Expr.CapsOutIn.tensor hJ (Expr.capsOutIn_identity a))))
    (Expr.CapsOutIn.tensor (Expr.CapsOutIn.cap ha)
      (Expr.CapsOutIn.tensor (idsE_capsOutIn e₀ rs) (Expr.capsOutIn_identity a)))

/-- Capping has its caps outside the cores when its cap word and body do. -/
theorem capAtE_capsOutIn {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (ha' : P a') (hJ : J.CapsOutIn core P) :
    (capAtE e₀ a' ls rs J).CapsOutIn core P :=
  Expr.CapsOutIn.comp hJ (Expr.CapsOutIn.tensor (idsE_capsOutIn e₀ ls)
    (Expr.CapsOutIn.tensor (Expr.CapsOutIn.cap ha') (idsE_capsOutIn e₀ rs)))

/-- The transition `tauE` has its caps outside the cores when its cap word satisfies `P`. -/
theorem tauE_capsOutIn {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ} (hc' : P c') :
    (T.tauE e₀ x a b c m c' m').CapsOutIn core P :=
  bendOutE_capsOutIn hc' (bendInE_capsOutIn (Expr.capsOutIn_coupon _ _ _))

/-- The current split has its caps outside the cores when its cap word satisfies `P`. -/
theorem currentSplitE_capsOutIn {e₀ c s₁ pw l r lab : ℕ} (hs : P s₁) :
    (ReplayTable.currentSplitE e₀ c s₁ pw l r lab).CapsOutIn core P :=
  bendE_capsOutIn hs (Expr.capsOutIn_coupon _ _ _)

end Generic

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ} {core : ℕ → Bool} {Q : ℕ → Prop}

/-- The optional identity has its caps outside the cores. -/
theorem capsOutIn_idOpt (o : Option ℕ) : (X.idOpt F o).CapsOutIn core Q := by
  cases o
  · exact Expr.capsOutIn_identity _
  · exact Expr.capsOutIn_identity _

/-- The optional vacuum expression has its caps outside the cores. -/
theorem capsOutIn_vexprE (o : Option ℕ) : (X.vexprE F o).CapsOutIn core Q := by
  cases o
  · exact Expr.capsOutIn_identity _
  · exact Expr.capsOutIn_coupon _ _ _

variable (hold : ∀ w, (∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) → Q w)

include hold

/-- The optional transition at a crossing has its caps outside the cores for an admissible factor. -/
theorem capsOutIn_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : (X.tauOpt F ws x o).CapsOutIn core Q := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  cases o with
  | none => exact Expr.capsOutIn_identity _
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact Expr.capsOutIn_identity _
    rw [X.tauOpt_of_ne hE]
    obtain ⟨hω', lω'⟩ := X.transportMem s ω (h ω rfl) (ws.word x) oldX basedX
    refine tauE_capsOutIn T (hold _ fun a ha => ?_)
    have := X.oldAt_letter fits hω' false a
    rw [lω'] at this
    exact this ha

/-- The pair transition at a crossing has its caps outside the cores for admissible factors. -/
theorem capsOutIn_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) : (X.pairTransE F ws x fb fa).CapsOutIn core Q :=
  Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (X.capsOutIn_idOpt _) (X.capsOutIn_tauOpt hold fits hx ha))
    (Expr.CapsOutIn.tensor (X.capsOutIn_tauOpt hold fits hx hb) (X.capsOutIn_idOpt _))

/-- Joining a vacuum has its caps outside the cores for an admissible factor. -/
theorem capsOutIn_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) : (X.vjoinE F ω o).CapsOutIn core Q := by
  cases o with
  | none =>
    show (X.idOpt F (some ω)).CapsOutIn core Q
    exact X.capsOutIn_idOpt _
  | some ω₂ =>
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ (h ω₂ rfl) ω hω
    refine currentSplitE_capsOutIn (hold _ fun a ha => ?_)
    have := X.oldAt_letter fits hC false a
    rw [lC] at this
    exact this ha

/-- Prepending a vacuum has its caps outside the cores for admissible factors. -/
theorem capsOutIn_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.vprependE F ws o s fb fa).CapsOutIn core Q := by
  cases o with
  | none => exact Expr.CapsOutIn.tensor (X.capsOutIn_idOpt _) (X.capsOutIn_idOpt _)
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true => exact Expr.CapsOutIn.tensor (X.capsOutIn_vjoinE hold fits hω hb) (X.capsOutIn_idOpt _)
    | false =>
      have hx := fits.crossLetter false ω hω
      exact Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (X.capsOutIn_idOpt _) (X.capsOutIn_vjoinE hold fits hω ha))
        (Expr.CapsOutIn.tensor (X.capsOutIn_tauOpt hold fits hx hb) (X.capsOutIn_idOpt _))

/-- The vacuum normal form of admissible factors has its caps outside the cores. -/
theorem capsOutIn_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → (X.vnormE F ws fs).CapsOutIn core Q
  | [], _ => Expr.capsOutIn_identity _
  | (o,s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ho : T.FactorOK s o := h (o,s) List.mem_cons_self
    obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
    exact Expr.CapsOutIn.comp (X.capsOutIn_vprependE hold fits ho hb ha)
      (Expr.CapsOutIn.tensor (X.capsOutIn_idOpt _) (capsOutIn_vnormE fits fs hfs))

omit hold in
variable (core Q) in
/-- **The payload of a node of the fusion with its caps outside the island cores in `Q`**: every cap of its map
outside the cores is at an address with `Q`, its factors are of their shores. -/
def PayCapsOut (pay : NFPay K) : Prop :=
  pay.map.CapsOutIn core Q ∧ T.FactorOK true pay.fb ∧ T.FactorOK false pay.fa

omit hold in
variable (core Q) in
/-- **A node of the fusion with its caps outside the island cores in `Q`**: its ports lie on the ribbons `es` and the
caps of its payload outside the cores are at addresses with `Q`. -/
def NodeCapsOut (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ PayCapsOut (T := T) core Q x.2

variable {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {es : List ℕ}

/-- Rotating a payload keeps its caps outside the cores. -/
theorem capsOutIn_rotPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    (hp : p.1 ∈ es) {rest : List (ℕ × Bool)} {pay : NFPay K} (h : PayCapsOut (T := T) core Q pay) :
    PayCapsOut (T := T) core Q (X.rotPay F ws pa p rest pay) := by
  obtain ⟨hm, hb, ha⟩ := h
  have hx : pa (p.1,!p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  exact ⟨rotPastE_capsOutIn (hold _ (fits.crossOld _ (pf.cross p.1 hp p.2)).1)
    (X.capsOutIn_pairTransE hold fits hx hb ha) hm, X.factorOK_crossF hb oldX basedX, X.factorOK_crossF ha oldX basedX⟩

/-- Capping a payload in normal form keeps its caps outside the cores. -/
theorem capsOutIn_capNFPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {q' : ℕ × Bool}
    (hq' : q'.1 ∈ es) {L R : List (ℕ × Bool)} {pay : NFPay K} (h : PayCapsOut (T := T) core Q pay) :
    PayCapsOut (T := T) core Q (capNFPay F pa q' L R pay) :=
  ⟨capAtE_capsOutIn (hold _ (fits.crossOld _ (pf.cross q'.1 hq' q'.2)).1) h.1, h.2.1, h.2.2⟩

/-- The tensor of two payloads keeps their caps outside the cores. -/
theorem capsOutIn_tensorPay (fits : T.FuseFits X F ws cross) {pay₁ pay₂ : NFPay K}
    (h₁ : PayCapsOut (T := T) core Q pay₁) (h₂ : PayCapsOut (T := T) core Q pay₂) :
    PayCapsOut (T := T) core Q (X.tensorPay F ws pay₁ pay₂) := by
  have hfs : FactorsOK T [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2
  obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits _ hfs
  exact ⟨Expr.CapsOutIn.comp (X.capsOutIn_vnormE hold fits _ hfs) (Expr.CapsOutIn.tensor h₁.1 h₂.1), hb, ha⟩

/-- Rotation keeps the caps of a node outside the cores. -/
theorem NodeCapsOut.rotKNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), NodeCapsOut (T := T) core Q es x →
      NodeCapsOut (T := T) core Q es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    refine NodeCapsOut.rotKNF fits pf k _
      ⟨fun q hq => ?_, X.capsOutIn_rotPay hold fits pf (h.1 p List.mem_cons_self) h.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hq]; exact h.1 p List.mem_cons_self

/-- Fusion keeps the caps of a node outside the cores. -/
theorem NodeCapsOut.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeCapsOut (T := T) core Q es x)
    (hy : NodeCapsOut (T := T) core Q es y) : NodeCapsOut (T := T) core Q es (X.fuseNF F ws pa p x y) := by
  have hx' := NodeCapsOut.rotKNF X hold fits pf (x.1.idxOf p) x hx
  have hy' := NodeCapsOut.rotKNF X hold fits pf (y.1.idxOf (Direct.mate p) + 1) y hy
  have hL : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast, q.1 ∈ es :=
    fun q hq => hy'.1 q (List.dropLast_subset _ hq)
  have hR : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.tail_subset _ hq)
  refine ⟨fun q hq => ?_, X.capsOutIn_capNFPay hold fits pf (hx.1 p hp) (X.capsOutIn_tensorPay hold fits hy'.2 hx'.2)⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hL q hq
  · exact hR q hq

/-- Capping a loop keeps the caps of a node outside the cores. -/
theorem NodeCapsOut.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeCapsOut (T := T) core Q es x) :
    NodeCapsOut (T := T) core Q es (X.capLoopNF F ws pa p x) := by
  have hx' := NodeCapsOut.rotKNF X hold fits pf (x.1.idxOf p) x hx
  have hD : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.drop_subset _ _ hq)
  have hm : (Direct.mate p).1 ∈ es := by simpa [Direct.mate] using hx.1 p hp
  exact ⟨hD, X.capsOutIn_capNFPay hold fits pf hm hx'.2⟩

/-- An elimination step keeps the caps of the nodes outside the cores. -/
theorem NodeCapsOut.elimStepNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, NodeCapsOut (T := T) core Q es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, NodeCapsOut (T := T) core Q es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,hp,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NodeCapsOut.fuseNF X hold fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,hp,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NodeCapsOut.capLoopNF X hold fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The nodes of the elimination keep their caps outside the island cores in `Q`.** -/
theorem NodeCapsOut.eliminateNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, NodeCapsOut (T := T) core Q es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, NodeCapsOut (T := T) core Q es x
  | 0, _, h => h
  | k + 1, _, h => NodeCapsOut.eliminateNF fits pf k _ (NodeCapsOut.elimStepNF X hold fits pf h)

/-- Closing the nodes keeps the caps outside the cores. -/
theorem NodeCapsOut.closeNF (fits : T.FuseFits X F ws cross) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, NodeCapsOut (T := T) core Q es x) →
      NodeCapsOut (T := T) core Q es (X.closeNF F ws nodes)
  | [], _ => ⟨fun q hq => absurd hq List.not_mem_nil, Expr.capsOutIn_identity _, T.factorOK_none true,
      T.factorOK_none false⟩
  | x :: xs, h => by
    have ih := NodeCapsOut.closeNF fits xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨fun q hq => ?_, X.capsOutIn_tensorPay hold fits hx.2 ih.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact ih.1 q hq

omit hold in
/-- **The owner of a node keeps the caps of its map outside the island cores**: the vacuum coupons of its factors write
no cap. -/
theorem capsOutIn_ownerRecipe {pay : NFPay K} (h : PayCapsOut (T := T) core Q pay) :
    (X.ownerRecipe F pay).CapsOutIn core Q :=
  Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (X.capsOutIn_vexprE _) (X.capsOutIn_vexprE _)) h.1

end ReplayTable.FoldedExtraction

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {core : ℕ → Bool}
  {Q : ℕ → Prop}

/-- The second part of a factor split has its caps outside the cores when the expression does. -/
theorem capsOutIn_factorSplit {e : Expr} (h : e.CapsOutIn core Q) : (factorSplit e).2.CapsOutIn core Q := by
  cases e with
  | coupon l x y => exact Expr.capsOutIn_identity _
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion with the caps of its recipe outside the island cores**: a coupon and a vacuum
write no cap, an owner keeps the caps of its recipe. -/
theorem nodeCapsOut_initPay {ws : WordProgram} {F : FuseAddrs} {pa : ℕ × Bool → ℕ} {rowAddr : ℕ → ℕ}
    {word : ℕ → Word} {es : List ℕ} {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v)
    (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrec : ∀ recipe, v.1 = .inr recipe → recipe.CapsOutIn core Q) :
    NodeCapsOut (T := T) core Q es (v.2, initPay T F pa rowAddr i v) := by
  refine ⟨hports, ?_⟩
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact ⟨Expr.capsOutIn_coupon _ _ _, T.factorOK_none true, T.factorOK_none false⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨Expr.capsOutIn_identity _, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false⟩
    · have hf : ω ∈ T.vacua false := by
        cases s with
        | false => exact hω
        | true => exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨Expr.capsOutIn_identity _, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf⟩
  · simp only at hr
    subst hr
    have h := hrec _ rfl
    have hvbva : (Expr.tensor vb va).CapsOutIn core Q := h.comp_left (Expr.coreHead_tensor _ _)
    have hJ : J₀.CapsOutIn core Q := h.comp_right (Expr.coreHead_tensor _ _)
    obtain ⟨hvb, hva⟩ := Expr.capsOutIn_tensor.mp hvbva
    exact ⟨Expr.CapsOutIn.comp (Expr.CapsOutIn.tensor (capsOutIn_factorSplit hvb) (capsOutIn_factorSplit hva)) hJ,
      factorOK_factorSplit hb, factorOK_factorSplit ha⟩

variable (X)

/-- **Every cap of the fused owner outside the island cores is a cap of an owner of the disk outside its island cores or
closes a word of old letters** (Section 14): when the words of old letters of the program of the fusion have `Q` and the
recipes of the owners of the disk have their caps outside the island cores in `Q`, so has the recipe of the fused
owner. -/
theorem fusedOwner_capsOutIn (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (hold : ∀ w, (∀ a ∈ (m.1 ++ X.fuseMoreOf m O IO Bd).word w, a.1 ∈ T.oldLetters) → Q w)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.CapsOutIn core Q) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).CapsOutIn core Q := by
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
  have start : ∀ x ∈ X.fuseStart m O IO Bd, NodeCapsOut (T := T) core Q (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    exact nodeCapsOut_initPay (kinds' _ hvO) (port_in _ hvO) (hrec _ hvO)
  have closed := NodeCapsOut.closeNF X hold fits _ (NodeCapsOut.eliminateNF X hold fits pf IO.length _ start)
  have node := NodeCapsOut.rotKNF X hold fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) _ closed
  exact X.capsOutIn_ownerRecipe node.2

/-- **The fused owner of a disk whose owners have their caps outside the island cores off the rails has them off the
rails** (Section 14), when the old letters lie off the rails: the caps the fusion writes close words of
old letters, and the caps of the owners of the disk keep their words. -/
theorem fusedOwner_capsOff (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst) {rail : Letter → Bool}
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (off : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.CapsOff core m.1 rail) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).CapsOff core
      (m.1 ++ X.fuseMoreOf m O IO Bd) rail := by
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  refine X.fusedOwner_capsOutIn m O IO Bd wf hn kinds in_names oldBased port_in
    (fun w hw a ha => oldOff a (hw a ha)) fun v hv recipe hr => ?_
  exact (off v hv recipe hr).append (wf.recipes v (inO v hv) recipe hr) _

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
