module

public import SymPlGH.Even.Direct.White.WhitePetalFuseWrite
public import SymPlGH.Even.Direct.OldSteps

/-!
# The addresses of the recipes of the fusion read letters of the record

Lemmas 14.23 and 14.34: a node of the record reads
words of old letters and of the letters of the strands. The recipes the fusion builds read the addresses of the fusion,
the addresses of the ports of the disk and of its rows, and the addresses of the recipes of the owners of the disk. When
the words of the program at these addresses read letters of the record (`ReplayTable.OKAt`), so do the words at every
address of every recipe the fusion builds (`Expr.AddrsIn`): the factors and the transports
(`ReplayTable.FoldedExtraction.addrsIn_tauOpt`), the normalization (`ReplayTable.FoldedExtraction.addrsIn_vnormE`), the
nodes through the whole elimination (`ReplayTable.FoldedExtraction.NodeAddrs.eliminateNF`) and the owner of the fused
node (`ReplayTable.FoldedExtraction.addrsIn_ownerRecipe`). The factors of the nodes are of their shores along the way,
so that every letter the fusion writes is the current of a vacuum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Every address of a term has the property `P`.** -/
def Expr.AddrsIn (P : ℕ → Prop) : Expr → Prop
  | .coupon _ s t => P s ∧ P t
  | .identity w => P w
  | .cup w => P w
  | .cap w => P w
  | .comp f g => f.AddrsIn P ∧ g.AddrsIn P
  | .tensor f g => f.AddrsIn P ∧ g.AddrsIn P

/-- A recipe has its addresses in `P` exactly when every address satisfies `P`. -/
theorem Expr.addrsIn_iff {P : ℕ → Prop} : ∀ e : Expr, e.AddrsIn P ↔ ∀ w ∈ e.addresses, P w
  | .coupon _ s t => by simp [Expr.AddrsIn, Expr.addresses]
  | .identity w => by simp [Expr.AddrsIn, Expr.addresses]
  | .cup w => by simp [Expr.AddrsIn, Expr.addresses]
  | .cap w => by simp [Expr.AddrsIn, Expr.addresses]
  | .comp f g => by
      simp only [Expr.AddrsIn, Expr.addresses, List.mem_append, Expr.addrsIn_iff f, Expr.addrsIn_iff g]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩⟩
  | .tensor f g => by
      simp only [Expr.AddrsIn, Expr.addresses, List.mem_append, Expr.addrsIn_iff f, Expr.addrsIn_iff g]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩⟩

section Generic

variable {P : ℕ → Prop}

/-- Identity expressions on addresses in `P` have their addresses in `P`. -/
theorem idsE_addrsIn {e₀ : ℕ} (h₀ : P e₀) : ∀ as : List ℕ, (∀ a ∈ as, P a) → (idsE e₀ as).AddrsIn P
  | [], _ => h₀
  | a :: as, h => ⟨h a List.mem_cons_self, idsE_addrsIn h₀ as fun b hb => h b (List.mem_cons_of_mem a hb)⟩

/-- A bend on addresses in `P` has its addresses in `P`. -/
theorem bendE_addrsIn {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (h₀ : P e₀) (hs : P s₁)
    (his : ∀ x ∈ is, P x) (hos : ∀ x ∈ os, P x) (hβ : β.AddrsIn P) : (bendE e₀ s₁ is os β).AddrsIn P :=
  ⟨⟨idsE_addrsIn h₀ is his, hβ⟩, ⟨hs, idsE_addrsIn h₀ os hos⟩⟩

/-- An input bend on addresses in `P` has its addresses in `P`. -/
theorem bendInE_addrsIn {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (h₀ : P e₀) (hc : P c) (hd : P d)
    (hus : ∀ x ∈ us, P x) (hg : g.AddrsIn P) : (bendInE e₀ c d us g).AddrsIn P :=
  ⟨⟨idsE_addrsIn h₀ us hus, hc⟩, ⟨hg, hd⟩⟩

/-- An output bend on addresses in `P` has its addresses in `P`. -/
theorem bendOutE_addrsIn {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (h₀ : P e₀) (hc : P c) (hd : P d)
    (hvs : ∀ x ∈ vs, P x) (hf : f.AddrsIn P) : (bendOutE e₀ c d vs f).AddrsIn P :=
  ⟨⟨hd, hf⟩, ⟨hc, idsE_addrsIn h₀ vs hvs⟩⟩

/-- Rotating past on addresses in `P` has its addresses in `P`. -/
theorem rotPastE_addrsIn {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (h₀ : P e₀) (ha : P a) (ha' : P a')
    (hus : ∀ x ∈ us, P x) (hrs : ∀ x ∈ rs, P x) (hT : T.AddrsIn P) (hJ : J.AddrsIn P) :
    (rotPastE e₀ a a' us rs T J).AddrsIn P :=
  ⟨⟨⟨⟨idsE_addrsIn h₀ us hus, ha'⟩, ⟨hT, ha⟩⟩, ⟨ha', ⟨hJ, ha⟩⟩⟩, ⟨ha, ⟨idsE_addrsIn h₀ rs hrs, ha⟩⟩⟩

/-- Capping on addresses in `P` has its addresses in `P`. -/
theorem capAtE_addrsIn {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (h₀ : P e₀) (ha' : P a')
    (hls : ∀ x ∈ ls, P x) (hrs : ∀ x ∈ rs, P x) (hJ : J.AddrsIn P) : (capAtE e₀ a' ls rs J).AddrsIn P :=
  ⟨hJ, ⟨idsE_addrsIn h₀ ls hls, ⟨ha', idsE_addrsIn h₀ rs hrs⟩⟩⟩

/-- A transition on addresses in `P` has its addresses in `P`. -/
theorem tauE_addrsIn {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ} (h₀ : P e₀)
    (hx : P x) (ha : P a) (hb : P b) (hc : P c) (hm : P m) (hc' : P c') (hm' : P m') :
    (T.tauE e₀ x a b c m c' m').AddrsIn P := by
  refine bendOutE_addrsIn h₀ hc' hm' ?_ (bendInE_addrsIn h₀ hc hm ?_ ⟨ha, hb⟩)
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact hm
  · intro y hy
    rw [List.mem_singleton.mp hy]
    exact hx

/-- A current split on addresses in `P` has its addresses in `P`. -/
theorem currentSplitE_addrsIn {e₀ c s₁ pw l r lab : ℕ} (h₀ : P e₀) (hc : P c) (hs : P s₁) (hpw : P pw)
    (hl : P l) (hr : P r) : (ReplayTable.currentSplitE e₀ c s₁ pw l r lab).AddrsIn P := by
  refine bendE_addrsIn h₀ hs (fun y hy => ?_) (fun y hy => ?_) ⟨h₀, hpw⟩
  · rw [List.mem_singleton.mp hy]; exact hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hl
    · exact hr

end Generic

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The word at an address reads letters of the record**: old letters and the letters of the strands. -/
def OKAt (ws : WordProgram) (w : ℕ) : Prop := ∀ a ∈ ws.word w, T.RecordLetter a.1

variable {T}

/-- An address whose word has old letters is admissible. -/
theorem okAt_of_old {ws : WordProgram} {w : ℕ} (h : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) : T.OKAt ws w :=
  fun a ha => Or.inl (h a ha)

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ}

/-- The base address is admissible. -/
theorem okAt_e₀ (fits : T.FuseFits X F ws cross) : T.OKAt ws F.e₀ := by
  intro a ha
  rw [fits.empty] at ha
  exact absurd ha List.not_mem_nil

/-- Every crossing address is admissible. -/
theorem okAt_cross (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) : T.OKAt ws x :=
  okAt_of_old (fits.crossOld x hx).1

/-- The letter addresses of vacuum letters are admissible. -/
theorem okAt_letter (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) (b : Bool) :
    T.OKAt ws (F.letter (X.vacLetter ω) b) := by
  refine okAt_of_old fun a ha => ?_
  rw [fits.letter s ω hω b, List.mem_singleton] at ha
  rw [ha]
  exact X.letterOld s ω hω

/-- The vacuum addresses of an admissible factor are admissible. -/
theorem okAt_vacAddrs (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    ∀ a ∈ X.vacAddrs F o, T.OKAt ws a := by
  intro a ha
  cases o with
  | none => simp [vacAddrs] at ha
  | some ω =>
    simp only [vacAddrs, List.mem_singleton] at ha
    rw [ha]
    exact X.okAt_letter fits (h ω rfl) true

/-- The optional identity has admissible addresses. -/
theorem addrsIn_idOpt (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    (X.idOpt F o).AddrsIn (T.OKAt ws) := by
  cases o with
  | none => exact X.okAt_e₀ fits
  | some ω => exact X.okAt_letter fits (h ω rfl) true

/-- The optional vacuum expression has admissible addresses. -/
theorem addrsIn_vexprE (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    (X.vexprE F o).AddrsIn (T.OKAt ws) := by
  cases o with
  | none => exact X.okAt_e₀ fits
  | some ω => exact ⟨X.okAt_e₀ fits, X.okAt_letter fits (h ω rfl) true⟩

/-- The optional transition at a crossing has admissible addresses. -/
theorem addrsIn_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) : (X.tauOpt F ws x o).AddrsIn (T.OKAt ws) := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  cases o with
  | none => exact X.okAt_cross fits hx
  | some ω =>
    have hω := h ω rfl
    by_cases hX : ws.word x = []
    · rw [X.tauOpt_nil hX]
      exact X.okAt_letter fits hω true
    rw [X.tauOpt_of_ne hX]
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have hm' : ∀ b, T.OKAt ws (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) := by
      intro b
      have := X.okAt_letter fits hω' b
      rwa [lω'] at this
    refine tauE_addrsIn T (X.okAt_e₀ fits) (X.okAt_cross fits hx) ?_ ?_ (X.okAt_letter fits hω false)
      (X.okAt_letter fits hω true) (hm' false) (hm' true)
    · refine okAt_of_old fun a ha => ?_
      rw [fits.transCut x hx s ω hω] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact oldX a ha
      · rw [List.mem_singleton.mp ha]; exact X.letterOld s ω hω
    · refine okAt_of_old fun a ha => ?_
      rw [fits.transWord x hx s ω hω] at ha
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha]; exact X.transportedOld _ _ (X.letterOld s ω hω)
      · exact oldX a ha

/-- The pair transition at a crossing has admissible addresses. -/
theorem addrsIn_pairTransE (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ}
    (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) : (X.pairTransE F ws x fb fa).AddrsIn (T.OKAt ws) := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  exact ⟨⟨X.addrsIn_idOpt fits (X.factorOK_crossF hb oldX basedX), X.addrsIn_tauOpt fits hx ha⟩,
    ⟨X.addrsIn_tauOpt fits hx hb, X.addrsIn_idOpt fits ha⟩⟩

/-- Joining a vacuum has admissible addresses. -/
theorem addrsIn_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) : (X.vjoinE F ω o).AddrsIn (T.OKAt ws) := by
  cases o with
  | none => exact X.addrsIn_idOpt fits (s := s) (fun _ e => (Option.some.inj e) ▸ hω)
  | some ω₂ =>
    have h₂ := h ω₂ rfl
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ h₂ ω hω
    have hcp : ∀ b, T.OKAt ws (F.letter (X.productLetter (X.vacLetter ω₂) (X.vacLetter ω)) b) := by
      intro b
      have := X.okAt_letter fits hC b
      rwa [lC] at this
    refine currentSplitE_addrsIn (X.okAt_e₀ fits) (hcp true) (hcp false) ?_ (X.okAt_letter fits hω true)
      (X.okAt_letter fits h₂ true)
    refine okAt_of_old fun a ha => ?_
    rw [fits.prodWord s ω hω ω₂ h₂] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact X.productLetterOld _ _ (X.letterOld s ω₂ h₂) (X.letterOld s ω hω)
    · exact X.letterOld s ω hω
    · exact X.letterOld s ω₂ h₂

/-- Prepending a vacuum has admissible addresses. -/
theorem addrsIn_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.vprependE F ws o s fb fa).AddrsIn (T.OKAt ws) := by
  cases o with
  | none => exact ⟨X.addrsIn_idOpt fits hb, X.addrsIn_idOpt fits ha⟩
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true => exact ⟨X.addrsIn_vjoinE fits hω hb, X.addrsIn_idOpt fits ha⟩
    | false =>
      have hx := fits.crossLetter false ω hω
      obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
      exact ⟨⟨X.addrsIn_idOpt fits (X.factorOK_crossF hb oldX basedX), X.addrsIn_vjoinE fits hω ha⟩,
        ⟨X.addrsIn_tauOpt fits hx hb, X.addrsIn_idOpt fits ha⟩⟩

/-- The vacuum normal form of admissible factors has admissible addresses. -/
theorem addrsIn_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs → (X.vnormE F ws fs).AddrsIn (T.OKAt ws)
  | [], _ => X.okAt_e₀ fits
  | (o,s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ho : T.FactorOK s o := h (o,s) List.mem_cons_self
    obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
    exact ⟨X.addrsIn_vprependE fits ho hb ha, ⟨X.addrsIn_idOpt fits ho, addrsIn_vnormE fits fs hfs⟩⟩

/-- **The payload of a node of the fusion**: its map reads words of old and physical letters, its factors are of their
shores. -/
def PayAddrs (ws : WordProgram) (pay : NFPay K) : Prop :=
  pay.map.AddrsIn (T.OKAt ws) ∧ T.FactorOK true pay.fb ∧ T.FactorOK false pay.fa

variable {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {es : List ℕ}

/-- **A node of the fusion**: its ports lie on the ribbons `es` and its payload reads old and physical letters. -/
def NodeAddrs (ws : WordProgram) (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ PayAddrs (T := T) ws x.2

/-- Rotating a payload keeps its addresses admissible. -/
theorem addrsIn_rotPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    (hp : p.1 ∈ es) {rest : List (ℕ × Bool)} (hrest : ∀ q ∈ rest, q.1 ∈ es) {pay : NFPay K}
    (h : PayAddrs (T := T) ws pay) : PayAddrs (T := T) ws (X.rotPay F ws pa p rest pay) := by
  obtain ⟨hm, hb, ha⟩ := h
  have hx : pa (p.1,!p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  have hb' := X.factorOK_crossF hb oldX basedX
  have ha' := X.factorOK_crossF ha oldX basedX
  refine ⟨rotPastE_addrsIn (X.okAt_e₀ fits) (X.okAt_cross fits (pf.cross p.1 hp p.2)) (X.okAt_cross fits hx)
    (fun a hz => ?_) (fun a hz => ?_) (X.addrsIn_pairTransE fits hx hb ha) hm, hb', ha'⟩
  · rcases List.mem_append.mp hz with h1 | h1
    · exact X.okAt_vacAddrs fits hb' a h1
    · exact X.okAt_vacAddrs fits ha' a h1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact X.okAt_cross fits (pf.cross q.1 (hrest q hq) q.2)

/-- Capping a payload keeps its addresses admissible. -/
theorem addrsIn_capNFPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {q' : ℕ × Bool}
    (hq' : q'.1 ∈ es) {L R : List (ℕ × Bool)} (hL : ∀ q ∈ L, q.1 ∈ es) (hR : ∀ q ∈ R, q.1 ∈ es) {pay : NFPay K}
    (h : PayAddrs (T := T) ws pay) : PayAddrs (T := T) ws (capNFPay F pa q' L R pay) := by
  obtain ⟨hm, hb, ha⟩ := h
  refine ⟨capAtE_addrsIn (X.okAt_e₀ fits) (X.okAt_cross fits (pf.cross q'.1 hq' q'.2)) (fun a hz => ?_)
    (fun a hz => ?_) hm, hb, ha⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact X.okAt_cross fits (pf.cross q.1 (hL q hq) q.2)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact X.okAt_cross fits (pf.cross q.1 (hR q hq) q.2)

/-- The tensor of payloads keeps their addresses admissible. -/
theorem addrsIn_tensorPay (fits : T.FuseFits X F ws cross) {pay₁ pay₂ : NFPay K}
    (h₁ : PayAddrs (T := T) ws pay₁) (h₂ : PayAddrs (T := T) ws pay₂) :
    PayAddrs (T := T) ws (X.tensorPay F ws pay₁ pay₂) := by
  have hfs : FactorsOK T [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2
  obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits _ hfs
  exact ⟨⟨X.addrsIn_vnormE fits _ hfs, ⟨h₁.1, h₂.1⟩⟩, hb, ha⟩

/-- Iterated rotation keeps the addresses of a node admissible. -/
theorem NodeAddrs.rotKNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), NodeAddrs (T := T) ws es x →
      NodeAddrs (T := T) ws es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    refine NodeAddrs.rotKNF fits pf k _ ⟨fun q hq => ?_, X.addrsIn_rotPay fits pf (h.1 p List.mem_cons_self)
      (fun q hq => h.1 q (List.mem_cons_of_mem _ hq)) h.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hq]; exact h.1 p List.mem_cons_self

/-- Fusing two nodes keeps their addresses admissible. -/
theorem NodeAddrs.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeAddrs (T := T) ws es x)
    (hy : NodeAddrs (T := T) ws es y) : NodeAddrs (T := T) ws es (X.fuseNF F ws pa p x y) := by
  have hx' := hx.rotKNF X fits pf (x.1.idxOf p) x
  have hy' := hy.rotKNF X fits pf (y.1.idxOf (Direct.mate p) + 1) y
  have hL : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast, q.1 ∈ es :=
    fun q hq => hy'.1 q (List.dropLast_subset _ hq)
  have hR : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.tail_subset _ hq)
  refine ⟨fun q hq => ?_, X.addrsIn_capNFPay fits pf (hx.1 p hp) hL hR (X.addrsIn_tensorPay fits hy'.2 hx'.2)⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hL q hq
  · exact hR q hq

/-- Capping a loop keeps the addresses admissible. -/
theorem NodeAddrs.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hx : NodeAddrs (T := T) ws es x) :
    NodeAddrs (T := T) ws es (X.capLoopNF F ws pa p x) := by
  have hx' := hx.rotKNF X fits pf (x.1.idxOf p) x
  have hD : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.drop_subset _ _ hq)
  have hm : (Direct.mate p).1 ∈ es := by simpa [Direct.mate] using hx.1 p hp
  exact ⟨hD, X.addrsIn_capNFPay fits pf hm (fun q hq => absurd hq List.not_mem_nil) hD hx'.2⟩

/-- An elimination step keeps the addresses admissible. -/
theorem NodeAddrs.elimStepNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, NodeAddrs (T := T) ws es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, NodeAddrs (T := T) ws es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,hp,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NodeAddrs.fuseNF X fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,hp,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NodeAddrs.capLoopNF X fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The nodes of the elimination read old and physical letters.** -/
theorem NodeAddrs.eliminateNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, NodeAddrs (T := T) ws es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, NodeAddrs (T := T) ws es x
  | 0, _, h => h
  | k + 1, _, h => NodeAddrs.eliminateNF fits pf k _ (NodeAddrs.elimStepNF X fits pf h)

/-- Closing the nodes keeps the addresses admissible. -/
theorem NodeAddrs.closeNF (fits : T.FuseFits X F ws cross) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, NodeAddrs (T := T) ws es x) →
      NodeAddrs (T := T) ws es (X.closeNF F ws nodes)
  | [], _ => ⟨fun q hq => absurd hq List.not_mem_nil, X.okAt_e₀ fits, T.factorOK_none true, T.factorOK_none false⟩
  | x :: xs, h => by
    have ih := NodeAddrs.closeNF fits xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨fun q hq => ?_, X.addrsIn_tensorPay fits hx.2 ih.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact ih.1 q hq

/-- **The owner of a node reads old and physical letters.** -/
theorem addrsIn_ownerRecipe (fits : T.FuseFits X F ws cross) {pay : NFPay K} (h : PayAddrs (T := T) ws pay) :
    (X.ownerRecipe F pay).AddrsIn (T.OKAt ws) :=
  ⟨⟨X.addrsIn_vexprE fits h.2.1, X.addrsIn_vexprE fits h.2.2⟩, h.1⟩

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
