module

public import SymPlGH.Even.Direct.PortsInMoves
public import SymPlGH.Even.Direct.CapsOutFuse

/-!
# The ports of the fused owner read old letters

See Section 14. The body
fusion (Section 14) builds the map of the fused owner around the maps of the nodes of its disk, each kept whole: the
coupons of the disk on their row words, the vacua as identities of their currents, the owners with their vacuum
coupons replaced by the identities of their words; it closes two adjacent ports by the genuine cap of a ribbon word of
the disk, rotates a port to the end by the snake of a ribbon word of the disk, transports the factors across ribbon
words by the transports of their currents, bent at one-letter words of currents (Section 14), and splits and joins
currents by the adjoint products of the bank (Section 14). Every word it reads is a ribbon word of the disk, a word of
currents, the empty word, a transport word (a ribbon word beside a current) or a product word (three currents), so of
old letters: the ribbons of the disk are old and the currents of the bank are old letters.

The island cores of the fused map are those of the owners of the disk, kept whole with their ends, and the composite
of a capped coupon of a closure label, whose ends are the empty word and port words (`Expr.coreEnds_capAtE`). So the
fused owner of a disk whose owners read good letters at their ports outside their island cores and at the ends of the
cores reads good letters there (`ReplayTable.FoldedExtraction.fusedOwner_portsIn`), when old letters are good. An owner
of a disk, typed by the fusion with the empty source on its port words (`ReplayTable.FoldedExtraction.FuseNode`), reads
good letters when it does as a typed state and its port words read good letters
(`ReplayTable.FoldedExtraction.FuseNode.ports_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Generic

variable {core : ℕ → Bool} {ws : WordProgram} {good : Letter → Prop}

/-- Two words of good letters give a pair of words of good letters. -/
theorem goodWords_pair {x y : ℕ} (hx : ∀ a ∈ ws.word x, good a) (hy : ∀ a ∈ ws.word y, good a) :
    ∀ z ∈ [x, y], ∀ a ∈ ws.word z, good a := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

/-- A word of good letters gives a singleton list of words of good letters. -/
theorem goodWords_single {x : ℕ} (hx : ∀ a ∈ ws.word x, good a) : ∀ z ∈ [x], ∀ a ∈ ws.word z, good a := by
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact hx

/-! ## The ports of the pieces -/

/-- Identity expressions on words of good letters have their ports in `good`. -/
theorem idsE_portsIn {e₀ : ℕ} (h₀ : ∀ a ∈ ws.word e₀, good a) :
    ∀ as : List ℕ, (∀ x ∈ as, ∀ a ∈ ws.word x, good a) → (idsE e₀ as).PortsIn core ws good
  | [], _ => h₀
  | x :: as, h => ⟨h x List.mem_cons_self, idsE_portsIn h₀ as fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A bend on words of good letters has its ports in `good`. -/
theorem bendE_portsIn {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (h₀ : ∀ a ∈ ws.word e₀, good a)
    (hs : ∀ a ∈ ws.word s₁, good a) (his : ∀ x ∈ is, ∀ a ∈ ws.word x, good a)
    (hos : ∀ x ∈ os, ∀ a ∈ ws.word x, good a) (hβ : β.PortsIn core ws good) :
    (bendE e₀ s₁ is os β).PortsIn core ws good :=
  Expr.PortsIn.comp ⟨idsE_portsIn h₀ is his, hβ⟩ ⟨hs, idsE_portsIn h₀ os hos⟩

/-- An input bend on words of good letters has its ports in `good`. -/
theorem bendInE_portsIn {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (h₀ : ∀ a ∈ ws.word e₀, good a)
    (hus : ∀ x ∈ us, ∀ a ∈ ws.word x, good a) (hc : ∀ a ∈ ws.word c, good a) (hd : ∀ a ∈ ws.word d, good a)
    (hg : g.PortsIn core ws good) : (bendInE e₀ c d us g).PortsIn core ws good :=
  Expr.PortsIn.comp ⟨idsE_portsIn h₀ us hus, hc⟩ ⟨hg, hd⟩

/-- An output bend on words of good letters has its ports in `good`. -/
theorem bendOutE_portsIn {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (h₀ : ∀ a ∈ ws.word e₀, good a)
    (hvs : ∀ x ∈ vs, ∀ a ∈ ws.word x, good a) (hc : ∀ a ∈ ws.word c, good a) (hd : ∀ a ∈ ws.word d, good a)
    (hf : f.PortsIn core ws good) : (bendOutE e₀ c d vs f).PortsIn core ws good :=
  Expr.PortsIn.comp ⟨hd, hf⟩ ⟨hc, idsE_portsIn h₀ vs hvs⟩

/-- Rotating past on words of good letters has its ports in `good`. -/
theorem rotPastE_portsIn {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (h₀ : ∀ b ∈ ws.word e₀, good b)
    (ha : ∀ b ∈ ws.word a, good b) (ha' : ∀ b ∈ ws.word a', good b) (hus : ∀ x ∈ us, ∀ b ∈ ws.word x, good b)
    (hrs : ∀ x ∈ rs, ∀ b ∈ ws.word x, good b) (hT : T.PortsIn core ws good) (hJ : J.PortsIn core ws good) :
    (rotPastE e₀ a a' us rs T J).PortsIn core ws good :=
  Expr.PortsIn.comp (Expr.PortsIn.comp (Expr.PortsIn.comp ⟨idsE_portsIn h₀ us hus, ha'⟩ ⟨hT, ha⟩) ⟨ha', hJ, ha⟩)
    ⟨ha, idsE_portsIn h₀ rs hrs, ha⟩

/-- Capping on words of good letters has its ports in `good`. -/
theorem capAtE_portsIn {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (h₀ : ∀ b ∈ ws.word e₀, good b)
    (ha' : ∀ b ∈ ws.word a', good b) (hls : ∀ x ∈ ls, ∀ b ∈ ws.word x, good b)
    (hrs : ∀ x ∈ rs, ∀ b ∈ ws.word x, good b) (hJ : J.PortsIn core ws good) :
    (capAtE e₀ a' ls rs J).PortsIn core ws good :=
  Expr.PortsIn.comp hJ ⟨idsE_portsIn h₀ ls hls, ha', idsE_portsIn h₀ rs hrs⟩

/-- **The bent transport reads good letters** when the crossed word, its input and output words and the one-letter
words of its two currents do. -/
theorem tauE_portsIn {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ}
    (h₀ : ∀ y ∈ ws.word e₀, good y) (hx : ∀ y ∈ ws.word x, good y) (ha : ∀ y ∈ ws.word a, good y)
    (hb : ∀ y ∈ ws.word b, good y) (hc : ∀ y ∈ ws.word c, good y) (hm : ∀ y ∈ ws.word m, good y)
    (hc' : ∀ y ∈ ws.word c', good y) (hm' : ∀ y ∈ ws.word m', good y) :
    (T.tauE e₀ x a b c m c' m').PortsIn core ws good :=
  bendOutE_portsIn h₀ (goodWords_pair hx hm) hc' hm' (bendInE_portsIn h₀ (goodWords_single hx) hc hm ⟨ha, hb⟩)

/-- **The splitting of a current reads good letters** when its product word and the one-letter words of its currents
do. -/
theorem currentSplitE_portsIn {e₀ c s₁ pw l r lab : ℕ} (h₀ : ∀ y ∈ ws.word e₀, good y)
    (hc : ∀ y ∈ ws.word c, good y) (hs : ∀ y ∈ ws.word s₁, good y) (hpw : ∀ y ∈ ws.word pw, good y)
    (hl : ∀ y ∈ ws.word l, good y) (hr : ∀ y ∈ ws.word r, good y) :
    (ReplayTable.currentSplitE e₀ c s₁ pw l r lab).PortsIn core ws good :=
  bendE_portsIn h₀ hs (goodWords_single hc) (goodWords_pair hl hr) ⟨h₀, hpw⟩

/-! ## The cores of the pieces -/

/-- Identity expressions have their core ends in `good`. -/
theorem coreEnds_idsE (e₀ : ℕ) : ∀ as : List ℕ, (idsE e₀ as).CoreEnds core ws good
  | [] => trivial
  | _ :: as => ⟨trivial, coreEnds_idsE e₀ as⟩

/-- The identity of the concatenated words at a list of addresses reads good letters at its target when the words do. -/
theorem goodTgt_idsE {e₀ : ℕ} (h₀ : ∀ a ∈ ws.word e₀, good a) :
    ∀ as : List ℕ, (∀ x ∈ as, ∀ a ∈ ws.word x, good a) → ∀ a ∈ (idsE e₀ as).tgt ws, good a
  | [], _ => h₀
  | x :: as, h => by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h x List.mem_cons_self a ha
    · exact goodTgt_idsE h₀ as (fun y hy => h y (List.mem_cons_of_mem _ hy)) a ha

/-- A bend has its core ends in `good` when its body does. -/
theorem coreEnds_bendE {e₀ s₁ : ℕ} {is os : List ℕ} {β : Expr} (hβ : β.CoreEnds core ws good) :
    (bendE e₀ s₁ is os β).CoreEnds core ws good :=
  Expr.CoreEnds.comp_tensor ⟨coreEnds_idsE e₀ is, hβ⟩ ⟨trivial, coreEnds_idsE e₀ os⟩

/-- An input bend has its core ends in `good` when its body does. -/
theorem coreEnds_bendInE {e₀ c d : ℕ} {us : List ℕ} {g : Expr} (hg : g.CoreEnds core ws good) :
    (bendInE e₀ c d us g).CoreEnds core ws good :=
  Expr.CoreEnds.comp_tensor ⟨coreEnds_idsE e₀ us, trivial⟩ ⟨hg, trivial⟩

/-- An output bend has its core ends in `good` when its body does. -/
theorem coreEnds_bendOutE {e₀ c d : ℕ} {vs : List ℕ} {f : Expr} (hf : f.CoreEnds core ws good) :
    (bendOutE e₀ c d vs f).CoreEnds core ws good :=
  Expr.CoreEnds.comp_tensor ⟨trivial, hf⟩ ⟨trivial, coreEnds_idsE e₀ vs⟩

/-- Rotating past has its core ends in `good` when its parts do. -/
theorem coreEnds_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : Expr} (hT : T.CoreEnds core ws good)
    (hJ : J.CoreEnds core ws good) : (rotPastE e₀ a a' us rs T J).CoreEnds core ws good :=
  (Expr.coreEnds_comp_of_false rfl).mpr ⟨(Expr.coreEnds_comp_of_false rfl).mpr
    ⟨Expr.CoreEnds.comp_tensor ⟨coreEnds_idsE e₀ us, trivial⟩ ⟨hT, trivial⟩, ⟨trivial, hJ, trivial⟩⟩,
    ⟨trivial, coreEnds_idsE e₀ rs, trivial⟩⟩

/-- **A cap at a position of the output of a map keeps the ends of the cores**; when the map is a coupon of a closure
label, the capped composite is a core whose ends are the source of the coupon and the words beside the cap. -/
theorem coreEnds_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : Expr} (h₀ : ∀ b ∈ ws.word e₀, good b)
    (hls : ∀ x ∈ ls, ∀ b ∈ ws.word x, good b) (hrs : ∀ x ∈ rs, ∀ b ∈ ws.word x, good b)
    (hJ : J.PortsIn core ws good) (hJc : J.CoreEnds core ws good) :
    (capAtE e₀ a' ls rs J).CoreEnds core ws good := by
  cases hc : J.coreHead core
  · exact (Expr.coreEnds_comp_of_false hc).mpr ⟨hJc, coreEnds_idsE e₀ ls, trivial, coreEnds_idsE e₀ rs⟩
  · refine (Expr.coreEnds_comp_of_true hc).mpr ⟨?_, ?_⟩
    · cases J with
      | coupon l s t => exact hJ.1
      | identity _ => exact absurd hc Bool.false_ne_true
      | cup _ => exact absurd hc Bool.false_ne_true
      | cap _ => exact absurd hc Bool.false_ne_true
      | comp _ _ => exact absurd hc Bool.false_ne_true
      | tensor _ _ => exact absurd hc Bool.false_ne_true
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact goodTgt_idsE h₀ ls hls b hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact absurd hb List.not_mem_nil
        · exact goodTgt_idsE h₀ rs hrs b hb

/-- The transition has its core ends in `good`. -/
theorem coreEnds_tauE {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {e₀ x a b c m c' m' : ℕ} :
    (T.tauE e₀ x a b c m c' m').CoreEnds core ws good :=
  coreEnds_bendOutE (coreEnds_bendInE trivial)

/-- The current split has its core ends in `good`. -/
theorem coreEnds_currentSplitE {e₀ c s₁ pw l r lab : ℕ} :
    (ReplayTable.currentSplitE e₀ c s₁ pw l r lab).CoreEnds core ws good :=
  coreEnds_bendE trivial

end Generic

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {cross : List ℕ} {core : ℕ → Bool} {good : Letter → Prop}

/-! ## The words the fusion reads -/

/-- The base word consists of good letters. -/
theorem good_e₀ (fits : T.FuseFits X F ws cross) : ∀ a ∈ ws.word F.e₀, good a :=
  goodWord_of_eq_nil fits.empty

/-- The crossing words consist of good letters when old letters are good. -/
theorem good_cross (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross) {x : ℕ}
    (hx : x ∈ cross) : ∀ a ∈ ws.word x, good a :=
  fun a ha => hgood a ((fits.crossOld x hx).1 a ha)

/-- The vacuum letter words consist of good letters when old letters are good. -/
theorem good_letter (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross) {s : Bool}
    {ω : ℕ} (hω : ω ∈ T.vacua s) (b : Bool) : ∀ a ∈ ws.word (F.letter (X.vacLetter ω) b), good a :=
  fun a ha => hgood a (X.oldAt_letter fits hω b a ha)

/-- The one-letter words of a current that is the current of a vacuum read good letters. -/
theorem good_letterOf (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {s : Bool} {ω M : ℕ} (hω : ω ∈ T.vacua s) (hM : X.vacLetter ω = M) (b : Bool) :
    ∀ a ∈ ws.word (F.letter M b), good a := by
  rw [← hM]
  exact X.good_letter hgood fits hω b

/-- The vacuum address words consist of good letters when old letters are good. -/
theorem good_vacAddrs (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) : ∀ x ∈ X.vacAddrs F o, ∀ a ∈ ws.word x, good a := by
  cases o with
  | none => intro x hx; exact absurd hx List.not_mem_nil
  | some ω => exact goodWords_single (X.good_letter hgood fits (h ω rfl) true)

/-! ## The pieces of the fusion -/

/-- The optional identity has its ports in `good`. -/
theorem portsIn_idOpt (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) : (X.idOpt F o).PortsIn core ws good := by
  cases o with
  | none => exact X.good_e₀ fits
  | some ω => exact X.good_letter hgood fits (h ω rfl) true

/-- The optional vacuum expression has its ports in `good`. -/
theorem portsIn_vexprE (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) : (X.vexprE F o).PortsIn core ws good := by
  cases o with
  | none => exact X.good_e₀ fits
  | some ω => exact ⟨X.good_e₀ fits, X.good_letter hgood fits (h ω rfl) true⟩

/-- The optional identity has its core ends in `good`. -/
theorem coreEnds_idOpt (o : Option ℕ) : (X.idOpt F o).CoreEnds core ws good := by
  cases o <;> trivial

/-- The optional vacuum expression has its core ends in `good`. -/
theorem coreEnds_vexprE (o : Option ℕ) : (X.vexprE F o).CoreEnds core ws good := by
  cases o <;> trivial

/-- **The transport of a factor across a crossed word reads good letters** (Section 14): the crossed word is old,
the transport words are the crossed word beside the old and the new current, and the new current is the current of a
vacuum; across the empty word it is the identity of the word of the factor; it has no island core. -/
theorem portsIn_tauOpt (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross) {x : ℕ}
    (hx : x ∈ cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    (X.tauOpt F ws x o).PortsIn core ws good ∧ (X.tauOpt F ws x o).CoreEnds core ws good := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  have gx := X.good_cross hgood fits hx
  cases o with
  | none => exact ⟨gx, trivial⟩
  | some ω =>
    have hω := h ω rfl
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have gM := X.good_letter hgood fits hω
    have gM' := X.good_letterOf hgood fits hω' lω'
    have gCut : ∀ a ∈ ws.word (F.transCut x (X.vacLetter ω)), good a := by
      rw [fits.transCut x hx s ω hω]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact gx a ha
      · rw [List.mem_singleton.mp ha]
        exact hgood _ (X.letterOld s ω hω)
    have gWord : ∀ a ∈ ws.word (F.transWord x (X.vacLetter ω)), good a := by
      rw [fits.transWord x hx s ω hω]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine hgood _ ?_
        have := X.letterOld s _ hω'
        rwa [lω'] at this
      · exact gx a ha
    have hτ : (T.tauE F.e₀ x (F.transCut x (X.vacLetter ω)) (F.transWord x (X.vacLetter ω))
        (F.letter (X.vacLetter ω) false) (F.letter (X.vacLetter ω) true)
        (F.letter (X.transported (ws.word x) (X.vacLetter ω)) false)
        (F.letter (X.transported (ws.word x) (X.vacLetter ω)) true)).PortsIn core ws good :=
      tauE_portsIn T (X.good_e₀ fits) gx gCut gWord (gM false) (gM true) (gM' false) (gM' true)
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact ⟨gM true, trivial⟩
    · rw [X.tauOpt_of_ne hE]
      exact ⟨hτ, coreEnds_tauE T⟩

/-- The pair transition at a crossing has its ports in `good`. -/
theorem portsIn_pairTransE (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {x : ℕ} (hx : x ∈ cross) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.pairTransE F ws x fb fa).PortsIn core ws good ∧ (X.pairTransE F ws x fb fa).CoreEnds core ws good := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  have ta := X.portsIn_tauOpt (core := core) hgood fits hx ha
  have tb := X.portsIn_tauOpt (core := core) hgood fits hx hb
  exact ⟨Expr.PortsIn.comp ⟨X.portsIn_idOpt hgood fits (X.factorOK_crossF hb oldX basedX), ta.1⟩
    ⟨tb.1, X.portsIn_idOpt hgood fits ha⟩,
    Expr.CoreEnds.comp_tensor ⟨X.coreEnds_idOpt _, ta.2⟩ ⟨tb.2, X.coreEnds_idOpt _⟩⟩

/-- **The splitting of the joined factor reads good letters** (Section 14): the product word reads the product current
and the two currents, all currents of vacua; it has no island core. -/
theorem portsIn_vjoinE (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ} (h : T.FactorOK s o) :
    (X.vjoinE F ω o).PortsIn core ws good ∧ (X.vjoinE F ω o).CoreEnds core ws good := by
  cases o with
  | none =>
    show (X.idOpt F (some ω)).PortsIn core ws good ∧ (X.idOpt F (some ω)).CoreEnds core ws good
    exact ⟨X.portsIn_idOpt hgood fits (s := s) fun _ e => (Option.some.inj e) ▸ hω, X.coreEnds_idOpt _⟩
  | some ω₂ =>
    have hω₂ := h ω₂ rfl
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ hω₂ ω hω
    have gP := X.good_letterOf hgood fits hC lC
    have gpw : ∀ a ∈ ws.word (F.prodWord (X.vacLetter ω) (X.vacLetter ω₂)), good a := by
      rw [fits.prodWord s ω hω ω₂ hω₂]
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · refine hgood _ ?_
        have := X.letterOld s _ hC
        rwa [lC] at this
      · exact hgood _ (X.letterOld s ω hω)
      · exact hgood _ (X.letterOld s ω₂ hω₂)
    exact ⟨currentSplitE_portsIn (X.good_e₀ fits) (gP true) (gP false) gpw (X.good_letter hgood fits hω true)
      (X.good_letter hgood fits hω₂ true), coreEnds_currentSplitE⟩

/-- Prepending a vacuum has its ports in `good`. -/
theorem portsIn_vprependE (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o) {fb fa : Option ℕ} (hb : T.FactorOK true fb)
    (ha : T.FactorOK false fa) :
    (X.vprependE F ws o s fb fa).PortsIn core ws good ∧ (X.vprependE F ws o s fb fa).CoreEnds core ws good := by
  cases o with
  | none =>
    exact ⟨⟨X.portsIn_idOpt hgood fits hb, X.portsIn_idOpt hgood fits ha⟩, ⟨X.coreEnds_idOpt _, X.coreEnds_idOpt _⟩⟩
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true =>
      have j := X.portsIn_vjoinE (core := core) hgood fits hω hb
      exact ⟨⟨j.1, X.portsIn_idOpt hgood fits ha⟩, ⟨j.2, X.coreEnds_idOpt _⟩⟩
    | false =>
      have hx := fits.crossLetter false ω hω
      obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
      have j := X.portsIn_vjoinE (core := core) hgood fits hω ha
      have t := X.portsIn_tauOpt (core := core) hgood fits hx hb
      exact ⟨Expr.PortsIn.comp ⟨X.portsIn_idOpt hgood fits (X.factorOK_crossF hb oldX basedX), j.1⟩
        ⟨t.1, X.portsIn_idOpt hgood fits ha⟩,
        Expr.CoreEnds.comp_tensor ⟨X.coreEnds_idOpt _, j.2⟩ ⟨t.2, X.coreEnds_idOpt _⟩⟩

/-- Prepending a factor writes no coupon of a closure label first. -/
theorem coreHead_vprependE (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    (X.vprependE F ws o s fb fa).coreHead core = false := by
  cases o with
  | none => rfl
  | some ω => cases s <;> rfl

/-- The vacuum normal form of admissible factors has its ports in `good`. -/
theorem portsIn_vnormE (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs →
      (X.vnormE F ws fs).PortsIn core ws good ∧ (X.vnormE F ws fs).CoreEnds core ws good
  | [], _ => ⟨X.good_e₀ fits, trivial⟩
  | (o,s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ho : T.FactorOK s o := h (o,s) List.mem_cons_self
    obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits fs hfs
    have p := X.portsIn_vprependE (core := core) hgood fits ho hb ha
    have n := portsIn_vnormE hgood fits fs hfs
    exact ⟨Expr.PortsIn.comp p.1 ⟨X.portsIn_idOpt hgood fits ho, n.1⟩,
      (Expr.coreEnds_comp_of_false (X.coreHead_vprependE _ _ _ _)).mpr ⟨p.2, X.coreEnds_idOpt _, n.2⟩⟩

/-- **The payload of a node of the fusion reading good letters**: its map reads good letters at its ports outside the
island cores and at the ends of the cores, and its factors are of their shores. -/
def PayPortsIn (T : ReplayTable K) (core : ℕ → Bool) (ws : WordProgram) (good : Letter → Prop) (pay : NFPay K) :
    Prop :=
  (pay.map.PortsIn core ws good ∧ pay.map.CoreEnds core ws good) ∧ T.FactorOK true pay.fb ∧ T.FactorOK false pay.fa

/-- **A node of the fusion reading good letters**: its ports lie on the ribbons `es` and its payload reads good
letters. -/
def NodePortsIn (T : ReplayTable K) (core : ℕ → Bool) (ws : WordProgram) (good : Letter → Prop) (es : List ℕ)
    (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ PayPortsIn T core ws good x.2

variable {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {es : List ℕ}

/-- The port words of crossing ports consist of good letters. -/
theorem good_ports (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {L : List (ℕ × Bool)} (hL : ∀ q ∈ L, q.1 ∈ es) :
    ∀ x ∈ L.map pa, ∀ a ∈ ws.word x, good a := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact X.good_cross hgood fits (pf.cross q.1 (hL q hq) q.2)

/-- Rotating a payload keeps its ports in `good`. -/
theorem portsIn_rotPay (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {p : ℕ × Bool} (hp : p.1 ∈ es) {rest : List (ℕ × Bool)}
    (hrest : ∀ q ∈ rest, q.1 ∈ es) {pay : NFPay K} (h : PayPortsIn T core ws good pay) :
    PayPortsIn T core ws good (X.rotPay F ws pa p rest pay) := by
  obtain ⟨hm, hb, ha⟩ := h
  have hx : pa (p.1,!p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  have hb' := X.factorOK_crossF hb oldX basedX
  have ha' := X.factorOK_crossF ha oldX basedX
  have tr := X.portsIn_pairTransE (core := core) hgood fits hx hb ha
  refine ⟨⟨rotPastE_portsIn (X.good_e₀ fits) (X.good_cross hgood fits (pf.cross p.1 hp p.2))
    (X.good_cross hgood fits hx) (fun y hy => ?_) (X.good_ports hgood fits pf hrest) tr.1 hm.1,
    coreEnds_rotPastE tr.2 hm.2⟩, hb', ha'⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact X.good_vacAddrs hgood fits hb' y hy
  · exact X.good_vacAddrs hgood fits ha' y hy

/-- Capping a payload keeps its ports in `good`. -/
theorem portsIn_capNFPay (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {q' : ℕ × Bool} (hq' : q'.1 ∈ es) {L R : List (ℕ × Bool)}
    (hL : ∀ q ∈ L, q.1 ∈ es) (hR : ∀ q ∈ R, q.1 ∈ es) {pay : NFPay K} (h : PayPortsIn T core ws good pay) :
    PayPortsIn T core ws good (capNFPay F pa q' L R pay) :=
  ⟨⟨capAtE_portsIn (X.good_e₀ fits) (X.good_cross hgood fits (pf.cross q'.1 hq' q'.2))
    (X.good_ports hgood fits pf hL) (X.good_ports hgood fits pf hR) h.1.1,
    coreEnds_capAtE (X.good_e₀ fits) (X.good_ports hgood fits pf hL) (X.good_ports hgood fits pf hR) h.1.1 h.1.2⟩,
    h.2.1, h.2.2⟩

/-- The tensor of payloads keeps their ports in `good`. -/
theorem portsIn_tensorPay (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {pay₁ pay₂ : NFPay K} (h₁ : PayPortsIn T core ws good pay₁) (h₂ : PayPortsIn T core ws good pay₂) :
    PayPortsIn T core ws good (X.tensorPay F ws pay₁ pay₂) := by
  have hfs : FactorsOK T [(pay₁.fb,true),(pay₁.fa,false),(pay₂.fb,true),(pay₂.fa,false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2
  obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits _ hfs
  have n := X.portsIn_vnormE (core := core) hgood fits _ hfs
  exact ⟨⟨Expr.PortsIn.comp n.1 ⟨h₁.1.1, h₂.1.1⟩, (Expr.coreEnds_comp_of_false rfl).mpr ⟨n.2, h₁.1.2, h₂.1.2⟩⟩,
    hb, ha⟩

/-- Iterated rotation keeps the node ports in `good`. -/
theorem NodePortsIn.rotKNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), NodePortsIn T core ws good es x →
      NodePortsIn T core ws good es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [FoldedExtraction.rotKNF]
    refine NodePortsIn.rotKNF hgood fits pf k _ ⟨fun q hq => ?_, X.portsIn_rotPay hgood fits pf
      (h.1 p List.mem_cons_self) (fun q hq => h.1 q (List.mem_cons_of_mem _ hq)) h.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hq]; exact h.1 p List.mem_cons_self

/-- Fusing two nodes keeps their ports in `good`. -/
theorem NodePortsIn.fuseNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) (p : ℕ × Bool) {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1)
    (hx : NodePortsIn T core ws good es x) (hy : NodePortsIn T core ws good es y) :
    NodePortsIn T core ws good es (X.fuseNF F ws pa p x y) := by
  have hx' := NodePortsIn.rotKNF X hgood fits pf (x.1.idxOf p) x hx
  have hy' := NodePortsIn.rotKNF X hgood fits pf (y.1.idxOf (Direct.mate p) + 1) y hy
  have hL : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast, q.1 ∈ es :=
    fun q hq => hy'.1 q (List.dropLast_subset _ hq)
  have hR : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.tail_subset _ hq)
  refine ⟨fun q hq => ?_, X.portsIn_capNFPay hgood fits pf (hx.1 p hp) hL hR
    (X.portsIn_tensorPay hgood fits hy'.2 hx'.2)⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hL q hq
  · exact hR q hq

/-- Capping a loop keeps the ports in `good`. -/
theorem NodePortsIn.capLoopNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) (p : ℕ × Bool) {x : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1)
    (hx : NodePortsIn T core ws good es x) : NodePortsIn T core ws good es (X.capLoopNF F ws pa p x) := by
  have hx' := NodePortsIn.rotKNF X hgood fits pf (x.1.idxOf p) x hx
  have hD : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2, q.1 ∈ es :=
    fun q hq => hx'.1 q (List.drop_subset _ _ hq)
  have hm : (Direct.mate p).1 ∈ es := by simpa [Direct.mate] using hx.1 p hp
  exact ⟨hD, X.portsIn_capNFPay hgood fits pf hm (fun q hq => absurd hq List.not_mem_nil) hD hx'.2⟩

/-- An elimination step keeps the ports in `good`. -/
theorem NodePortsIn.elimStepNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, NodePortsIn T core ws good es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, NodePortsIn T core ws good es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,hp,-⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NodePortsIn.fuseNF X hgood fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,hp,-⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NodePortsIn.capLoopNF X hgood fits pf p hp (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The nodes of the elimination keep reading good letters.** -/
theorem NodePortsIn.eliminateNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a)
    (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, NodePortsIn T core ws good es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, NodePortsIn T core ws good es x
  | 0, _, h => h
  | k + 1, _, h => NodePortsIn.eliminateNF hgood fits pf k _ (NodePortsIn.elimStepNF X hgood fits pf h)

/-- Closing the nodes keeps the ports in `good`. -/
theorem NodePortsIn.closeNF (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, NodePortsIn T core ws good es x) →
      NodePortsIn T core ws good es (X.closeNF F ws nodes)
  | [], _ => ⟨fun q hq => absurd hq List.not_mem_nil, ⟨X.good_e₀ fits, trivial⟩, T.factorOK_none true,
      T.factorOK_none false⟩
  | x :: xs, h => by
    have ih := NodePortsIn.closeNF hgood fits xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨fun q hq => ?_, X.portsIn_tensorPay hgood fits hx.2 ih.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact ih.1 q hq

/-- **The owner of a node reads good letters** when its payload does: the vacuum coupons of its factors read the
empty word and the words of their currents, and write no core. -/
theorem portsIn_ownerRecipe (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) (fits : T.FuseFits X F ws cross)
    {pay : NFPay K} (h : PayPortsIn T core ws good pay) :
    (X.ownerRecipe F pay).PortsIn core ws good ∧ (X.ownerRecipe F pay).CoreEnds core ws good :=
  ⟨Expr.PortsIn.comp ⟨X.portsIn_vexprE hgood fits h.2.1, X.portsIn_vexprE hgood fits h.2.2⟩ h.1.1,
    Expr.CoreEnds.comp_tensor ⟨X.coreEnds_vexprE _, X.coreEnds_vexprE _⟩ h.1.2⟩

end ReplayTable.FoldedExtraction

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {core : ℕ → Bool}
  {good : Letter → Prop}

/-- The map left in the place of an open factor reads good letters when the factor does: a vacuum coupon becomes the
identity of its target. -/
theorem portsIn_factorSplit {ws : WordProgram} {e : Expr} (h : e.PortsIn core ws good) :
    (factorSplit e).2.PortsIn core ws good := by
  cases e with
  | coupon l x y => exact h.2
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- The second part of a factor split keeps the core ends in `good`. -/
theorem coreEnds_factorSplit {ws : WordProgram} {e : Expr} (h : e.CoreEnds core ws good) :
    (factorSplit e).2.CoreEnds core ws good := by
  cases e with
  | coupon l x y => trivial
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

/-- **A node of a disk starts the fusion reading good letters**: a coupon reads the empty word and its row word, a
vacuum the identity of its port, an owner the map of its recipe with its vacuum coupons replaced by the identities of
their targets, with the cores of the recipe. -/
theorem nodePortsIn_initPay (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a) {ws : WordProgram} {cross : List ℕ}
    {F : FuseAddrs} (fits : T.FuseFits X F ws cross) {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {es : List ℕ}
    (pf : PortsFit ws cross pa word es) {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v)
    (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrow : ∀ a ∈ ws.word (rowAddr i), good a)
    (hrec : ∀ recipe, v.1 = .inr recipe → recipe.PortsIn core ws good ∧ recipe.CoreEnds core ws good) :
    NodePortsIn T core ws good es (v.2, initPay T F pa rowAddr i v) := by
  refine ⟨hports, ?_⟩
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, -⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact ⟨⟨⟨X.good_e₀ fits, hrow⟩, trivial⟩, T.factorOK_none true, T.factorOK_none false⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    have hpa : (Expr.identity (pa (r, false))).PortsIn core ws good :=
      X.good_cross hgood fits (pf.cross r (hports (r, false) List.mem_cons_self) false)
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨⟨hpa, trivial⟩, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false⟩
    · have hf : ω ∈ T.vacua false := by
        cases s with
        | false => exact hω
        | true => exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨⟨hpa, trivial⟩, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf⟩
  · simp only at hr
    subst hr
    obtain ⟨hP, hC⟩ := hrec _ rfl
    obtain ⟨hvb, hva, hJ⟩ := Expr.PortsIn.of_comp_tensor hP
    obtain ⟨cvb, cva, cJ⟩ := Expr.CoreEnds.of_comp_tensor hC
    exact ⟨⟨Expr.PortsIn.comp ⟨portsIn_factorSplit hvb, portsIn_factorSplit hva⟩ hJ,
      Expr.CoreEnds.comp_tensor ⟨coreEnds_factorSplit cvb, coreEnds_factorSplit cva⟩ cJ⟩,
      factorOK_factorSplit hb, factorOK_factorSplit ha⟩

/-- An open factor of an owner is typed and reads the empty word at its source when its vacuum coupon does. -/
theorem OpenFactor.typed_src {ws : WordProgram} {s : Bool} {e : Expr} (h : T.OpenFactor ws s e)
    (hc : ∀ l x y, e = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l, true)]) :
    e.Typed ws ∧ e.src ws = [] := by
  rcases h with (⟨w, rfl, hw⟩ | ⟨l, -, x, y, rfl⟩) | ⟨w, rfl⟩
  · exact ⟨trivial, hw⟩
  · exact ⟨trivial, (hc l x y rfl).1⟩
  · exact ⟨trivial, rfl⟩

/-- **An owner of a disk reads good letters at its ports outside its island cores and at the ends of the cores** when
it does as a typed state and its port words read good letters: the fusion types it (`FuseNode`), its open factors on
the empty source and its map from their targets to its port words. -/
theorem FuseNode.ports_in {ws : WordProgram} {word : ℕ → Word} {v : MacroVertex} (hv : X.FuseNode ws word v)
    {recipe : Expr} (hr : v.1 = .inr recipe) (hT : recipe.PortsInTyped core ws good)
    (hports : ∀ a ∈ v.2.flatMap (portWord word), good a) :
    recipe.PortsIn core ws good ∧ recipe.CoreEnds core ws good := by
  rcases hv with ⟨l, hl, -⟩ | ⟨s, ω, r, hvr, -⟩ | ⟨vb, va, J₀, hvr, hb, ha, tb, ta, -, -, hsrc, htgt, tJ, -⟩
  · rw [hl] at hr
    cases hr
  · rw [hvr] at hr
    cases hr
  · rw [hvr] at hr
    cases hr
    obtain ⟨tvb, svb⟩ := OpenFactor.typed_src (X := X) hb tb
    obtain ⟨tva, sva⟩ := OpenFactor.typed_src (X := X) ha ta
    refine hT ⟨⟨tvb, tva⟩, tJ, hsrc.symm⟩ ?_ ?_
    · show vb.src ws ++ va.src ws = []
      rw [svb, sva]
      rfl
    · show ∀ a ∈ J₀.tgt ws, good a
      rw [htgt]
      exact hports

variable (X)

/-- **The fused node of a disk whose owners read good letters reads good letters** (Section 14), when old letters
are good: the words the fusion reads are ribbon words of the disk, old by `oldBased`, words of currents, the empty word,
transport words and product words, the row of a coupon of the disk reads its port words, and the cores are those of the
owners of the disk and capped coupons; its factors are of their shores. -/
theorem fusedNode_payPortsIn (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.PortsIn core m.1 good ∧ recipe.CoreEnds core m.1 good) :
    PayPortsIn T core (m.1 ++ X.fuseMoreOf m O IO Bd) good (X.fusedNode m O IO Bd).2 := by
  obtain ⟨fits, pf, rows⟩ := X.fuseWrite_inputs m O IO Bd wf hn in_names oldBased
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
  have hrow : ∀ (n : ℕ) (h : n < O.length), ∀ a ∈ (m.1 ++ X.fuseMoreOf m O IO Bd).word (X.fuseRowAddr m O IO Bd n),
      good a := by
    intro n h a ha
    rw [rows n h] at ha
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
    have hO : O[n] ∈ O := List.getElem_mem h
    have old := (oldBased q.1 (port_in _ hO q hq)).1
    rw [← wordSame q.1 (portName _ hO q hq)] at old
    refine hgood a ?_
    unfold portWord at ha
    split at ha
    · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact old b hb
    · exact old a ha
  have start : ∀ x ∈ X.fuseStart m O IO Bd,
      NodePortsIn T core (m.1 ++ X.fuseMoreOf m O IO Bd) good (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨n, hn', rfl⟩ := List.mem_mapIdx.mp hx
    have hvO : O[n] ∈ O := List.getElem_mem hn'
    refine nodePortsIn_initPay hgood fits pf (kinds' _ hvO) (port_in _ hvO) (hrow n hn') fun recipe hr => ?_
    have hin := wf.recipes _ (inO _ hvO) recipe hr
    exact ⟨(hrec _ hvO recipe hr).1.append hin _, (hrec _ hvO recipe hr).2.append hin _⟩
  have closed := NodePortsIn.closeNF X hgood fits _ (NodePortsIn.eliminateNF X hgood fits pf IO.length _ start)
  have node := NodePortsIn.rotKNF X hgood fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) _ closed
  exact node.2

/-- **The fused owner of a disk whose owners read good letters reads good letters** at its ports outside its island
cores and at the ends of the cores (Section 14), when old letters are good: the words the fusion reads are ribbon
words of the disk, old by `oldBased`, words of currents, the empty word, transport words and product words, the row of
a coupon of the disk reads its port words, and the cores are those of the owners of the disk and capped coupons. -/
theorem fusedOwner_portsIn (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.PortsIn core m.1 good ∧ recipe.CoreEnds core m.1 good) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).PortsIn core (m.1 ++ X.fuseMoreOf m O IO Bd)
        good ∧
      (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).CoreEnds core (m.1 ++ X.fuseMoreOf m O IO Bd)
        good := by
  obtain ⟨fits, -, -⟩ := X.fuseWrite_inputs m O IO Bd wf hn in_names oldBased
  exact X.portsIn_ownerRecipe hgood fits
    (X.fusedNode_payPortsIn m O IO Bd wf hn kinds in_names oldBased port_in hgood hrec)

/-- **The factors of the fused node of a disk are of their shores** (Section 14). -/
theorem fusedNode_factorOK (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst) :
    T.FactorOK true (X.fusedNode m O IO Bd).2.fb ∧ T.FactorOK false (X.fusedNode m O IO Bd).2.fa :=
  (X.fusedNode_payPortsIn (core := fun _ => false) (good := fun _ => True) m O IO Bd wf hn kinds in_names oldBased
    port_in (fun _ _ => trivial) fun _ _ r _ => ⟨Expr.portsIn_true r, Expr.coreEnds_true r⟩).2

/-- **The fused owner of a disk whose owners read good letters as typed states reads good letters** at its ports
outside its island cores and at the ends of the cores (Section 14): every owner of the disk is typed by the fusion
on its port words, ribbons of the disk of old letters. -/
theorem fusedOwner_portsIn_typed (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (hgood : ∀ a : Letter, a.1 ∈ T.oldLetters → good a)
    (hrec : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.PortsInTyped core m.1 good) :
    (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).PortsIn core (m.1 ++ X.fuseMoreOf m O IO Bd)
        good ∧
      (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).CoreEnds core (m.1 ++ X.fuseMoreOf m O IO Bd)
        good := by
  refine X.fusedOwner_portsIn m O IO Bd wf hn kinds in_names oldBased port_in hgood fun v hv recipe hr => ?_
  refine FuseNode.ports_in (kinds v hv) hr (hrec v hv recipe hr) fun a ha => hgood a ?_
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  have old := (oldBased q.1 (port_in v hv q hq)).1
  unfold portWord at ha
  split at ha
  · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact old b hb
  · exact old a ha

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
