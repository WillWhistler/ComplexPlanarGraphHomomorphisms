module

public import SymPlGH.Paper.Section14PlusC1CapShape
public import SymPlGH.Paper.Section14PlusC1CapRows
public import SymPlGH.Paper.Section14PlusC1BandSound
public import SymPlGH.Paper.Section14PlusCapNode

/-!
# The rows of the parts of the pairings read their parts (Lemma 14.36)

`Record.capRows_sound`: at every node standing in `D⁺`, every row of its disc and of its construction (C1) reads the
part of a pairing at its path (`PCap`); every letter of the cap or of the nested caps of `D⁺` at the leaf of the row
is read by an entry of one letter of `Record.letterEs'` at the path as the letter of the part (`CapCov`); and the leaf
of the row is the cap of a closing of a node of the program, or the first leaf of nested caps of ports of nodes of the
program standing in `D⁺` (`CapT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Moves

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {Tp : ℕ → Option (List (ℕ × Bool)) → Piece P → Prop}

theorem capCov_pref {c : CapRow} {pp : Piece P} {E : List LetterEntry} (pre : List Step)
    (h : CapCov Cat ws c pp E) : CapCov Cat ws (pre ++ c.1, c.2) pp (prefL pre E) := by
  unfold CapCov at h ⊢
  rcases hc : c.2.2 with _ | ps <;> rw [hc] at h <;> simp only
  · obtain ⟨w, hw, hj⟩ := h
    refine ⟨w, hw, fun j hj' => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj j hj'
    exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hk⟩
  · obtain ⟨hw, hj⟩ := h
    refine ⟨hw, fun x g hx => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj x g hx
    exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hk⟩

theorem capCov_mono {c : CapRow} {pp : Piece P} {E E' : List LetterEntry} (hE : ∀ e ∈ E, e ∈ E')
    (h : CapCov Cat ws c pp E) : CapCov Cat ws c pp E' := by
  unfold CapCov at h ⊢
  rcases hc : c.2.2 with _ | ps <;> rw [hc] at h <;> simp only
  · obtain ⟨w, hw, hj⟩ := h
    refine ⟨w, hw, fun j hj' => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj j hj'
    exact ⟨e, hE e he, hp, hk⟩
  · obtain ⟨hw, hj⟩ := h
    refine ⟨hw, fun x g hx => ?_⟩
    obtain ⟨e, he, hp, hk⟩ := hj x g hx
    exact ⟨e, hE e he, hp, hk⟩

theorem capRowIn_pref {Δ Δ' : Disc Letter (Piece P)} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q pp}, PCap Δ Q pp → PCap Δ' (pre ++ Q) pp) {c : CapRow} (h : CapRowIn Cat ws Tp Δ E c) :
    CapRowIn Cat ws Tp Δ' (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hf hS, capCov_pref pre hcov, hT⟩

theorem capRowInB_pref {b b' : Body Letter (Piece P)} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q pp}, PCapB b Q pp → PCapB b' (pre ++ Q) pp) {c : CapRow} (h : CapRowInB Cat ws Tp b E c) :
    CapRowInB Cat ws Tp b' (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hf hS, capCov_pref pre hcov, hT⟩

theorem capRowIn_body {b : Body Letter (Piece P)} {Δ : Disc Letter (Piece P)} {E : List LetterEntry}
    (pre : List Step) (hf : ∀ {Q pp}, PCapB b Q pp → PCap Δ (pre ++ Q) pp) {c : CapRow}
    (h : CapRowInB Cat ws Tp b E c) : CapRowIn Cat ws Tp Δ (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hf hS, capCov_pref pre hcov, hT⟩

theorem capRowInB_disc {Δ : Disc Letter (Piece P)} {b : Body Letter (Piece P)} {E : List LetterEntry}
    (pre : List Step) (hf : ∀ {Q pp}, PCap Δ Q pp → PCapB b (pre ++ Q) pp) {c : CapRow}
    (h : CapRowIn Cat ws Tp Δ E c) : CapRowInB Cat ws Tp b (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hf hS, capCov_pref pre hcov, hT⟩

theorem capRowIn_mono {Δ : Disc Letter (Piece P)} {E E' : List LetterEntry} (hE : ∀ e ∈ E, e ∈ E') {c : CapRow}
    (h : CapRowIn Cat ws Tp Δ E c) : CapRowIn Cat ws Tp Δ E' c := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hS, capCov_mono hE hcov, hT⟩

theorem capRowInB_mono {b b' : Body Letter (Piece P)} {E E' : List LetterEntry}
    (hb : ∀ {Q pp}, PCapB b Q pp → PCapB b' Q pp) (hE : ∀ e ∈ E, e ∈ E') {c : CapRow}
    (h : CapRowInB Cat ws Tp b E c) : CapRowInB Cat ws Tp b' E' c := by
  obtain ⟨pp, hS, hcov, hT⟩ := h
  exact ⟨pp, hb hS, capCov_mono hE hcov, hT⟩

theorem forall_capPrefR {pre : List Step} {cs : List CapRow} {p : CapRow → Prop}
    (h : ∀ c ∈ cs, p (pre ++ c.1, c.2)) : ∀ c ∈ capPrefR pre cs, p c := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact h c0 hc0

theorem forall_capAppend {cs ds : List CapRow} {p : CapRow → Prop} (h : ∀ c ∈ cs, p c) (h' : ∀ c ∈ ds, p c) :
    ∀ c ∈ cs ++ ds, p c := fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)

/-- The rows of a disc as rows of its construction (C1) with the one disc. -/
theorem capRows_disc_body {Δ : Disc Letter (Piece P)} {E : List LetterEntry} {cs : List CapRow}
    (h : ∀ c ∈ cs, CapRowIn Cat ws Tp Δ E c) :
    ∀ c ∈ capPrefR [Step.tens_l] cs, CapRowInB Cat ws Tp (.disc Δ .nil) (prefL [Step.tens_l] E) c :=
  forall_capPrefR fun c hc => capRowInB_disc _ (fun h => .disc h) (h c hc)

end Moves

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The facts of `D⁺` of a row**: at a closing the part is the cap of a node `p` of the program and the leaf of the
row is that cap of `D⁺`; at nested caps the ports are those of items that are nodes of the program, and the nested
caps of the ports stand in `D⁺` from the leaf of the row. -/
def CapT (oT : ℕ) (ops : Option (List (ℕ × Bool))) (pp : Piece P) : Prop :=
  match ops with
  | none => ∃ p, p < r.program.length ∧ pp.expr = .cap (Cat.flatAddr r.program p, true) ∧
      (oT, CExpr.cap (Cat.flatAddr r.program p, true)) ∈ leavesFrom (Record.plusD Cat K r) 0
  | some ps => ∃ c₁ : List Item, ps = Cat.ports r.program c₁ ∧ c₁.all (itemIsNode r.program) = true ∧
      SitsAt Cat r.program (Record.plusD Cat K r) (Cat.capPorts r.program ps) oT

/-- **The rows of the node `i` standing at the leaf `o` read their parts** in its disc and its construction (C1), with
the facts of `D⁺`. -/
def Record.CapSoundAt (i o : ℕ) : Prop :=
  WrapNodeAt Cat K r i o →
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ c ∈ (Record.capRows Cat K r leg cands i o).1,
        CapRowIn Cat r.program (CapT Cat K r) Δ
          (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).1 c) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ c ∈ (Record.capRows Cat K r leg cands i o).2,
        CapRowInB Cat r.program (CapT Cat K r) b
          (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).2.1 c)

variable {Cat K r} in
/-- **The nested caps of the ports of a map of a rotated form stand in `D⁺`** at their child leaf. -/
theorem WrapNodeAt.rotMap_caps {i o : ℕ} (h : WrapNodeAt Cat K r i o) {tR tL a k : ℕ}
    (hi : r.exprs[i]? = some (.rotMap tR tL a k))
    {lR lL lJ cR cL cJ : List Item × List Item}
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K a = some lJ)
    (hj : splitItems r.program k lJ.2 = some cJ)
    (hr : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hl : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL) :
    SitsAt Cat r.program (Record.plusD Cat K r) (Cat.capPorts r.program (Cat.ports r.program cJ.1))
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o) := by
  obtain ⟨t, ht, hs⟩ := h
  have hx : Record.xAt Cat K r i = t := by simp [Record.xAt, ht]
  obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi', he] at ht
  simp only [PlusCatalogue.nodePlus, hR, hL, hJ, hj, hr, hl, Option.bind_some, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at ht
  obtain ⟨xR, _, xL, _, xJ, _, cLt, _, cRt, _, rfl⟩ := ht
  unfold Record.childOff
  rw [hx]
  exact hs.of_compressedSub (p := [Step.compR, Step.compR, Step.compR, Step.tens_l]) (by simp [compressedSub])

variable {Cat K r} in
/-- **The rows of a composite of two nodes** (`compParts`): the rows of the construction (C1) of the second. -/
theorem compParts_cap {na nm : NodeParts P} {M : List CapRow} {E F : List LetterEntry}
    (hM : ∀ b, nm.body = some b → ∀ c ∈ M, CapRowInB Cat r.program (CapT Cat K r) b E c) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ c ∈ capPrefR [Step.compR] M, CapRowIn Cat r.program (CapT Cat K r) Δ (F ++ prefL [Step.compR] E) c) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ c ∈ capPrefR [Step.tens_l] (capPrefR [Step.compR] M),
        CapRowInB Cat r.program (CapT Cat K r) b (prefL [Step.tens_l] (F ++ prefL [Step.compR] E)) c) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ c ∈ capPrefR [Step.compR] M, CapRowIn Cat r.program (CapT Cat K r)
        (.local (l.src (plusKinds Cat r.program)) (some l) bm) (F ++ prefL [Step.compR] E) c :=
      forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_right _ he)
        (capRowIn_body _ (fun h => .bodyL h) (hM bm hb c hc))
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capRows_disc_body hD
  · simp

set_option maxHeartbeats 4000000 in
/-- **The rows of every node standing in `D⁺` read their parts.** -/
theorem Record.capRows_sound
    (hcloseW : ∀ (i a n p : ℕ), r.exprs[i]? = some (ENode.close a n p) → p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hwt : r.WellTyped K) (hlin : r.ExprsLinear) :
    ∀ i o, Record.CapSoundAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hch : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i] = E → WrapChild E a p →
      a < i ∧ Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
        (∀ Δ, (Record.partsAt' Cat leg cands K r a).disc = some Δ →
          ∀ c ∈ (Record.capRows Cat K r leg cands a (Record.childOff Cat K r i p o)).1,
            CapRowIn Cat r.program (CapT Cat K r) Δ (Record.letterEs' Cat K r leg cands
              (Record.c1Ext Cat K r leg cands) a (Record.childOff Cat K r i p o)).1 c) ∧
        (∀ b, (Record.partsAt' Cat leg cands K r a).body = some b →
          ∀ c ∈ (Record.capRows Cat K r leg cands a (Record.childOff Cat K r i p o)).2,
            CapRowInB Cat r.program (CapT Cat K r) b (Record.letterEs' Cat K r leg cands
              (Record.c1Ext Cat K r leg cands) a (Record.childOff Cat K r i p o)).2.1 c) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, by simp [Record.envParts', hai], ih a hai _ hwa⟩
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  have hw0 := hw
  obtain ⟨cT, hcT, hsT⟩ := hw
  have hxT := hcT
  rw [plusAt_eq _ _ _ _ _ hi] at hxT
  rw [hpe, Record.capRows, dite_eq_left hi, Record.letterEs', dite_eq_left hi]
  cases heq : r.exprs[i] with
  | juxt a b =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [Step.tens_l] heq .juxtL
      obtain ⟨hbi, heb, hB1, hB2⟩ := hch _ b [Step.tens_r] heq .juxtR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_capAppend (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_left _ he)
            (capRowIn_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc)))
          (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_right _ he)
            (capRowIn_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc)))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_capAppend (fun c hc => capRowInB_mono PCapB.append_left
            (fun e he => List.mem_append_left _ he) (hA2 ba hba c hc))
          (forall_capPrefR fun c hc => capRowInB_mono (fun h => h) (fun e he => List.mem_append_right _ he)
            (capRowInB_pref _ PCapB.append_right (hB2 bb hbb c hc)))
  | mtensor a b =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [Step.tens_l] heq .mtensorL
      obtain ⟨hbi, heb, hB1, hB2⟩ := hch _ b [Step.tens_r] heq .mtensorR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_capAppend (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_left _ he)
            (capRowIn_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc)))
          (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_right _ he)
            (capRowIn_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc)))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_capAppend (fun c hc => capRowInB_mono PCapB.append_left
            (fun e he => List.mem_append_left _ he) (hA2 ba hba c hc))
          (forall_capPrefR fun c hc => capRowInB_mono (fun h => h) (fun e he => List.mem_append_right _ he)
            (capRowInB_pref _ PCapB.append_right (hB2 bb hbb c hc)))
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | apply m a =>
      obtain ⟨hmi, hem, -, hM2⟩ := hch _ m [Step.compR] heq .applyR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hem, dite_eq_left hmi]
      exact compParts_cap hM2
  | mcomp a b =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .mcompL
      obtain ⟨hbi, heb, -, hB2⟩ := hch _ b [Step.compR] heq .mcompR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts, hea, heb, dite_eq_left hai, dite_eq_left hbi]
      have hC := compParts_cap (Cat := Cat) (K := K) (r := r) (na := Record.partsAt' Cat leg cands K r a)
        (nm := Record.partsAt' Cat leg cands K r b)
        (F := innerL [Step.compL] (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i [Step.compL] o)).2.2) hB2
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      generalize (Record.partsAt' Cat leg cands K r b).port = opb
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
      all_goals try exact hC
      by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program da T
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ
          exact fun c hc => capRowIn_mono (fun e he => List.mem_cons_of_mem _ he) (hA1 _ rfl c hc)
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd
          exact capRows_disc_body fun c hc => capRowIn_mono (fun e he => List.mem_cons_of_mem _ he)
            (hA1 _ rfl c hc)
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
        exact hC
  | scalar cc a =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [] heq .scalar
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dite_eq_left hai]
      exact ⟨hA1, hA2⟩
  | close a n p =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .close
      have hp := hcloseW i a n p (hsome _ heq)
      have hleaf := Record.c1Cap_close_leaf hw0 (hsome _ heq)
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dite_eq_left hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq,
        Record.closeLetterEs]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      set oC := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o with hoC
      set Δr : Disc Letter (Piece P) := .pairing da (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
        (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
          Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩ with hΔr
      set E0 := prefL [Step.compL] (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i [Step.compL] o)).1 ++
        closePortEntries Cat r.program cd.1.1 cd.2.2 p (Record.childOff Cat K r i [Step.compR, Step.tens_l] o) oC
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o) with hE0
      have hown : CapRowIn Cat r.program (CapT Cat K r) Δr E0 (pairPartSteps, oC, none) := by
        refine ⟨_, .pair, ⟨Cat.flatAddr r.program p, rfl, fun j hj => ?_⟩, ⟨p, hp, rfl, hleaf⟩⟩
        refine ⟨partL [Step.compR, Step.tens_r, Step.tens_l] oC (.ext rotOneTag [j, 0, j]),
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)), rfl, rfl⟩
        exact idxEntries_mem (o := oC) (nLeaves := 1)
          (bound := (portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, true)).length)
          (idx := fun x => if x.1 = oC then some x.2 else none)
          (tgt := fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)) (x := (oC, j)) (j := j)
          (by simp) (by simp) (by simp) hj
      have hD : ∀ c ∈ capPrefR [Step.compL] (Record.capRows Cat K r leg cands a
          (Record.childOff Cat K r i [Step.compL] o)).1 ++ [(pairPartSteps, oC, none)],
          CapRowIn Cat r.program (CapT Cat K r) Δr E0 c :=
        forall_capAppend (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_left _ he)
          (capRowIn_pref _ (fun h => .pairing h) (hA1 da rfl c hc)))
          (fun c hc => by rw [List.mem_singleton.mp hc]; exact hown)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capRows_disc_body hD
  | placeCup p a n =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .placeCup
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dite_eq_left hai]
      generalize hsp : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = oc
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases oc with _ | c0 <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      set Xs := cupBlocks Cat r.program p (Record.gapPlan Cat K r) with hXs
      have hI := capInsR_ok (Cat := Cat) (ws := r.program) (K := plusKinds Cat r.program) (Tp := CapT Cat K r) da
        (discLetters Cat r.program c0.1).length Xs
        (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
          .cup (Xs.getD j []).length ((Xs.take j).map List.length).sum)) _ _ (hA1 da rfl)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, Option.some.injEq] at hΔ; subst hΔ
        exact fun c hc => capRowIn_mono (fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) (hI c hc)
      · simp only [Option.map_some, Option.some.injEq] at hbd; subst hbd
        exact capRows_disc_body fun c hc =>
          capRowIn_mono (fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) (hI c hc)
  | rotate a k =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotate
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dite_eq_left hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq,
        Record.rotateLetterEs]
      generalize hoc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      obtain ⟨la, hla, hsp⟩ := Option.bind_eq_some_iff.mp hoc
      have hall := rotMap_cut_nodes' hwt hlin hshape hda hla hsp
      have hsits := Record.c1Cap_rotate_sits hw0 (hsome _ heq) (c₁ := c.1) (c₂ := c.2) hoc
      set Δr : Disc Letter (Piece P) := .pairing (wrapItems Cat r.program da c.1) []
        (WordNode.dualWord (discLetters Cat r.program c.1))
        (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
        ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
          WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩ with hΔr
      set oD := Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o with hoD
      set E0 := rotateEntries Cat r.program c.1 c.2 (Record.childOff Cat K r i [Step.compL] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_r] o) oD
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_r] o) with hE0
      set E1 := E0 ++ prefL (rotatePath c.1.length)
        (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 with hE1
      have hown : CapRowIn Cat r.program (CapT Cat K r) Δr E1
          (pairPartSteps, oD, some (Cat.ports r.program c.1)) := by
        refine ⟨_, .pair, ⟨rfl, fun x g hx => ?_⟩, ⟨c.1, rfl, hall, hsits⟩⟩
        obtain ⟨hlo, hhi, -⟩ := capGroupIndex_bounds Cat r.program hx
        have hx2 := capGroupIndex_lt_sum hx
        refine ⟨partL (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c.1))) g).1 x.1
          (.ext rotOneTag [x.2, (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c.1))) g).2.1,
            (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c.1))) g).2.2]),
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), rfl, rfl⟩
        exact idxEntries_mem hx hlo hhi (by omega)
      have hold : ∀ c' ∈ capPrefR (rotatePath c.1.length) (Record.capRows Cat K r leg cands a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
          CapRowIn Cat r.program (CapT Cat K r) Δr E1 c' :=
        forall_capPrefR fun c' hc' => capRowIn_mono (fun e he => List.mem_append_right _ he)
          (capRowIn_pref _ (fun h => by
            simpa [rotatePath] using PCap.pairing (L := []) (Y := WordNode.dualWord (discLetters Cat r.program c.1))
              (R := discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
              (pp' := ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
                WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩)
              (PCap.into_wrapItems (Cat := Cat) (ws := r.program) c.1 h)) (hA1 da rfl c' hc'))
      have hD := forall_capAppend hold (fun c' hc' => by rw [List.mem_singleton.mp hc']; exact hown)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capRows_disc_body hD
  | rotMap tR tL j k =>
      obtain ⟨hji, hej, hJ1, -⟩ := hch _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotMap
      rw [nodePartsWith_rotMap]
      simp only [rotMapDisc', hej, dite_eq_left hji, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq]
      rw [Record.rotMapLetterEs, dite_eq_left hi]
      simp only [heq]
      generalize hdj : (Record.partsAt' Cat leg cands K r j).disc = odj at hJ1
      rcases odj with _ | dJ
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      rcases hlR : r.exprLegs K tR with _ | lR <;> rcases hlL : r.exprLegs K tL with _ | lL <;>
        rcases hlJ : r.exprLegs K j with _ | lJ <;> dsimp only
      any_goals (simp; done)
      rcases hsJ : splitItems r.program k lJ.2 with _ | cJ <;>
        rcases hsR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
        rcases hsL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
        dsimp only
      any_goals (simp; done)
      split_ifs with hall
      swap
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      have hsits := WrapNodeAt.rotMap_caps hw0 (hsome _ heq) hlR hlL hlJ hsJ hsR hsL
      rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
        rcases rotSidePieces Cat r.program leg K i 1 2
          (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
      any_goals (simp; done)
      rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> dsimp only
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      have hD : ∀ c ∈ capPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
          (Record.capRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 ++
          [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o,
            some (Cat.ports r.program cJ.1))],
          CapRowIn Cat r.program (CapT Cat K r) (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ)
            (rotPortEntries Cat r.program oR oL ss (dualPorts (Cat.ports r.program cJ.1))
                (Cat.ports r.program cJ.1) (Cat.ports r.program cJ.2)
                (Record.childOff Cat K r i [Step.compL, Step.tens_r] o)
                (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r] o)
                (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_l] o)
                (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_r] o)
                (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o)
                (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_r] o) ++
              rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o ++
              prefL (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
                (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) j
                  (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1)
            c := by
        refine forall_capAppend (forall_capPrefR fun c hc => capRowIn_mono (fun e he => List.mem_append_right _ he)
          (capRowIn_pref _ (fun h => PCap.into_rotDisc' oR oL ss cJ.1 cJ.2 h) (hJ1 dJ rfl c hc))) ?_
        intro c hc
        rw [List.mem_singleton.mp hc]
        refine ⟨_, PCap.rotDisc'_own oR oL ss cJ.1 cJ.2 dJ, ⟨rfl, fun x g hx => ?_⟩, ⟨cJ.1, rfl, hall, hsits⟩⟩
        obtain ⟨hlo, hhi, -⟩ := capGroupIndex_bounds Cat r.program hx
        have hx2 := capGroupIndex_lt_sum hx
        refine ⟨partL (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program cJ.1))) g).1 x.1
          (.ext rotOneTag [x.2, (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program cJ.1))) g).2.1,
            (rotCapKey Cat r.program
            (leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program cJ.1))) g).2.2]),
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))),
          rfl, rfl⟩
        exact idxEntries_mem hx hlo hhi (by rw [cupGroupLens_dual_sum Cat r.program]; omega)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd; exact capRows_disc_body hD
  | _ => exact ⟨(fun _ h => by simp at h ⊢), (fun _ h => by simp at h ⊢)⟩

end SymPlGH.Paper.Section14Composite
