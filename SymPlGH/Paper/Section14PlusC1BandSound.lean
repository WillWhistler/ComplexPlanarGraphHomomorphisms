module

public import SymPlGH.Paper.Section14PlusC1BandRot
public import SymPlGH.Paper.Section14PlusC1CupSoundLt
public import SymPlGH.Paper.Section14PlusRootSimPlaceCup
public import SymPlGH.Paper.Section14PlusWrapCup
public import SymPlGH.Paper.Section14PlusDiscGeomSeamParts
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The rows of the cups of the bends and of the wraps by one band read their cups (Lemma 14.36)

`Record.bandRows_sound`: at every node standing in `D⁺`, every row of its disc and of its construction (C1) reads a cup
of a bend or of a wrap by one band at its path (`BCup`); every letter of that cup is read by an entry of
`Record.letterEs'` at the path as the letter of `D⁺` of the row; and the leaf of the row is a cup of `D⁺` of a node of
the program carrying the letters of the cup (`BandT`). The hypotheses are those of a closed run: the nodes of the cups
of nodes and of the placed cups are nodes of the program, the program is backward, the record is well typed and its
expressions are linear with the shapes of their targets (so that there are no bendings and the first items of the
rotations are nodes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Moves

variable {A : Type} {Tp : ℕ → ℕ → Word → Prop}

theorem bandRowIn_pref {Δ Δ' : Disc Letter A} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q S}, BCup Δ Q S → BCup Δ' (pre ++ Q) S) {c : CupRow} (h : BandRowIn Tp Δ E c) :
    BandRowIn Tp Δ' (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hf hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hc⟩

theorem bandRowInB_pref {b b' : Body Letter A} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q S}, BCupB b Q S → BCupB b' (pre ++ Q) S) {c : CupRow} (h : BandRowInB Tp b E c) :
    BandRowInB Tp b' (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hf hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hc⟩

theorem bandRowIn_body {b : Body Letter A} {Δ : Disc Letter A} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q S}, BCupB b Q S → BCup Δ (pre ++ Q) S) {c : CupRow} (h : BandRowInB Tp b E c) :
    BandRowIn Tp Δ (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hf hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hc⟩

theorem bandRowInB_disc {Δ : Disc Letter A} {b : Body Letter A} {E : List LetterEntry} (pre : List Step)
    (hf : ∀ {Q S}, BCup Δ Q S → BCupB b (pre ++ Q) S) {c : CupRow} (h : BandRowIn Tp Δ E c) :
    BandRowInB Tp b (prefL pre E) (pre ++ c.1, c.2) := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hf hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← hp], hc⟩

theorem bandRowIn_mono {Δ : Disc Letter A} {E E' : List LetterEntry} (hE : ∀ e ∈ E, e ∈ E') {c : CupRow}
    (h : BandRowIn Tp Δ E c) : BandRowIn Tp Δ E' c := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨e, hE e he, hp, hc⟩

theorem bandRowInB_mono {b b' : Body Letter A} {E E' : List LetterEntry} (hb : ∀ {Q S}, BCupB b Q S → BCupB b' Q S)
    (hE : ∀ e ∈ E, e ∈ E') {c : CupRow} (h : BandRowInB Tp b E c) : BandRowInB Tp b' E' c := by
  obtain ⟨S, hS, hcov, hT⟩ := h
  refine ⟨S, hb hS, fun u hu => ?_, hT⟩
  obtain ⟨e, he, hp, hc⟩ := hcov u hu
  exact ⟨e, hE e he, hp, hc⟩

theorem forall_prefR' {pre : List Step} {cs : List CupRow} {p : CupRow → Prop}
    (h : ∀ c ∈ cs, p (pre ++ c.1, c.2)) : ∀ c ∈ cupPrefR pre cs, p c := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact h c0 hc0

theorem forall_append' {cs ds : List CupRow} {p : CupRow → Prop} (h : ∀ c ∈ cs, p c) (h' : ∀ c ∈ ds, p c) :
    ∀ c ∈ cs ++ ds, p c := fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)

/-- The rows of a disc as rows of its construction (C1) with the one disc. -/
theorem bandRows_disc_body {Δ : Disc Letter A} {E : List LetterEntry} {cs : List CupRow}
    (h : ∀ c ∈ cs, BandRowIn Tp Δ E c) :
    ∀ c ∈ cupPrefR [Step.tens_l] cs, BandRowInB Tp (.disc Δ .nil) (prefL [Step.tens_l] E) c :=
  forall_prefR' fun c hc => bandRowInB_disc _ (fun h => .disc h) (h c hc)

end Moves

theorem compressedBase_compL {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} (c : CExpr S) (o : ℕ) :
    compressedBase c [Step.compL] o = o := by
  cases c <;> simp [compressedBase]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

variable {Cat K r} in
/-- **The rows of a composite of two nodes** (`compParts`): the rows of the construction (C1) of the second. -/
theorem compParts_band {na nm : NodeParts P} {M : List CupRow} {E F : List LetterEntry}
    (hM : ∀ b, nm.body = some b → ∀ c ∈ M, BandRowInB (BandT Cat K r) b E c) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ c ∈ cupPrefR [Step.compR] M, BandRowIn (BandT Cat K r) Δ (F ++ prefL [Step.compR] E) c) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ c ∈ cupPrefR [Step.tens_l] (cupPrefR [Step.compR] M),
        BandRowInB (BandT Cat K r) b (prefL [Step.tens_l] (F ++ prefL [Step.compR] E)) c) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ c ∈ cupPrefR [Step.compR] M, BandRowIn (BandT Cat K r)
        (.local (l.src (plusKinds Cat r.program)) (some l) bm) (F ++ prefL [Step.compR] E) c :=
      forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_right _ he)
        (bandRowIn_body _ (fun h => .bodyL h) (hM bm hb c hc))
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandRows_disc_body hD
  · simp

set_option maxHeartbeats 4000000 in
/-- **The rows of every node standing in `D⁺` read their cups.** -/
theorem Record.bandRows_sound
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hB : Backward r.program) (hwt : r.WellTyped K) (hlin : r.ExprsLinear) :
    ∀ i o, Record.BandSoundAt Cat K r leg cands i o := by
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
          ∀ c ∈ (Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p o)).1,
            BandRowIn (BandT Cat K r) Δ (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
              (Record.childOff Cat K r i p o)).1 c) ∧
        (∀ b, (Record.partsAt' Cat leg cands K r a).body = some b →
          ∀ c ∈ (Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p o)).2,
            BandRowInB (BandT Cat K r) b (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
              (Record.childOff Cat K r i p o)).2.1 c) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, by simp [Record.envParts', hai], ih a hai _ hwa⟩
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  have hw0 := hw
  obtain ⟨cT, hcT, hsT⟩ := hw
  have hxT := hcT
  rw [plusAt_eq _ _ _ _ _ hi] at hxT
  have hxAt : Record.xAt Cat K r i = cT := by simp [Record.xAt, hcT]
  rw [hpe, Record.bandRows, dif_pos hi, Record.letterEs', dif_pos hi]
  cases heq : r.exprs[i] with
  | cup p =>
      rw [heq] at hxT
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hxT
      subst hxT
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      have hp := hcupW i p (Or.inl (hsome _ heq))
      have hT : BandT Cat K r o 0 (Cat.flatW (r.program.word p)) := by
        intro _
        refine ⟨Cat.flatAddr r.program p, false, ?_, Cat.flatAddr_lt _ p hp, fun u _ => ?_⟩
        · exact WrapNodeAt.leaf Cat K r hcT hsT (by simp [leavesFrom])
        · rw [portWordAt_flatAddr_false Cat r.program hp, Nat.zero_add]
      have hD : ∀ c ∈ [bandRow [] o 0], BandRowIn (BandT Cat K r) (Disc.bend (A := Piece P) (Cat.flatW (r.program.word p)))
          [partL [] o (.cup (Cat.flatW (r.program.word p)).length 0)] c := by
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        refine ⟨_, .bend, fun u hu => ⟨_, List.mem_singleton_self _, rfl, Or.inl ⟨_, 0, rfl, by simp [bandRow, bandSt],
          by simp [bandRow, bandSt]; omega, by simp [bandRow, bandSt]⟩⟩, hT⟩
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.some.injEq] at hb; subst hb
        intro c hc
        simp only [cupPrefR, bandRow, List.map_cons, List.map_nil, List.mem_singleton] at hc
        subst hc
        refine ⟨_, .disc .bend, fun u hu => ⟨_, List.mem_singleton_self _, rfl, Or.inl ⟨_, 0, rfl, by simp [bandSt],
          by simp [bandSt]; omega, by simp [bandSt]⟩⟩, hT⟩
  | juxt a b =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [Step.tens_l] heq .juxtL
      obtain ⟨hbi, heb, hB1, hB2⟩ := hch _ b [Step.tens_r] heq .juxtR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dif_pos hai, dif_pos hbi]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_append' (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_left _ he)
            (bandRowIn_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc)))
          (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_right _ he)
            (bandRowIn_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc)))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_append' (fun c hc => bandRowInB_mono BCupB.append_left (fun e he => List.mem_append_left _ he)
            (hA2 ba hba c hc))
          (forall_prefR' fun c hc => bandRowInB_mono (fun h => h) (fun e he => List.mem_append_right _ he)
            (bandRowInB_pref _ BCupB.append_right (hB2 bb hbb c hc)))
  | mtensor a b =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [Step.tens_l] heq .mtensorL
      obtain ⟨hbi, heb, hB1, hB2⟩ := hch _ b [Step.tens_r] heq .mtensorR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dif_pos hai, dif_pos hbi]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_append' (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_left _ he)
            (bandRowIn_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc)))
          (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_right _ he)
            (bandRowIn_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc)))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_append' (fun c hc => bandRowInB_mono BCupB.append_left (fun e he => List.mem_append_left _ he)
            (hA2 ba hba c hc))
          (forall_prefR' fun c hc => bandRowInB_mono (fun h => h) (fun e he => List.mem_append_right _ he)
            (bandRowInB_pref _ BCupB.append_right (hB2 bb hbb c hc)))
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | apply m a =>
      obtain ⟨hmi, hem, -, hM2⟩ := hch _ m [Step.compR] heq .applyR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hem, dif_pos hmi]
      exact compParts_band hM2
  | mcomp a b =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .mcompL
      obtain ⟨hbi, heb, -, hB2⟩ := hch _ b [Step.compR] heq .mcompR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts, hea, heb, dif_pos hai, dif_pos hbi]
      have hC := compParts_band (Cat := Cat) (K := K) (r := r) (na := Record.partsAt' Cat leg cands K r a)
        (nm := Record.partsAt' Cat leg cands K r b)
        (F := innerL [Step.compL] (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
          (Record.childOff Cat K r i [Step.compL] o)).2.2) hB2
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      generalize (Record.partsAt' Cat leg cands K r b).port = opb
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
      all_goals try exact hC
      by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program da T
      · rw [if_pos hc, if_pos hc, if_pos hc]
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ
          exact fun c hc => bandRowIn_mono (fun e he => List.mem_cons_of_mem _ he) (hA1 _ rfl c hc)
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd
          exact bandRows_disc_body fun c hc => bandRowIn_mono (fun e he => List.mem_cons_of_mem _ he) (hA1 _ rfl c hc)
      · rw [if_neg hc, if_neg hc, if_neg hc]
        exact hC
  | scalar cc a =>
      obtain ⟨hai, hea, hA1, hA2⟩ := hch _ a [] heq .scalar
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai]
      exact ⟨hA1, hA2⟩
  | close a n p =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .close
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.closeLetterEs]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ
        exact forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_left _ he)
          (bandRowIn_pref _ (fun h => .pairing h) (hA1 da rfl c hc))
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd
        exact bandRows_disc_body (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_left _ he)
          (bandRowIn_pref _ (fun h => .pairing h) (hA1 da rfl c hc)))
  | placeCup p a n =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compL] heq .placeCup
      rw [heq] at hxT
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hxT
      obtain ⟨x, -, la, hla, c0, hc0, rfl⟩ := hxT
      have hsplit : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c0 := by
        rw [hla]; exact hc0
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai, hsplit]
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases oda with _ | da
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      have hp := hcupW i p (Or.inr ⟨a, n, hsome _ heq⟩)
      set Xs := cupBlocks Cat r.program p (Record.gapPlan Cat K r) with hXs
      set oc := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o with hoc
      have hleaf : (oc, CExpr.cup (Cat.flatAddr r.program p, false)) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
        refine WrapNodeAt.leaf Cat K r hcT hsT ?_
        simp only [hoc, Record.childOff, hxAt]
        exact leaf_of_compressedSub _ [Step.compR, Step.tens_r, Step.tens_l] o _ rfl
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      have hT : ∀ j < Xs.length, BandT Cat K r (placeKf oc Xs j).1 (placeKf oc Xs j).2 (Xs.getD j []) := by
        intro j hj _
        refine ⟨Cat.flatAddr r.program p, false, hleaf, Cat.flatAddr_lt _ p hp, fun u hu => ?_⟩
        rw [portWordAt_flatAddr_false Cat r.program hp, ← flatten_cupBlocks (Cat := Cat) hB hp]
        exact band_getElem_flatten_prefix Xs j u hu
      have hI := bandInsR_ok (K := plusKinds Cat r.program) (Tp := BandT Cat K r) da
        (discLetters Cat r.program c0.1).length Xs (placeKf oc Xs)
        (fun j => ([], oc, .cup (Xs.getD j []).length ((Xs.take j).map List.length).sum)) _ _
        (fun j _ => rfl) hT (hA1 da rfl)
      have hD : ∀ c ∈ bandInsR (plusKinds Cat r.program) da (discLetters Cat r.program c0.1).length Xs
          (placeKf oc Xs) (Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i [Step.compL] o)).1,
          BandRowIn (BandT Cat K r) (da.insertCups (plusKinds Cat r.program) (discLetters Cat r.program c0.1).length Xs)
            (partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
                (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c0.1)) 0 0 none) ::
              partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
                (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c0.2))
                  ((discLetters Cat r.program c0.1).length + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ::
              insCupsEL (plusKinds Cat r.program) isDiscL splitAtL cutAtL da (discLetters Cat r.program c0.1).length Xs
                (fun j => ([], oc, .cup (Xs.getD j []).length ((Xs.take j).map List.length).sum))
                (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
                  (Record.childOff Cat K r i [Step.compL] o)).1) c := by
        exact fun c hc => bandRowIn_mono (fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) (hI c hc)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, Option.some.injEq] at hΔ; subst hΔ
        exact hD
      · simp only [Option.map_some, Option.some.injEq] at hbd; subst hbd
        exact bandRows_disc_body hD
  | rotate a k =>
      obtain ⟨hai, hea, hA1, -⟩ := hch _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotate
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq, Record.rotateLetterEs]
      generalize hoc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      obtain ⟨la, hla, hsp⟩ := Option.bind_eq_some_iff.mp hoc
      have hall := rotMap_cut_nodes' hwt hlin hshape hda hla hsp
      set Δr : Disc Letter (Piece P) := .pairing (wrapItems Cat r.program da c.1) []
        (WordNode.dualWord (discLetters Cat r.program c.1))
        (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
        ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
          WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩ with hΔr
      set E0 := rotateEntries Cat r.program c.1 c.2 (Record.childOff Cat K r i [Step.compL] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_r] o)
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o)
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_r] o) with hE0
      have hoff : Record.childOff Cat K r i [Step.compL] o = o := compressedBase_compL _ _
      have hnew : ∀ c' ∈ (List.range c.1.length).map fun t => bandRow (rotatePath t ++ [Step.compL, Step.tens_r])
          (o + 2 * t) 0, BandRowIn (BandT Cat K r) Δr (E0 ++ prefL (rotatePath c.1.length)
            (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
              (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1) c' := by
        intro c' hc'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc'
        have ht' := List.mem_range.mp ht
        refine ⟨WordNode.dualWord (discLetters Cat r.program [c.1.reverse.getD t (.node 0 false)]), ?_,
          fun u hu => ?_, ?_⟩
        · have := BCup.pairing (L := []) (Y := WordNode.dualWord (discLetters Cat r.program c.1))
            (R := discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
            (pp := ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
              WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩)
            (BCup.wrapItems_own (Cat := Cat) (ws := r.program) c.1 da ht')
          simpa [bandRow, rotatePath] using this
        · rw [Section14Record.length_dualWord] at hu
          obtain ⟨e, he, hp, hcov⟩ := rotate_bandCov Cat r.program c.1 c.2 hall
            (Record.childOff Cat K r i [Step.compL] o) _ _ _ _ ht' hu
          rw [hoff] at hcov
          exact ⟨e, List.mem_append_left _ he, by simpa [bandRow] using hp, by simpa [bandRow, bandSt] using hcov⟩
        · intro hne
          obtain ⟨pre, post, hdec, hpost⟩ := rev_decomp c.1 (Item.node 0 false) ht'
          have hmem : c.1.reverse.getD t (.node 0 false) ∈ c.1 := by
            rw [List.getD_eq_getElem _ _ (by simpa using ht')]; exact List.mem_reverse.mp (List.getElem_mem _)
          obtain ⟨q, bq, hit⟩ := all_nodes_mem hall hmem
          rw [hit] at hdec hne ⊢
          have hallp : post.all (itemIsNode r.program) = true :=
            List.all_eq_true.mpr fun it h => List.all_eq_true.mp hall it (by rw [hdec]; simp [h])
          have hpl : (Cat.ports r.program post).length = t := by
            rw [ports_length_of_nodes Cat r.program post hallp, hpost]
          have hwc := WrapNodeAt.rotate_cup hw0 hwt (hsome _ heq) hla hsp hdec hne
          rw [hpl] at hwc
          refine ⟨_, _, by simpa [bandRow] using hwc.leaf, hwc.below, fun u hu => ?_⟩
          rw [← p36_wrapNode_word Cat r.program q bq]
          simp [bandRow, bandSt]
      have hold : ∀ c' ∈ cupPrefR (rotatePath c.1.length) (if h : a < i then Record.bandRows Cat K r leg cands a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) else ([], [])).1,
          BandRowIn (BandT Cat K r) Δr (E0 ++ prefL (rotatePath c.1.length)
            (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) a
              (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1) c' := by
        simp only [dif_pos hai]
        exact forall_prefR' fun c' hc' => bandRowIn_mono (fun e he => List.mem_append_right _ he)
          (bandRowIn_pref _ (fun h => by
            simpa [rotatePath] using BCup.pairing (L := []) (Y := WordNode.dualWord (discLetters Cat r.program c.1))
              (R := discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
              (pp := ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
                WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩)
              (BCup.into_wrapItems (Cat := Cat) (ws := r.program) c.1 h)) (hA1 da rfl c' hc'))
      have hD := forall_append' hold hnew
      simp only [dif_pos hai] at hD ⊢
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandRows_disc_body hD
  | rotMap tR tL j k =>
      obtain ⟨hji, hej, hJ1, -⟩ := hch _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotMap
      rw [nodePartsWith_rotMap]
      simp only [rotMapDisc', hej, dif_pos hji, Record.c1Ext, Record.rotExtLetterEs, hsome _ heq]
      rw [Record.rotMapLetterEs, dif_pos hi]
      simp only [heq]
      generalize hdj : (Record.partsAt' Cat leg cands K r j).disc = odj at hJ1
      rcases odj with _ | dJ
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
        rcases r.exprLegs K j with _ | lJ <;> dsimp only
      any_goals (simp; done)
      rcases splitItems r.program k lJ.2 with _ | cJ <;>
        rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
        rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
        dsimp only
      any_goals (simp; done)
      split_ifs
      swap
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
        rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
      any_goals (simp; done)
      rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> dsimp only
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ
        exact forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_right _ he)
          (bandRowIn_pref _ (fun h => BCup.into_rotDisc' oR oL ss cJ.1 cJ.2 h) (hJ1 dJ rfl c hc))
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd
        exact bandRows_disc_body (forall_prefR' fun c hc => bandRowIn_mono (fun e he => List.mem_append_right _ he)
          (bandRowIn_pref _ (fun h => BCup.into_rotDisc' oR oL ss cJ.1 cJ.2 h) (hJ1 dJ rfl c hc)))
  | _ => exact ⟨(fun _ h => by simp at h ⊢), (fun _ h => by simp at h ⊢)⟩

end SymPlGH.Paper.Section14Composite
