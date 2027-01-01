module

public import SymPlGH.Paper.Section14PlusC1CupSound
public import SymPlGH.Paper.Section14RecordExprsTgtShape
public import SymPlGH.Paper.Section14DiscBitsDetached

/-!
# The rows of the cups read their cups: the induction over the nodes (Lemma 14.36)

`Record.cupRows_sound`: at every node standing in `D⁺`, the rows of its disc, of its construction (C1) and of its
local tensor in its port read their cups (`Record.CupSoundAt`), where the nodes of the cups of nodes and of the placed
cups are nodes of the program and the record has no bendings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

variable {Cat K r} in
theorem bodyRowOK_mono {b b' : Body Letter (Piece P)} (hf : ∀ {Q l s}, LamInB b Q l s → LamInB b' Q l s)
    {c : CupRow} (h : BodyRowOK Cat K r b c) : BodyRowOK Cat K r b' c := by
  obtain ⟨l, X, s, h1, h2, h3, h4⟩ := h
  exact ⟨l, X, s, h1, hf h2, h3, h4⟩

variable {Cat K r} in
theorem portRowOK_prefL {t t' : Term Letter (Piece P)} (pre : List Step)
    (hf : ∀ {s a o}, AtomOff Cat r.program t s a o → AtomOff Cat r.program t' (pre ++ s) a o) {c : CupRow}
    (h : PortRowOK Cat K r t c) : PortRowOK Cat K r t' (pre ++ c.1, c.2) := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, hf h1, h2⟩

variable {Cat K r} in
theorem portRowOK_pref {t t' : Term Letter (Piece P)} (pre : List Step) (u : ℕ)
    (hf : ∀ {s a o}, AtomOff Cat r.program t s a o → AtomOff Cat r.program t' (pre ++ s) a (u + o)) {c : CupRow}
    (h : PortRowOK Cat K r t c) : PortRowOK Cat K r t' (pre ++ c.1, c.2.1, c.2.2.1, u + c.2.2.2.1, c.2.2.2.2) := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, hf h1, h2⟩

/-- The leaves of the expansion of a node standing in `D⁺` are leaves of `D⁺`. -/
theorem WrapNodeAt.leaf {i o : ℕ} {c : CExpr P.R.signature}
    (hc : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = some c)
    (hs : SitsAt Cat r.program (Record.plusD Cat K r) c o) {y : ℕ × CExpr P.R.signature}
    (hy : y ∈ leavesFrom c o) : y ∈ leavesFrom (Record.plusD Cat K r) 0 := hs.2.1 y hy

variable {Cat K r} in
/-- **The rows of a composite of two nodes** (`compParts`). -/
theorem compParts_rows {na nm : NodeParts P} {A M : List CupRow}
    (hA : ∀ t, na.port = some t → ∀ c ∈ A, PortRowOK Cat K r t c)
    (hM : ∀ b, nm.body = some b → ∀ c ∈ M, BodyRowOK Cat K r b c) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ c ∈ cupLamR A ++ cupPrefR [Step.compR] M, DiscRowOK Cat K r Δ c) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ c ∈ cupPrefR [Step.tens_l] (cupLamR A ++ cupPrefR [Step.compR] M), BodyRowOK Cat K r b c) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ c ∈ cupLamR A ++ cupPrefR [Step.compR] M, DiscRowOK Cat K r (.local (l.src (plusKinds Cat r.program))
        (some l) bm) c := by
      refine forall_append ?_ (forall_prefR fun c hc => discRowOK_body _ (fun h => .bodyL h) (hM bm hb c hc))
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact discRowOK_lam (hA l hl c0 hc0)
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd
      exact forall_prefR fun c hc => bodyRowOK_disc (hD c hc)
  · exact ⟨(fun _ h => by simp at h), (fun _ h => by simp at h)⟩

set_option maxHeartbeats 1600000 in
/-- **The rows of every node standing in `D⁺` read their cups.** -/
theorem Record.cupRows_sound
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) :
    ∀ i o, Record.CupSoundAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hch : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i] = E → WrapChild E a p →
      a < i ∧ Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
        (∀ Δ, (Record.partsAt' Cat leg cands K r a).disc = some Δ →
          ∀ c ∈ (Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o)).1, DiscRowOK Cat K r Δ c) ∧
        (∀ b, (Record.partsAt' Cat leg cands K r a).body = some b →
          ∀ c ∈ (Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o)).2.1, BodyRowOK Cat K r b c) ∧
        (∀ t, (Record.partsAt' Cat leg cands K r a).port = some t →
          ∀ c ∈ (Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o)).2.2, PortRowOK Cat K r t c) := by
    intro E a p hE h
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw (hsome E hE) h
    exact ⟨hai, by simp [Record.envParts', hai], ih a hai _ hwa⟩
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  obtain ⟨cT, hcT, hsT⟩ := hw
  have hxT := hcT
  rw [plusAt_eq _ _ _ _ _ hi] at hxT
  have hxAt : Record.xAt Cat K r i = cT := by simp [Record.xAt, hcT]
  rw [hpe, Record.cupRows, dif_pos hi]
  cases heq : r.exprs[i] with
  | cup p =>
      rw [heq] at hxT
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hxT
      subst hxT
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨fun _ _ c hc => by simp at hc, fun _ _ c hc => by simp at hc, ?_⟩
      intro t ht c hc
      simp only [Option.some.injEq] at ht
      subst ht
      simp only [List.mem_singleton] at hc
      subst hc
      have hp := hcupW i p (Or.inl (hsome _ heq))
      refine ⟨Cat.flatW (r.program.word p), AtomOff.atom, ⟨⟨rfl, rfl⟩, ?_⟩⟩
      intro g hg
      refine ⟨Cat.flatAddr r.program p, false, ?_, ?_, ⟨p, rfl⟩⟩
      · exact WrapNodeAt.leaf Cat K r hcT hsT (by simp [cupLetter, leavesFrom])
      · simp only [cupLetter, Nat.zero_add]
        rw [portWordAt_flatAddr Cat r.program hp false]
        simp [oflat]
  | juxt a b =>
      obtain ⟨hai, hea, hA1, hA2, -⟩ := hch _ a [Step.tens_l] heq .juxtL
      obtain ⟨hbi, heb, hB1, hB2, -⟩ := hch _ b [Step.tens_r] heq .juxtR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dif_pos hai, dif_pos hbi]
      refine ⟨?_, ?_, fun _ h => by cases h⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_append (forall_prefR fun c hc => discRowOK_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc))
          (forall_prefR fun c hc => discRowOK_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_append (fun c hc => bodyRowOK_mono LamInB.append_left (hA2 ba hba c hc))
          (forall_prefR fun c hc => bodyRowOK_pref _ LamInB.append_right (hB2 bb hbb c hc))
  | mtensor a b =>
      obtain ⟨hai, hea, hA1, hA2, hA3⟩ := hch _ a [Step.tens_l] heq .mtensorL
      obtain ⟨hbi, heb, hB1, hB2, hB3⟩ := hch _ b [Step.tens_r] heq .mtensorR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, heb, dif_pos hai, dif_pos hbi]
      refine ⟨?_, ?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        exact forall_append (forall_prefR fun c hc => discRowOK_pref _ (fun h => .body (.disc h)) (hA1 da hda c hc))
          (forall_prefR fun c hc => discRowOK_pref _ (fun h => .body (.discR (.disc h))) (hB1 db hdb c hc))
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        exact forall_append (fun c hc => bodyRowOK_mono LamInB.append_left (hA2 ba hba c hc))
          (forall_prefR fun c hc => bodyRowOK_pref _ LamInB.append_right (hB2 bb hbb c hc))
      · intro t ht
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := ht
        simp only [Record.portLeaves, hea, hpa, Option.map_some, Option.getD_some]
        refine forall_append (forall_prefR fun c hc => portRowOK_prefL _ (fun h => .tensL h) (hA3 pa hpa c hc)) ?_
        intro c hc
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc1
        exact portRowOK_pref [Step.tens_r] _ (fun h => .tensR h) (hB3 pb hpb c0 hc0)
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | apply m a =>
      obtain ⟨hai, hea, -, -, hA3⟩ := hch _ a [Step.compL] heq .applyL
      obtain ⟨hmi, hem, -, hM2, -⟩ := hch _ m [Step.compR] heq .applyR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, compParts, hea, hem, dif_pos hai, dif_pos hmi]
      generalize hpa : (Record.partsAt' Cat leg cands K r a).port = opa at hA3
      generalize hbm : (Record.partsAt' Cat leg cands K r m).body = obm at hM2
      rcases opa with _ | l <;> rcases obm with _ | bm
      all_goals try exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      dsimp only
      split_ifs
      · refine ⟨?_, ?_, fun _ h => by cases h⟩
        · intro Δ hΔ
          simp only [discParts, Option.some.injEq] at hΔ
          subst hΔ
          refine forall_append ?_ (forall_prefR fun c hc => discRowOK_body _ (fun h => .bodyL h) (hM2 bm rfl c hc))
          intro c hc
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
          exact discRowOK_lam (hA3 l rfl c0 hc0)
        · intro bd hbd
          simp only [discParts, Option.some.injEq] at hbd
          subst hbd
          refine forall_prefR fun c hc => bodyRowOK_disc ?_
          refine forall_append ?_ (forall_prefR fun c hc => discRowOK_body _ (fun h => .bodyL h) (hM2 bm rfl c hc))
            c hc
          intro c hc
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
          exact discRowOK_lam (hA3 l rfl c0 hc0)
      · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | scalar cc a =>
      obtain ⟨hai, hea, hA1, hA2, hA3⟩ := hch _ a [] heq .scalar
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai]
      exact ⟨hA1, hA2, hA3⟩
  | close a n p =>
      obtain ⟨hai, hea, hA1, -, -⟩ := hch _ a [Step.compL] heq .close
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      refine ⟨?_, ?_, fun _ h => by cases h⟩
      · intro Δ hΔ
        simp only [discParts, Option.some.injEq] at hΔ
        subst hΔ
        exact forall_prefR fun c hc => discRowOK_pref _ (fun h => .pairing h) (hA1 da rfl c hc)
      · intro bd hbd
        simp only [discParts, Option.some.injEq] at hbd
        subst hbd
        exact forall_prefR fun c hc => bodyRowOK_disc (forall_prefR (fun c hc => discRowOK_pref _
          (fun h => .pairing h) (hA1 da rfl c hc)) c hc)
  | mcomp a b =>
      obtain ⟨hai, hea, hA1, -, hA3⟩ := hch _ a [Step.compL] heq .mcompL
      obtain ⟨hbi, heb, -, hB2, -⟩ := hch _ b [Step.compR] heq .mcompR
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts, hea, heb, dif_pos hai, dif_pos hbi]
      have hC := compParts_rows (Cat := Cat) (K := K) (r := r) (na := Record.partsAt' Cat leg cands K r a)
        (nm := Record.partsAt' Cat leg cands K r b) hA3 hB2
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      generalize (Record.partsAt' Cat leg cands K r b).port = opb
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
      all_goals try exact ⟨hC.1, hC.2, fun _ h => by simp [compParts] at h; split at h <;> simp_all⟩
      by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program da T
      · rw [if_pos hc, if_pos hc]
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_, fun _ h => by simp [discParts] at h⟩
        · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hA1 _ rfl
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd
          exact forall_prefR fun c hc => bodyRowOK_disc (hA1 _ rfl c hc)
      · rw [if_neg hc, if_neg hc]
        exact ⟨hC.1, hC.2, fun _ h => by simp [compParts] at h; split at h <;> simp_all⟩
  | placeCup p a n =>
      obtain ⟨hai, hea, hA1, -, -⟩ := hch _ a [Step.compL] heq .placeCup
      rw [heq] at hxT
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hxT
      obtain ⟨x, -, la, hla, c0, hc0, rfl⟩ := hxT
      have hsplit : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c0 := by
        rw [hla]; exact hc0
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai, hsplit]
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      generalize hpa : (Record.partsAt' Cat leg cands K r a).port = opa
      refine ⟨?_, ?_, ?_⟩
      · rcases oda with _ | da
        · simp
        intro Δ hΔ
        simp only [Option.map_some, Option.some.injEq] at hΔ
        subst hΔ
        intro c hc
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
        obtain ⟨l, X, s', h1, h2, h3, h4⟩ := hA1 da rfl c1 hc1
        exact ⟨l, X, s', h1, LamIn.insertCups _ _ _ h2, h3, h4⟩
      · rcases oda with _ | da
        · simp
        intro bd hbd
        simp only [Option.map_some, Option.some.injEq] at hbd
        subst hbd
        refine forall_prefR fun c hc => bodyRowOK_disc ?_
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
        obtain ⟨l, X, s', h1, h2, h3, h4⟩ := hA1 da rfl c1 hc1
        exact ⟨l, X, s', h1, LamIn.insertCups _ _ _ h2, h3, h4⟩
      · rcases opa with _ | t
        · simp
        cases t with
        | ident w =>
            intro t' ht'
            simp only [Option.bind_some, portCup, Option.some.injEq] at ht'
            subst ht'
            intro c hc
            simp only [List.mem_singleton] at hc
            subst hc
            have hp := hcupW i p (Or.inr ⟨a, n, hsome _ heq⟩)
            refine ⟨Cat.flatW (r.program.word p), by simpa using AtomOff.tensR (AtomOff.tensL AtomOff.atom),
              ⟨rfl, rfl⟩, ?_⟩
            intro g hg
            refine ⟨Cat.flatAddr r.program p, false, ?_, ?_, ⟨p, rfl⟩⟩
            · refine WrapNodeAt.leaf Cat K r hcT hsT ?_
              simp only [cupLetter, Record.childOff, hxAt]
              exact leaf_of_compressedSub _ [Step.compR, Step.tens_r, Step.tens_l] o _ rfl
                (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            · simp only [cupLetter, Nat.zero_add]
              rw [portWordAt_flatAddr Cat r.program hp false]
              simp [oflat]
        | _ => simp [portCup]
  | rotate a k =>
      obtain ⟨hai, hea, hA1, -, -⟩ := hch _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotate
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, hea, dif_pos hai]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      generalize hda : (Record.partsAt' Cat leg cands K r a).disc = oda at hA1
      rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      have hD : ∀ c' ∈ cupPrefR (rotatePath c.1.length) (Record.cupRows Cat K r leg cands a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
          DiscRowOK Cat K r (.pairing (wrapItems Cat r.program da c.1) [] (WordNode.dualWord (discLetters Cat r.program c.1))
            (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
            ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
              WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩) c' :=
        forall_prefR fun c' hc' => discRowOK_pref _ (fun h => by
          simpa [rotatePath] using LamIn.pairing (LamIn.into_wrapItems Cat r.program c.1 h)) (hA1 da rfl c' hc')
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_, fun _ h => by simp [discParts] at h⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd
        exact forall_prefR fun c' hc' => bodyRowOK_disc (hD c' hc')
  | rotMap tR tL j k =>
      obtain ⟨hji, hej, hJ1, -, -⟩ := hch _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] heq .rotMap
      rw [nodePartsWith_rotMap]
      simp only [rotMapDisc', hej, dif_pos hji]
      generalize hdj : (Record.partsAt' Cat leg cands K r j).disc = odj at hJ1
      rcases odj with _ | dJ
      · simp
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
      · simp
      rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
        rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
      any_goals (simp; done)
      rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> dsimp only
      · simp
      have hD := forall_prefR (pre := rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
        (p := DiscRowOK Cat K r (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ))
        (fun c hc => discRowOK_pref _ (fun h => LamIn.into_rotDisc' oR oL ss cJ.1 cJ.2 h) (hJ1 dJ rfl c hc))
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_, fun _ h => by simp [discParts] at h⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd
        exact forall_prefR fun c hc => bodyRowOK_disc (hD c hc)
  | _ => simp

end SymPlGH.Paper.Section14Composite
