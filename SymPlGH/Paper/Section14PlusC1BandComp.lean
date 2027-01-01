module

public import SymPlGH.Paper.Section14PlusC1BandSound

/-!
# Every cup of a bend or of a wrap by one band has a row (Lemma 14.36)

`Record.bandRows_complete`: at every node, every cup of a bend or of a wrap by one band of its disc with seams and of
its construction (C1) (`BCup`, `BCupB`) has a row of `Record.bandRows` at its path, where the record has no bendings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Ins

variable {A : Type} (K : Kinds Letter A)

/-- **The cups after the cups of the blocks are placed have rows**: the new bends and the moved old cups. -/
theorem bandInsR_complete : ∀ (d : Disc Letter A) (n : ℕ) (Xs : List Word) (kf : ℕ → ℕ × ℕ) (cs : List CupRow),
    (∀ P S, BCup d P S → ∃ c ∈ cs, c.1 = P) →
    ∀ Q S, BCup (d.insertCups K n Xs) Q S → ∃ c ∈ bandInsR K d n Xs kf cs, c.1 = Q
  | d, n, [], kf, cs, h => by simpa [Disc.insertCups, bandInsR] using h
  | d, n, X :: Xs, kf, cs, h => by
      refine bandInsR_complete (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1)) _ ?_
      intro P S hP
      rcases BCup.of_insertCup d n X hP with ⟨rfl, -⟩ | ⟨P0, hP0, rfl⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := h P0 _ hP0
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩

end Ins

theorem exists_prefR {pre : List Step} {cs : List CupRow} {Q : List Step} (h : ∃ c ∈ cs, c.1 = Q) :
    ∃ c ∈ cupPrefR pre cs, c.1 = pre ++ Q := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩

theorem exists_append_left {cs ds : List CupRow} {Q : List Step} (h : ∃ c ∈ cs, c.1 = Q) :
    ∃ c ∈ cs ++ ds, c.1 = Q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, List.mem_append_left _ hc, h⟩

theorem exists_append_right {cs ds : List CupRow} {Q : List Step} (h : ∃ c ∈ ds, c.1 = Q) :
    ∃ c ∈ cs ++ ds, c.1 = Q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, List.mem_append_right _ hc, h⟩

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **Every cup of a bend or of a wrap by one band of the node `i` has a row**, in its disc and its construction
(C1). -/
def Record.BandCompAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
    ∀ Q S, BCup Δ Q S → ∃ c ∈ (Record.bandRows Cat K r leg cands i o).1, c.1 = Q) ∧
  (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
    ∀ Q S, BCupB b Q S → ∃ c ∈ (Record.bandRows Cat K r leg cands i o).2, c.1 = Q)

/-- The rows of a disc as rows of its construction (C1) with the one disc. -/
theorem bandComp_disc_body {Δ : Disc Letter (Piece P)} {cs : List CupRow}
    (h : ∀ Q S, BCup Δ Q S → ∃ c ∈ cs, c.1 = Q) :
    ∀ Q S, BCupB (.disc Δ .nil) Q S → ∃ c ∈ cupPrefR [Step.tens_l] cs, c.1 = Q := by
  intro Q S hb
  rcases hb with ⟨hd⟩ | ⟨hb⟩
  · exact exists_prefR (h _ _ hd)
  · cases hb

variable {Cat r} in
theorem compParts_bandComp {na nm : NodeParts P} {M : List CupRow}
    (hM : ∀ b, nm.body = some b → ∀ Q S, BCupB b Q S → ∃ c ∈ M, c.1 = Q) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ Q S, BCup Δ Q S → ∃ c ∈ cupPrefR [Step.compR] M, c.1 = Q) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ Q S, BCupB b Q S → ∃ c ∈ cupPrefR [Step.tens_l] (cupPrefR [Step.compR] M), c.1 = Q) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ Q S, BCup (.local (l.src (plusKinds Cat r.program)) (some l) bm) Q S →
        ∃ c ∈ cupPrefR [Step.compR] M, c.1 = Q := by
      intro Q S h
      rcases h with _ | _ | _ | ⟨h⟩
      exact exists_prefR (hM bm hb _ _ h)
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandComp_disc_body hD
  · simp

set_option maxHeartbeats 4000000 in
/-- **Every cup of a bend or of a wrap by one band has a row**, at every node. -/
theorem Record.bandRows_complete (hshape : ExprsTgtShape r.exprs) : ∀ i o, Record.BandCompAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.BandCompAt, partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hsub : ∀ (a : ℕ) (p : List Step), a < i →
      Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
      Record.BandCompAt Cat K r leg cands a (Record.childOff Cat K r i p o) := fun a p ha =>
    ⟨by simp [Record.envParts', ha], ih a ha _⟩
  have hnone : ∀ a, ¬ a < i → Record.envParts' Cat leg cands K r i a = ⟨none, none, none⟩ := fun a ha => by
    simp [Record.envParts', ha]
  rw [Record.BandCompAt, partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dif_pos hi]
  cases heq : r.exprs[i] with
  | cup p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      have hD : ∀ Q S, BCup (Disc.bend (A := Piece P) (Cat.flatW (r.program.word p))) Q S →
          ∃ c ∈ [bandRow [] o 0], c.1 = Q := by
        intro Q S h; cases h; exact ⟨_, List.mem_singleton_self _, rfl⟩
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.some.injEq] at hb; subst hb; exact bandComp_disc_body hD
  | juxt a b =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
        have hb : b < i := by by_contra h; rw [hnone b h] at hdb; cases hdb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        rw [hea] at hda; rw [heb] at hdb
        simp only [dif_pos ha, dif_pos hb]
        intro Q S h
        rcases h with _ | _ | ⟨h⟩
        rcases h with ⟨h⟩ | ⟨h⟩
        · exact exists_append_left (exists_prefR (hA.1 da hda _ _ h))
        · rcases h with ⟨h⟩ | ⟨h⟩
          · exact exists_append_right (exists_prefR (hB.1 db hdb _ _ h))
          · cases h
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have ha : a < i := by by_contra h; rw [hnone a h] at hba; cases hba
        have hb : b < i := by by_contra h; rw [hnone b h] at hbb; cases hbb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        simp only [dif_pos ha, dif_pos hb, hba, Option.map_some, Option.getD_some]
        rw [hea] at hba; rw [heb] at hbb
        intro Q S h
        rcases BCupB.of_append h with h' | ⟨P', rfl, h'⟩
        · exact exists_append_left (hA.2 ba hba _ _ h')
        · exact exists_append_right (exists_prefR (hB.2 bb hbb _ _ h'))
  | mtensor a b =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨?_, ?_⟩
      · intro Δ hΔ
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
        have hb : b < i := by by_contra h; rw [hnone b h] at hdb; cases hdb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        rw [hea] at hda; rw [heb] at hdb
        simp only [dif_pos ha, dif_pos hb]
        intro Q S h
        rcases h with _ | _ | ⟨h⟩
        rcases h with ⟨h⟩ | ⟨h⟩
        · exact exists_append_left (exists_prefR (hA.1 da hda _ _ h))
        · rcases h with ⟨h⟩ | ⟨h⟩
          · exact exists_append_right (exists_prefR (hB.1 db hdb _ _ h))
          · cases h
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have ha : a < i := by by_contra h; rw [hnone a h] at hba; cases hba
        have hb : b < i := by by_contra h; rw [hnone b h] at hbb; cases hbb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        simp only [dif_pos ha, dif_pos hb, hba, Option.map_some, Option.getD_some]
        rw [hea] at hba; rw [heb] at hbb
        intro Q S h
        rcases BCupB.of_append h with h' | ⟨P', rfl, h'⟩
        · exact exists_append_left (hA.2 ba hba _ _ h')
        · exact exists_append_right (exists_prefR (hB.2 bb hbb _ _ h'))
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | apply m a =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      by_cases hm : m < i
      · obtain ⟨hem, hM⟩ := hsub m [Step.compR] hm
        simp only [hem, dif_pos hm]
        exact compParts_bandComp hM.2
      · simp only [hnone m hm, dif_neg hm]
        exact compParts_bandComp (fun b h => by cases h)
  | mcomp a b =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts]
      have hC : ∀ na : NodeParts P, (∀ Δ, (compParts Cat r.program na (Record.envParts' Cat leg cands K r i b)).disc =
          some Δ → ∀ Q S, BCup Δ Q S → ∃ c ∈ cupPrefR [Step.compR] (if h : b < i then
            Record.bandRows Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2, c.1 = Q) ∧
          (∀ bd, (compParts Cat r.program na (Record.envParts' Cat leg cands K r i b)).body = some bd →
            ∀ Q S, BCupB bd Q S → ∃ c ∈ cupPrefR [Step.tens_l] (cupPrefR [Step.compR] (if h : b < i then
              Record.bandRows Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2),
                c.1 = Q) := by
        intro na
        by_cases hb : b < i
        · obtain ⟨heb, hB⟩ := hsub b [Step.compR] hb
          simp only [heb, dif_pos hb]
          exact compParts_bandComp hB.2
        · simp only [hnone b hb, dif_neg hb]
          exact compParts_bandComp (fun b h => by cases h)
      generalize hda : (Record.envParts' Cat leg cands K r i a).disc = oda
      generalize (Record.envParts' Cat leg cands K r i b).port = opb
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
      all_goals try exact hC _
      have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
      obtain ⟨hea, hA⟩ := hsub a [Step.compL] ha
      rw [hea] at hda
      by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program da T
      · rw [if_pos hc, if_pos hc]
        simp only [dif_pos ha]
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hA.1 _ hda
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandComp_disc_body (hA.1 _ hda)
      · rw [if_neg hc, if_neg hc]
        exact hC _
  | scalar cc a =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      by_cases ha : a < i
      · obtain ⟨hea, hA⟩ := hsub a [] ha
        simp only [hea, dif_pos ha]; exact hA
      · simp only [hnone a ha, dif_neg ha]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | close a n p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
      generalize hda : (Record.envParts' Cat leg cands K r i a).disc = oda
      rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
      obtain ⟨hea, hA⟩ := hsub a [Step.compL] ha
      rw [hea] at hda
      simp only [dif_pos ha]
      have hD : ∀ Q S, BCup (Disc.pairing da (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
          (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
            Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) Q S →
          ∃ c ∈ cupPrefR [Step.compL] (Record.bandRows Cat K r leg cands a
            (Record.childOff Cat K r i [Step.compL] o)).1, c.1 = Q := by
        intro Q S h
        rcases h with _ | _ | _ | _ | _ | ⟨h⟩
        exact exists_prefR (hA.1 da hda _ _ h)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandComp_disc_body hD
  | placeCup p a n =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = oc
      generalize hda : (Record.envParts' Cat leg cands K r i a).disc = oda
      rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
      any_goals (simp; done)
      have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
      obtain ⟨hea, hA⟩ := hsub a [Step.compL] ha
      rw [hea] at hda
      simp only [dif_pos ha]
      have hD := bandInsR_complete (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
        (placeKf (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
          (cupBlocks Cat r.program p (Record.gapPlan Cat K r))) _ (hA.1 da hda)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · cases hΔ; exact hD
      · cases hbd; exact bandComp_disc_body hD
  | rotate a k =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize hda : (Record.envParts' Cat leg cands K r i a).disc = oda
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      rcases oda with _ | da <;> rcases oc with _ | c <;> dsimp only
      any_goals (simp; done)
      have ha : a < i := by by_contra h; rw [hnone a h] at hda; cases hda
      obtain ⟨hea, hA⟩ := hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] ha
      rw [hea] at hda
      simp only [dif_pos ha]
      have hD : ∀ Q S, BCup (Disc.pairing (wrapItems Cat r.program da c.1) []
          (WordNode.dualWord (discLetters Cat r.program c.1))
          (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
          ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
            WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩) Q S →
          ∃ c' ∈ cupPrefR (rotatePath c.1.length) (Record.bandRows Cat K r leg cands a
              (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 ++
            (List.range c.1.length).map (fun t => bandRow (rotatePath t ++ [Step.compL, Step.tens_r]) (o + 2 * t) 0),
            c'.1 = Q := by
        intro Q S h
        rcases h with _ | _ | _ | _ | _ | ⟨h⟩
        rcases BCup.from_wrapItems c.1 h with ⟨t, ht, rfl, -⟩ | ⟨Q', rfl, h'⟩
        · exact exists_append_right ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, by simp [bandRow, rotatePath]⟩
        · obtain ⟨c0, hc0, hq⟩ := hA.1 da hda _ _ h'
          exact exists_append_left ⟨_, List.mem_map.mpr ⟨c0, hc0, rfl⟩, by simp [rotatePath, hq]⟩
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact bandComp_disc_body hD
  | rotMap tR tL j k =>
      rw [nodePartsWith_rotMap]
      simp only [rotMapDisc']
      generalize hdj : (Record.envParts' Cat leg cands K r i j).disc = odj
      rcases odj with _ | dJ
      · simp
      have hj : j < i := by by_contra h; rw [hnone j h] at hdj; cases hdj
      obtain ⟨hej, hJ⟩ := hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] hj
      rw [hej] at hdj
      simp only [dif_pos hj]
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
      have hD : ∀ Q S, BCup (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) Q S →
          ∃ c ∈ cupPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
            (Record.bandRows Cat K r leg cands j
              (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1, c.1 = Q := by
        intro Q S h
        obtain ⟨Q', rfl, h'⟩ := BCup.from_rotDisc' h
        exact exists_prefR (hJ.1 dJ hdj _ _ h')
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd; exact bandComp_disc_body hD
  | detached t w =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · rename_i m hm
        split
        · rename_i Δ hΔ
          have hn := BCup.detachedDisc_none leg i m t (Record.gapPlan Cat K r) hΔ
          refine ⟨fun Δ' hΔ' => ?_, fun bd hbd => ?_⟩
          · simp only [discParts, Option.some.injEq] at hΔ'; subst hΔ'
            exact fun Q S h => absurd h (hn Q S)
          · simp only [discParts, Option.some.injEq] at hbd; subst hbd
            intro Q S h
            rcases h with ⟨h⟩ | ⟨h⟩
            · exact absurd h (hn _ _)
            · cases h
        · simp
      · simp
  | fixed t sr tg =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro Q S h
          rcases h with _ | _ | _ | ⟨h⟩
          rcases h with _ | _ | ⟨h⟩
          cases h
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          intro Q S h
          rcases h with ⟨h⟩ | ⟨h⟩
          · rcases h with _ | _ | _ | ⟨h⟩
            rcases h with _ | _ | ⟨h⟩
            cases h
          · cases h
      · simp
  | fixedMap t sr tg =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro Q S h
          rcases h with _ | _ | _ | ⟨h⟩
          rcases h with _ | _ | ⟨h⟩
          cases h
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          intro Q S h
          rcases h with ⟨h⟩ | ⟨h⟩
          · rcases h with _ | _ | _ | ⟨h⟩
            rcases h with _ | _ | ⟨h⟩
            cases h
          · cases h
      · simp
  | ident p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      refine ⟨fun Δ hΔ => by simp [nodeParts] at hΔ, fun bd hbd => ?_⟩
      simp only [nodeParts, Option.some.injEq] at hbd; subst hbd
      intro Q S h
      rcases h with _ | _ | ⟨h⟩
      cases h
  | _ =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp [nodeParts]

end SymPlGH.Paper.Section14Composite
