module

public import SymPlGH.Paper.Section14PlusC1CupSoundNodes

/-!
# Every cup of a local tensor in a port has a row (Lemma 14.36)

`Record.cupRows_complete`: for every node, every cup of a string standing in a local tensor `Λ'` of the family of its
disc (with seams) has a row of the disc at its path, with the number of its steps inside `Λ'` and its first leaf in the
written-out `Λ'`; likewise for its construction (C1) and its local tensor in its port. The local tensors of the fixed
nodes, of the inclusions and adjoints of the maps of rotated forms and of the detached trees have no cups of strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Ins

variable {W A : Type} {K : Kinds W A}

/-- **Every path into a local tensor after the cups of the blocks are placed is a moved one.** -/
theorem LamIn.of_insertCups : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) {Q : List Step} {l : Term W A}
    {s : List Step}, LamIn (d.insertCups K n Xs) Q l s → ∃ Q₀, LamIn d Q₀ l s ∧ Q = insTChain K d n Xs Q₀
  | _, _, [], Q, _, _, h => ⟨Q, h, rfl⟩
  | d, n, X :: Xs, _, _, _, h => by
      obtain ⟨Q₁, h₁, rfl⟩ := LamIn.of_insertCups (d.insertCup K n X) (n + X.length) Xs h
      obtain ⟨Q₀, h₀, rfl⟩ := LamIn.of_insertCup d n X h₁
      exact ⟨Q₀, h₀, rfl⟩

end Ins

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- A cup of a string in a local tensor `Λ'` has a row at its path. -/
def DiscRowHas (cs : List CupRow) (Q s : List Step) (o : ℕ) : Prop :=
  ∃ c ∈ cs, c.1 = Q ∧ c.2.1 = s.length ∧ c.2.2.2.1 = o

/-- **Every cup of a string in the local tensors of the parts `np` has a row in `rows`.** -/
def CompFor (np : NodeParts P) (rows : List CupRow × List CupRow × List CupRow) : Prop :=
  (∀ Δ, np.disc = some Δ → ∀ Q l s X o', LamIn Δ Q l s →
      AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' → DiscRowHas rows.1 Q s o') ∧
    (∀ b, np.body = some b → ∀ Q l s X o', LamInB b Q l s →
      AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' → DiscRowHas rows.2.1 Q s o') ∧
    (∀ t, np.port = some t → ∀ s X o', AtomOff Cat r.program t s ((plusKinds Cat r.program).cup X) o' →
      ∃ c ∈ rows.2.2, c.1 = s ∧ c.2.2.2.1 = o')

/-- **Every cup of a string in the local tensors of the family of the node `i` has a row.** -/
def Record.CupCompAt (i o : ℕ) : Prop :=
  CompFor Cat r (Record.partsAt' Cat leg cands K r i) (Record.cupRows Cat K r leg cands i o)

variable {Cat r} in
theorem compFor_none (rows : List CupRow × List CupRow × List CupRow) : CompFor Cat r ⟨none, none, none⟩ rows :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

variable {Cat r}

/-- No cup of a string is a local tensor. -/
theorem cup_not_local (X : Word) : ¬ ((plusKinds Cat r.program).cup X).kind = .local := by
  simp [plusKinds]

theorem atomOff_cup_not_local {l : Term Letter (Piece P)} (hl : PartsLocal l) {s : List Step} {X : Word} {o : ℕ}
    (h : AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o) : False :=
  cup_not_local (r := r) X (hl _ (Term.mem_parts_of_sub h.sub))

theorem AtomOff.atom_inv {b a : Piece P} {s : List Step} {o : ℕ} (h : AtomOff Cat r.program (.atom b) s a o) :
    s = [] ∧ o = 0 := by
  cases h; exact ⟨rfl, rfl⟩

theorem c1CompParts_port (na nm : NodeParts P) : (compParts Cat r.program na nm).port = none := by
  unfold compParts
  split
  · split <;> rfl
  · rfl

theorem discRowHas_pref {cs : List CupRow} {Q s : List Step} {o : ℕ} (pre : List Step)
    (h : DiscRowHas cs Q s o) : DiscRowHas (cupPrefR pre cs) (pre ++ Q) s o := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  exact ⟨(pre ++ c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩, by rw [h1], h2, h3⟩

theorem discRowHas_append_left {cs : List CupRow} {Q s : List Step} {o : ℕ} (ds : List CupRow)
    (h : DiscRowHas cs Q s o) : DiscRowHas (cs ++ ds) Q s o := by
  obtain ⟨c, hc, h1⟩ := h
  exact ⟨c, List.mem_append_left _ hc, h1⟩

theorem discRowHas_append_right {ds : List CupRow} {Q s : List Step} {o : ℕ} (cs : List CupRow)
    (h : DiscRowHas ds Q s o) : DiscRowHas (cs ++ ds) Q s o := by
  obtain ⟨c, hc, h1⟩ := h
  exact ⟨c, List.mem_append_right _ hc, h1⟩

/-- The side pieces of a map of a rotated form are local tensors. -/
theorem sideLoc_rotSidePieces {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i ji ja : ℕ} {Yf uS uT : Word}
    {o : Option (RotSide P)} (h : rotSidePieces Cat r.program leg K i ji ja Yf uS uT = some o) : SideLoc o := by
  intro sp hsp
  subst hsp
  unfold rotSidePieces at h
  split at h
  · simp at h
  · split at h
    · split_ifs at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, -, y, -, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · simp at h
  · simp at h

/-- The seams of a map of a rotated form are local tensors. -/
theorem sideLoc_seamsOf {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ} {oR oL : Option (RotSide P)}
    {D : List (ℕ × Bool)} : ∀ {m k : ℕ} {ss : List (Option (RotSide P) × Option (RotSide P))},
    seamsOf Cat r.program leg cands i oR oL D m k = some ss → ∀ x ∈ ss, SideLoc x.1 ∧ SideLoc x.2
  | _, 0, ss, h, x, hx => by simp only [seamsOf, Option.some.injEq] at h; subst h; cases hx
  | m, k + 1, ss, h, x, hx => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, ss', hss', rfl⟩ := h
      have hs : ∀ {ji ja : ℕ} {o : Option (RotSide P)} {so : Option (RotSide P)},
          seamSide Cat r.program leg cands i ji ja m D o = some so → SideLoc so := by
        intro ji ja o so hso sp hsp
        subst hsp
        cases o with
        | none => simp [seamSide] at hso
        | some sp0 =>
            simp only [seamSide, Option.map_eq_some_iff, Option.some.injEq] at hso
            obtain ⟨sp1, h1, rfl⟩ := hso
            simp only [seamAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
            obtain ⟨c, -, a, -, e, -, rfl⟩ := h1
            exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hs hR, hs hL⟩
      · exact sideLoc_seamsOf hss' x hx

variable (Cat r) in
/-- **The cups of a composite of two nodes** (`compParts`) have rows. -/
theorem compParts_has {na nm : NodeParts P} {A M : List CupRow}
    (hA : ∀ t, na.port = some t → ∀ s X o', AtomOff Cat r.program t s ((plusKinds Cat r.program).cup X) o' →
      ∃ c ∈ A, c.1 = s ∧ c.2.2.2.1 = o')
    (hM : ∀ b, nm.body = some b → ∀ Q l s X o', LamInB b Q l s →
      AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' → DiscRowHas M Q s o') :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ → ∀ Q l s X o', LamIn Δ Q l s →
      AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' →
      DiscRowHas (cupLamR A ++ cupPrefR [Step.compR] M) Q s o') ∧
    (∀ b, (compParts Cat r.program na nm).body = some b → ∀ Q l s X o', LamInB b Q l s →
      AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' →
      DiscRowHas (cupPrefR [Step.tens_l] (cupLamR A ++ cupPrefR [Step.compR] M)) Q s o') := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ Q l' s X o', LamIn (.local (l.src (plusKinds Cat r.program)) (some l) bm) Q l' s →
        AtomOff Cat r.program l' s ((plusKinds Cat r.program).cup X) o' →
        DiscRowHas (cupLamR A ++ cupPrefR [Step.compR] M) Q s o' := by
      intro Q l' s X o' hQ ha
      rcases hQ with _ | _ | ⟨hb'⟩
      · obtain ⟨c, hc, h1, h2⟩ := hA l hl s X o' ha
        refine discRowHas_append_left _ ⟨(Step.compL :: c.1, c.1.length, c.2.2), List.mem_map.mpr ⟨c, hc, rfl⟩,
          by rw [h1], by rw [h1], h2⟩
      · exact discRowHas_append_right _ (discRowHas_pref _ (hM bm hb _ _ _ X o' hb' ha))
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd
      intro Q l' s X o' hQ ha
      rcases hQ with ⟨hd⟩ | ⟨hb'⟩
      · exact discRowHas_pref _ (hD _ _ _ X o' hd ha)
      · cases hb'
  · simp

set_option maxHeartbeats 1600000 in
/-- **Every cup of a string in a local tensor of the family of every node has a row.** -/
theorem Record.cupRows_complete (hshape : ExprsTgtShape r.exprs) : ∀ i o, Record.CupCompAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · unfold Record.CupCompAt
    rw [partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact compFor_none _
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hC : ∀ (a : ℕ) (p : List Step), CompFor Cat r (Record.envParts' Cat leg cands K r i a)
      (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [], [])) := by
    intro a p
    by_cases hai : a < i
    · simp only [Record.envParts', if_pos hai, dif_pos hai]; exact ih a hai _
    · simp only [Record.envParts', if_neg hai, dif_neg hai]; exact compFor_none _
  have hpe := partsAt'_eq_env Cat leg cands K r i hi
  unfold Record.CupCompAt
  rw [hpe, Record.cupRows, dif_pos hi]
  simp only [Record.portLeaves]
  generalize Record.envParts' Cat leg cands K r i = env at hC
  cases heq : r.exprs[i] with
  | fixed t sg g =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · rename_i x _
        have hl : PartsLocal (.atom (localPiece x (Cat.flatW (legWord r.program sg)) (Cat.flatW (legWord r.program g)))) :=
          fun a ha => by simp [Term.parts] at ha; subst ha; rfl
        refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          rcases hQ with _ | _ | ⟨hb⟩
          · exact (atomOff_cup_not_local hl ha).elim
          · rcases hb with _ | _ | ⟨hb⟩; cases hb
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          rcases hQ with ⟨hd⟩ | ⟨hb⟩
          · rcases hd with _ | _ | ⟨hb⟩
            · exact (atomOff_cup_not_local hl ha).elim
            · rcases hb with _ | _ | ⟨hb⟩; cases hb
          · cases hb
        · simp only [localParts, Option.some.injEq] at ht; subst ht
          exact (atomOff_cup_not_local hl ha).elim
      · exact compFor_none _
  | fixedMap t sg g =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · rename_i x _
        have hl : PartsLocal (.atom (localPiece x (Cat.flatW (legWord r.program sg)) (Cat.flatW (legWord r.program g)))) :=
          fun a ha => by simp [Term.parts] at ha; subst ha; rfl
        refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          rcases hQ with _ | _ | ⟨hb⟩
          · exact (atomOff_cup_not_local hl ha).elim
          · rcases hb with _ | _ | ⟨hb⟩; cases hb
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          rcases hQ with ⟨hd⟩ | ⟨hb⟩
          · rcases hd with _ | _ | ⟨hb⟩
            · exact (atomOff_cup_not_local hl ha).elim
            · rcases hb with _ | _ | ⟨hb⟩; cases hb
          · cases hb
        · simp only [localParts, Option.some.injEq] at ht; subst ht
          exact (atomOff_cup_not_local hl ha).elim
      · exact compFor_none _
  | cup p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; nomatch hQ
      · simp only [Option.some.injEq] at hbd; subst hbd
        rcases hQ with ⟨hd⟩ | ⟨hb⟩
        · nomatch hd
        · nomatch hb
      · simp only [Option.some.injEq] at ht; subst ht
        obtain ⟨rfl, rfl⟩ := ha.atom_inv
        exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  | ident p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨(fun Δ hΔ => by cases hΔ), fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
      · simp only [Option.some.injEq] at hbd; subst hbd
        rcases hQ with _ | _ | ⟨hb⟩; nomatch hb
      · simp only [Option.some.injEq] at ht; subst ht; nomatch ha
  | juxt a b =>
      obtain ⟨hA1, hA2, -⟩ := hC a [Step.tens_l]
      obtain ⟨hB1, hB2, -⟩ := hC b [Step.tens_r]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by cases h⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        rcases hQ with _ | ⟨hb⟩
        rcases hb with ⟨hd⟩ | ⟨hb⟩
        · exact discRowHas_append_left _ (discRowHas_pref [Step.tens_l] (hA1 da hda _ _ _ X o' hd ha))
        · rcases hb with ⟨hd⟩ | ⟨hb⟩
          · exact discRowHas_append_right _ (discRowHas_pref [Step.tens_r, Step.tens_l] (hB1 db hdb _ _ _ X o' hd ha))
          · cases hb
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        rcases LamInB.of_append hQ with hQ' | ⟨Q', rfl, hQ'⟩
        · exact discRowHas_append_left _ (hA2 ba hba _ _ _ X o' hQ' ha)
        · exact discRowHas_append_right _ (discRowHas_pref _ (hB2 bb hbb _ _ _ X o' hQ' ha))
  | mtensor a b =>
      obtain ⟨hA1, hA2, hA3⟩ := hC a [Step.tens_l]
      obtain ⟨hB1, hB2, hB3⟩ := hC b [Step.tens_r]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        rcases hQ with _ | ⟨hb⟩
        rcases hb with ⟨hd⟩ | ⟨hb⟩
        · exact discRowHas_append_left _ (discRowHas_pref [Step.tens_l] (hA1 da hda _ _ _ X o' hd ha))
        · rcases hb with ⟨hd⟩ | ⟨hb⟩
          · exact discRowHas_append_right _ (discRowHas_pref [Step.tens_r, Step.tens_l] (hB1 db hdb _ _ _ X o' hd ha))
          · cases hb
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        simp only [hba, Option.map_some, Option.getD_some]
        rcases LamInB.of_append hQ with hQ' | ⟨Q', rfl, hQ'⟩
        · exact discRowHas_append_left _ (hA2 ba hba _ _ _ X o' hQ' ha)
        · exact discRowHas_append_right _ (discRowHas_pref _ (hB2 bb hbb _ _ _ X o' hQ' ha))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := ht
        simp only [Record.portLeaves, hpa, Option.map_some, Option.getD_some]
        cases ha with
        | tensL h =>
            obtain ⟨c, hc, h1, h2⟩ := hA3 pa hpa _ X _ h
            exact ⟨(Step.tens_l :: c.1, c.2), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩),
              by rw [h1], h2⟩
        | tensR h =>
            obtain ⟨c, hc, h1, h2⟩ := hB3 pb hpb _ X _ h
            exact ⟨(Step.tens_r :: c.1, c.2.1, c.2.2.1, leafCount (flatten Cat r.program pa) + c.2.2.2.1, c.2.2.2.2),
              List.mem_append_right _ (List.mem_map.mpr ⟨(Step.tens_r :: c.1, c.2), List.mem_map.mpr ⟨c, hc, rfl⟩,
                rfl⟩), by rw [h1], by rw [h2]⟩
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | placeCup p a n =>
      obtain ⟨hA1, -, hA3⟩ := hC a [Step.compL]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = oc
      rcases oc with _ | c
      · exact compFor_none _
      dsimp only
      generalize hda : (env a).disc = oda at hA1
      generalize hpa : (env a).port = opa at hA3
      refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun t ht s X o' ha => ?_⟩
      · rcases oda with _ | da
        · cases hΔ
        simp only [Option.map_some, Option.some.injEq] at hΔ; subst hΔ
        obtain ⟨Q₀, hQ₀, rfl⟩ := LamIn.of_insertCups _ _ _ hQ
        obtain ⟨c0, hc0, h1, h2, h3⟩ := hA1 da rfl _ _ _ X o' hQ₀ ha
        exact ⟨(insTChain (plusKinds Cat r.program) da _ _ c0.1, c0.2), List.mem_map.mpr ⟨c0, hc0, rfl⟩,
          by rw [h1], h2, h3⟩
      · rcases oda with _ | da
        · cases hbd
        simp only [Option.map_some, Option.some.injEq] at hbd; subst hbd
        rcases hQ with ⟨hd⟩ | ⟨hb⟩
        · obtain ⟨Q₀, hQ₀, rfl⟩ := LamIn.of_insertCups _ _ _ hd
          obtain ⟨c0, hc0, h1, h2, h3⟩ := hA1 da rfl _ _ _ X o' hQ₀ ha
          exact discRowHas_pref [Step.tens_l] ⟨(insTChain (plusKinds Cat r.program) da _ _ c0.1, c0.2),
            List.mem_map.mpr ⟨c0, hc0, rfl⟩, by rw [h1], h2, h3⟩
        · cases hb
      · rcases opa with _ | t0
        · cases ht
        cases t0 with
        | ident w =>
            simp only [Option.bind_some, portCup, Option.some.injEq] at ht
            subst ht
            rcases ha with _ | _ | _ | ⟨h⟩ | ⟨h⟩
            · nomatch h
            · rcases h with _ | _ | _ | ⟨h⟩ | ⟨h⟩
              · obtain ⟨rfl, rfl⟩ := h.atom_inv
                exact ⟨_, List.mem_singleton_self _, rfl, by simp⟩
              · nomatch h
        | _ => simp [portCup] at ht
  | apply m a =>
      obtain ⟨-, -, hA3⟩ := hC a [Step.compL]
      obtain ⟨-, hM2, -⟩ := hC m [Step.compR]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      have h := compParts_has Cat r hA3 hM2
      exact ⟨h.1, h.2, fun t ht => by rw [c1CompParts_port] at ht; cases ht⟩
  | mcomp a b =>
      obtain ⟨hA1, -, hA3⟩ := hC a [Step.compL]
      obtain ⟨-, hB2, -⟩ := hC b [Step.compR]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts]
      have hc := compParts_has Cat r hA3 hB2
      generalize hda : (env a).disc = oda at hA1
      generalize (env b).port = opb
      generalize (r.exprLegs K b).map Prod.snd = oT
      rcases oda with _ | da <;> rcases opb with _ | t <;> rcases oT with _ | T <;> dsimp only
      all_goals try exact ⟨hc.1, hc.2, fun t ht => by rw [c1CompParts_port] at ht; cases ht⟩
      by_cases hcd : t.atoms = 0 ∧ GapsOK Cat r.program da T
      · rw [if_pos hcd, if_pos hcd]
        refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by
          simp [discParts] at h⟩
        · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hA1 _ rfl _ _ _ X o' hQ ha
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd
          rcases hQ with ⟨hd⟩ | ⟨hb⟩
          · exact discRowHas_pref _ (hA1 _ rfl _ _ _ X o' hd ha)
          · cases hb
      · rw [if_neg hcd, if_neg hcd]
        exact ⟨hc.1, hc.2, fun t ht => by rw [c1CompParts_port] at ht; cases ht⟩
  | scalar cc a =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      exact hC a []
  | rotate a k =>
      obtain ⟨hA1, -, -⟩ := hC a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = oc
      generalize hda : (env a).disc = oda at hA1
      rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
      any_goals exact compFor_none _
      have hD : ∀ Q l s X o', LamIn (.pairing (wrapItems Cat r.program da c.1) [] (WordNode.dualWord (discLetters Cat r.program c.1))
            (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
            ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
              WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩) Q l s →
          AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' →
          DiscRowHas (cupPrefR (rotatePath c.1.length) (if h : a < i then Record.cupRows Cat K r leg cands a
            (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) else ([], [], [])).1) Q s o' := by
        intro Q l s X o' hQ ha
        rcases hQ with _ | _ | _ | _ | ⟨hQ⟩
        obtain ⟨Q₀, rfl, hQ₀⟩ := LamIn.from_wrapItems Cat r.program c.1 hQ
        have := discRowHas_pref (rotatePath c.1.length) (hA1 da rfl _ _ _ X o' hQ₀ ha)
        simpa [rotatePath] using this
      refine ⟨fun Δ hΔ => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by simp [discParts] at h⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd
        rcases hQ with ⟨hd⟩ | ⟨hb⟩
        · exact discRowHas_pref _ (hD _ _ _ X o' hd ha)
        · cases hb
  | close a n p =>
      obtain ⟨hA1, -, -⟩ := hC a [Step.compL]
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = ocd
      generalize hda : (env a).disc = oda at hA1
      rcases ocd with _ | cd <;> rcases oda with _ | da <;> dsimp only
      any_goals exact compFor_none _
      refine ⟨fun Δ hΔ Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by simp [discParts] at h⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ
        rcases hQ with _ | _ | _ | _ | ⟨hQ⟩
        exact discRowHas_pref [Step.compL] (hA1 da rfl _ _ _ X o' hQ ha)
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd
        rcases hQ with ⟨hd⟩ | ⟨hb⟩
        · rcases hd with _ | _ | _ | _ | ⟨hQ⟩
          exact discRowHas_pref _ (discRowHas_pref [Step.compL] (hA1 da rfl _ _ _ X o' hQ ha))
        · cases hb
  | detached t w =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · rename_i m _
        split
        · rename_i Δ hΔ
          have hl := dLoc_detachedDisc leg i m t _ hΔ
          refine ⟨fun Δ' hΔ' Q l s X o' hQ ha => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by
            simp [discParts] at h⟩
          · simp only [discParts, Option.some.injEq] at hΔ'; subst hΔ'
            exact (atomOff_cup_not_local (hl _ _ _ hQ) ha).elim
          · simp only [discParts, Option.some.injEq] at hbd; subst hbd
            rcases hQ with ⟨hd⟩ | ⟨hb⟩
            · exact (atomOff_cup_not_local (hl _ _ _ hd) ha).elim
            · cases hb
        · exact compFor_none _
      · exact compFor_none _
  | rotMap tR tL j k =>
      obtain ⟨hJ1, -, -⟩ := hC j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
      rw [nodePartsWith_rotMap]
      simp only [rotMapDisc']
      generalize hdj : (env j).disc = odj at hJ1
      rcases odj with _ | dJ
      · exact compFor_none _
      rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
        rcases r.exprLegs K j with _ | lJ <;> dsimp only
      any_goals exact compFor_none _
      rcases splitItems r.program k lJ.2 with _ | cJ <;>
        rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
        rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
        rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
        dsimp only
      any_goals exact compFor_none _
      by_cases hall : cJ.1.all (itemIsNode r.program) = true
      swap
      · simp only [hall, Bool.false_eq_true, if_false]
        exact compFor_none _
      simp only [hall, if_true]
      rcases hoR : rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
        rcases hoL : rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
      any_goals exact compFor_none _
      rcases hss : seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> dsimp only
      · exact compFor_none _
      have hD : ∀ Q l s X o', LamIn (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) Q l s →
          AtomOff Cat r.program l s ((plusKinds Cat r.program).cup X) o' →
          DiscRowHas (cupPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
            (if h : j < i then Record.cupRows Cat K r leg cands j
              (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
              else ([], [], [])).1) Q s o' := by
        intro Q l s X o' hQ ha
        rcases LamIn.from_rotDisc' (sideLoc_rotSidePieces K hoR) (sideLoc_rotSidePieces K hoL)
          (sideLoc_seamsOf cands hss) hQ with hl | ⟨Q', rfl, hQ'⟩
        · exact (atomOff_cup_not_local hl ha).elim
        · exact discRowHas_pref _ (hJ1 dJ rfl _ _ _ X o' hQ' ha)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd Q l s X o' hQ ha => ?_, fun _ h => by simp [discParts] at h⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd
        rcases hQ with ⟨hd⟩ | ⟨hb⟩
        · exact discRowHas_pref _ (hD _ _ _ X o' hd ha)
        · cases hb
  | _ =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      exact compFor_none _

end SymPlGH.Paper.Section14Composite
