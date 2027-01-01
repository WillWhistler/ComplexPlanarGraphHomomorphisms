module

public import SymPlGH.Paper.Section14PlusC1CapRows
public import SymPlGH.Paper.Section14PlusC1CapShape
public import SymPlGH.Paper.Section14PlusC1BandComp

/-!
# Every part of a pairing has a row (Lemma 14.36)

`Record.capRows_complete`: at every node, every part of a pairing of its disc with seams and of its construction (C1)
(`PCap`, `PCapB`) has a row of `Record.capRows` at its path, where the record has no bendings. The parts of the pairings
of the discs of the nodes come from the discs inside (juxtapositions, wraps by the duals of items, inclusions, cups of
the blocks placed) or are the own part of a closing, of a rotation or of the map of a rotated form; the discs of the
local tensors, of the bends and of the detached trees have none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A : Type}

theorem PCapB.of_append : ∀ {ba bb : Body W A} {P : List Step} {pp : A},
    PCapB (ba.append bb) P pp → PCapB ba P pp ∨ ∃ P', P = tensRs ba.items.length ++ P' ∧ PCapB bb P' pp
  | .nil, _, P, _, h => Or.inr ⟨P, by simp [Body.items, tensRs], by simpa [Body.append] using h⟩
  | .disc d r, bb, _, _, h => by
      simp only [Body.append] at h
      cases h with
      | disc hd => exact Or.inl (.disc hd)
      | discR hr =>
          rcases PCapB.of_append hr with h | ⟨P', rfl, h⟩
          · exact Or.inl (.discR h)
          · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩
  | .leg w r, bb, _, _, h => by
      simp only [Body.append] at h
      cases h with
      | legR hr =>
          rcases PCapB.of_append hr with h | ⟨P', rfl, h⟩
          · exact Or.inl (.legR h)
          · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩

/-- **The parts of the pairings of a wrap** are those of the disc inside. -/
theorem PCap.of_wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {Q : List Step} {pp : A}
    (h : PCap (.wrap p Y chi d) Q pp) :
    ∃ Q', Q = [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Q' ∧ PCap d Q' pp := by
  cases h with
  | wrap h => exact ⟨_, rfl, h⟩

/-- **A layer**: a construction (C1) with a local tensor over one disc has the parts of the pairings of that disc
only. -/
theorem PCap.from_layer {U : List W} {lam : Term W A} {Δ : Disc W A} {Q : List Step} {pp : A}
    (h : PCap (.local U (some lam) (.disc Δ .nil)) Q pp) : ∃ Q', Q = [Step.compR, Step.tens_l] ++ Q' ∧ PCap Δ Q' pp := by
  cases h with
  | bodyL hb =>
      cases hb with
      | disc hd => exact ⟨_, rfl, hd⟩
      | discR hb => cases hb

/-- A construction (C1) with a local tensor over legs only has no part of a pairing. -/
theorem PCap.not_local_legs {U V : List W} {lam : Term W A} {Q : List Step} {pp : A} :
    ¬ PCap (.local U (some lam) (.leg V .nil)) Q pp := by
  intro h
  cases h with
  | bodyL hb =>
      cases hb with
      | legR hb => cases hb

/-- A bend has no part of a pairing. -/
theorem PCap.not_bend {X : List W} {Q : List Step} {pp : A} : ¬ PCap (.bend X) Q pp := by
  intro h; cases h

/-- The parts of the pairings of a construction (C1) with one disc are those of the disc. -/
theorem PCapB.of_one {Δ : Disc W A} {Q : List Step} {pp : A} (h : PCapB (.disc Δ .nil) Q pp) :
    ∃ Q', Q = Step.tens_l :: Q' ∧ PCap Δ Q' pp := by
  cases h with
  | disc hd => exact ⟨_, rfl, hd⟩
  | discR hb => cases hb

end Generic

/-! ## Rows of lists of rows -/

theorem capEx_prefR {pre : List Step} {cs : List CapRow} {Q : List Step} (h : ∃ c ∈ cs, c.1 = Q) :
    ∃ c ∈ capPrefR pre cs, c.1 = pre ++ Q := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩

theorem capEx_append_left {cs ds : List CapRow} {Q : List Step} (h : ∃ c ∈ cs, c.1 = Q) :
    ∃ c ∈ cs ++ ds, c.1 = Q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, List.mem_append_left _ hc, h⟩

theorem capEx_append_right {cs ds : List CapRow} {Q : List Step} (h : ∃ c ∈ ds, c.1 = Q) :
    ∃ c ∈ cs ++ ds, c.1 = Q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, List.mem_append_right _ hc, h⟩

section Ins

variable {A : Type} (K : Kinds Letter A)

/-- **The parts of the pairings after the cups of the blocks are placed have rows**: the moved old parts. -/
theorem capInsR_complete : ∀ (d : Disc Letter A) (n : ℕ) (Xs : List Word) (cs : List CapRow),
    (∀ P pp, PCap d P pp → ∃ c ∈ cs, c.1 = P) →
    ∀ Q pp, PCap (d.insertCups K n Xs) Q pp → ∃ c ∈ capInsR K d n Xs cs, c.1 = Q
  | d, n, [], cs, h => by simpa [Disc.insertCups, capInsR, insTChain] using h
  | d, n, X :: Xs, cs, h => by
      have ih := capInsR_complete (d.insertCup K n X) (n + X.length) Xs
        (cs.map fun c => (Disc.insT K d n X c.1, c.2)) (by
          intro P pp hP
          obtain ⟨P0, hP0, rfl⟩ := PCap.of_insertCup d n X hP
          obtain ⟨c, hc, rfl⟩ := h P0 _ hP0
          exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩)
      intro Q pp hQ
      obtain ⟨c, hc, hcq⟩ := ih Q pp (by simpa [Disc.insertCups] using hQ)
      refine ⟨c, ?_, hcq⟩
      simpa [capInsR, insTChain, List.map_map, Function.comp_def] using hc

end Ins

section Shape

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The wraps by the duals of items -/

theorem PCap.from_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P},
    PCap (wrapItems Cat ws Δ items) Q pp → ∃ Q', Q = p36WrapSteps items.length ++ Q' ∧ PCap Δ Q' pp
  | [], _, Q, _, h => ⟨Q, by simp [p36WrapSteps], by simpa [wrapItems] using h⟩
  | it :: rest, Δ, Q, pp, h => by
      simp only [wrapItems] at h
      obtain ⟨Q₁, rfl, h₁⟩ := PCap.from_wrapItems rest h
      obtain ⟨Q₂, rfl, h₂⟩ := PCap.of_wrap h₁
      refine ⟨_, ?_, h₂⟩
      simp only [List.length_cons, p36WrapSteps, List.cons_append, List.nil_append]
      exact p36WrapSteps_comm' _ _

/-! ## The disc of the map of a rotated form with the seams -/

theorem PCap.from_inclR {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap (inclR oR oL Δ) Q pp) : ∃ Q', Q = inclPre oR ++ Q' ∧ PCap Δ Q' pp := by
  cases oR with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact PCap.from_layer h

theorem PCap.from_inclL {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap (inclL Cat oR oL Δ) Q pp) : ∃ Q', Q = inclPre oL ++ Q' ∧ PCap Δ Q' pp := by
  cases oL with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact PCap.from_layer h

theorem PCap.from_adjL {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap (adjL Cat oR oL Δ) Q pp) : ∃ Q', Q = inclPre oL ++ Q' ∧ PCap Δ Q' pp := by
  cases oL with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact PCap.from_layer h

theorem PCap.from_adjR {oR oL : Option (RotSide P)} {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap (adjR Cat oR oL Δ) Q pp) : ∃ Q', Q = inclPre oR ++ Q' ∧ PCap Δ Q' pp := by
  cases oR with
  | none => exact ⟨Q, rfl, h⟩
  | some sp => exact PCap.from_layer h

theorem PCap.from_seamDisc {oR oL : Option (RotSide P)} {sp : Option (RotSide P) × Option (RotSide P)}
    {Δ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P} (h : PCap (seamDisc Cat oR oL sp Δ) Q pp) :
    ∃ Q', Q = seamPre sp ++ Q' ∧ PCap Δ Q' pp := by
  simp only [seamDisc] at h
  obtain ⟨Q₁, rfl, hA⟩ := PCap.from_adjL h
  obtain ⟨Q₂, rfl, hB⟩ := PCap.from_inclL hA
  have hC : ∃ Q', Q₂ = inclPre sp.1 ++ Q' ∧ PCap (seamInclR Cat oL sp.1 Δ) Q' pp := by
    rcases sp with ⟨s1, s2⟩
    cases s1 with
    | none => exact ⟨Q₂, rfl, hB⟩
    | some _ => exact PCap.from_layer hB
  obtain ⟨Q₃, rfl, hC⟩ := hC
  have hD : ∃ Q', Q₃ = inclPre sp.1 ++ Q' ∧ PCap Δ Q' pp := by
    rcases sp with ⟨s1, s2⟩
    cases s1 with
    | none => exact ⟨Q₃, rfl, hC⟩
    | some _ => exact PCap.from_layer hC
  obtain ⟨Q₄, rfl, hD⟩ := hD
  exact ⟨Q₄, by simp [seamPre], hD⟩

theorem PCap.from_rotWraps' {oR oL : Option (RotSide P)} :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (ps : List (ℕ × Bool)) {Δ : Disc Letter (Piece P)}
      {Q : List Step} {pp : Piece P}, PCap (rotWraps' Cat ws oR oL ss ps Δ) Q pp →
      ∃ Q', Q = seamInnerSteps ss ps.length ++ Q' ∧ PCap Δ Q' pp
  | _, [], _, Q, _, h => ⟨Q, by simp [seamInnerSteps], by simpa [rotWraps'] using h⟩
  | _, [q], _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      obtain ⟨Q', rfl, h'⟩ := PCap.of_wrap h
      exact ⟨_, by simp [seamInnerSteps], h'⟩
  | ss, q :: q' :: rest, _, _, _, h => by
      simp only [rotWraps', rotWrap] at h
      obtain ⟨Q', rfl, h'⟩ := PCap.of_wrap h
      obtain ⟨Q₁, rfl, hA⟩ := PCap.from_seamDisc h'
      obtain ⟨Q₂, rfl, hB⟩ := PCap.from_rotWraps' ss.tail (q' :: rest) hA
      exact ⟨Q₂, by simp [seamInnerSteps], hB⟩

/-- **Every part of a pairing of the disc of the map of a rotated form with the seams** is its own part, at
`pairPartSteps`, or one of the disc of the map of the form, at `rotInnerPath`. -/
theorem PCap.from_rotDisc' {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {c₁ c₂ : List Item} {dJ : Disc Letter (Piece P)} {Q : List Step} {pp : Piece P}
    (h : PCap (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) Q pp) :
    Q = pairPartSteps ∨ ∃ Q', Q = rotInnerPath oR oL ss (rotPorts Cat ws c₁).length ++ Q' ∧ PCap dJ Q' pp := by
  simp only [rotDisc'] at h
  cases h with
  | pair => exact Or.inl rfl
  | pairing h =>
      obtain ⟨Q₁, rfl, hA⟩ := PCap.from_inclR h
      obtain ⟨Q₂, rfl, hB⟩ := PCap.from_inclL hA
      obtain ⟨Q₃, rfl, hC⟩ := PCap.from_rotWraps' ss _ hB
      obtain ⟨Q₄, rfl, hD⟩ := PCap.from_adjL hC
      obtain ⟨Q₅, rfl, hE⟩ := PCap.from_adjR hD
      exact Or.inr ⟨Q₅, by simp [rotInnerPath], hE⟩

/-! ## The disc of a detached tree -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem PCap.crossWraps_none (s : Bool) : ∀ (rs : List (ℕ × Bool)) {D : Disc Letter (Piece P)},
    (∀ Q pp, ¬ PCap D Q pp) → ∀ Q pp, ¬ PCap (crossWraps Cat ws s rs D) Q pp
  | [], _, h => by simpa [crossWraps] using h
  | r :: rs, D, h => by
      intro Q pp hb
      have e : crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) :=
        rfl
      rw [e, crossWrap] at hb
      obtain ⟨Q', -, hb⟩ := PCap.of_wrap hb
      exact PCap.crossWraps_none s rs h _ _ hb

theorem PCap.detRead_none (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)),
    detRead Cat ws leg i s k d p j G = some D → ∀ Q pp, ¬ PCap D Q pp
  | 0, p, j, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨x, _, rfl⟩ := hD
      intro Q pp hb
      simp only [readDisc0] at hb
      exact PCap.not_local_legs hb
  | d + 1, p, j, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, _, D', hD', rfl⟩ := hD
      exact PCap.crossWraps_none s _ (PCap.detRead_none i s k d _ _ _ D' hD')

mutual
theorem PCap.detTree_none (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detTree Cat ws leg i s t j G = some dc → ∀ Q pp, ¬ PCap dc.1 Q pp
  | .equality cs, j, G, dc, h => by
      simp only [detTree] at h
      exact PCap.detForest_none i s cs j G dc h
  | .crossing _ p inv c, j, G, dc, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc', h', rfl⟩ := h
      exact PCap.crossWraps_none s _ (PCap.detTree_none i s c j _ dc' h')
  | .readout _ k p d, j, G, dc, h => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, h', rfl⟩ := h
      exact PCap.detRead_none leg i s k d p j G D h'
  | .corner _, j, G, dc, h => by simp [detTree] at h

theorem PCap.detForest_none (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j : ℕ) (G : List ℕ)
    (dc : Disc Letter (Piece P) × ℕ), detForest Cat ws leg i s ts j G = some dc → ∀ Q pp, ¬ PCap dc.1 Q pp
  | .nil, j, G, dc, h => by simp [detForest] at h
  | .cons t .nil, j, G, dc, h => by
      simp only [detForest] at h
      exact PCap.detTree_none i s t j G dc h
  | .cons t (.cons t' ts), j, G, dc, h => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, _, tj, htj, rj, hrj, rfl⟩ := h
      have hR := PCap.detForest_none i s (.cons t' ts) _ G rj hrj
      have hT := PCap.detTree_none i s t (j + 1) _ tj htj
      intro Q pp hb
      simp only [eqDisc] at hb
      cases hb with
      | bodyL hb =>
          cases hb with
          | disc hd => exact hR _ _ hd
          | discR hb =>
              cases hb with
              | disc hd => exact hT _ _ hd
              | discR hb => cases hb
end

/-- **The disc of a detached tree has no part of a pairing.** -/
theorem PCap.detachedDisc_none (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) {Δ : Disc Letter (Piece P)}
    (hΔ : detachedDisc Cat ws leg i m t G = some Δ) : ∀ Q pp, ¬ PCap Δ Q pp := by
  unfold detachedDisc at hΔ
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, _, one, _, dt, hdt, two, _, rfl⟩ := hΔ
  intro Q pp hb
  obtain ⟨Q', -, hb'⟩ := PCap.from_layer hb
  exact PCap.detTree_none leg i (Cat.side m) t 2 G dt hdt _ _ hb'

end Shape

/-! ## The rows of the nodes -/

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- Every part of a pairing of the node `i` has a row, in its disc and its construction (C1). -/
def Record.CapCompAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
    ∀ Q pp, PCap Δ Q pp → ∃ c ∈ (Record.capRows Cat K r leg cands i o).1, c.1 = Q) ∧
  (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
    ∀ Q pp, PCapB b Q pp → ∃ c ∈ (Record.capRows Cat K r leg cands i o).2, c.1 = Q)

/-- The rows of a disc as rows of its construction (C1) with the one disc. -/
theorem capComp_disc_body {Δ : Disc Letter (Piece P)} {cs : List CapRow}
    (h : ∀ Q pp, PCap Δ Q pp → ∃ c ∈ cs, c.1 = Q) :
    ∀ Q pp, PCapB (.disc Δ .nil) Q pp → ∃ c ∈ capPrefR [Step.tens_l] cs, c.1 = Q := by
  intro Q pp hb
  obtain ⟨Q', rfl, hd⟩ := PCapB.of_one hb
  exact capEx_prefR (h _ _ hd)

variable {Cat r} in
theorem compParts_capComp {na nm : NodeParts P} {M : List CapRow}
    (hM : ∀ b, nm.body = some b → ∀ Q pp, PCapB b Q pp → ∃ c ∈ M, c.1 = Q) :
    (∀ Δ, (compParts Cat r.program na nm).disc = some Δ →
      ∀ Q pp, PCap Δ Q pp → ∃ c ∈ capPrefR [Step.compR] M, c.1 = Q) ∧
    (∀ b, (compParts Cat r.program na nm).body = some b →
      ∀ Q pp, PCapB b Q pp → ∃ c ∈ capPrefR [Step.tens_l] (capPrefR [Step.compR] M), c.1 = Q) := by
  unfold compParts
  rcases hl : na.port with _ | l <;> rcases hb : nm.body with _ | bm
  any_goals (simp; done)
  dsimp only
  split_ifs
  · have hD : ∀ Q pp, PCap (.local (l.src (plusKinds Cat r.program)) (some l) bm) Q pp →
        ∃ c ∈ capPrefR [Step.compR] M, c.1 = Q := by
      intro Q pp h
      cases h with
      | bodyL h => exact capEx_prefR (hM bm hb _ _ h)
    refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
    · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
    · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capComp_disc_body hD
  · simp

set_option maxHeartbeats 4000000 in
/-- **Every part of a pairing has a row**, at every node. -/
theorem Record.capRows_complete (hshape : ExprsTgtShape r.exprs) : ∀ i o, Record.CapCompAt Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.CapCompAt, partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsome : ∀ E, r.exprs[i] = E → r.exprs[i]? = some E := fun E h => by rw [List.getElem?_eq_getElem hi, h]
  have hsub : ∀ (a : ℕ) (p : List Step), a < i →
      Record.envParts' Cat leg cands K r i a = Record.partsAt' Cat leg cands K r a ∧
      Record.CapCompAt Cat K r leg cands a (Record.childOff Cat K r i p o) := fun a p ha =>
    ⟨by simp [Record.envParts', ha], ih a ha _⟩
  have hnone : ∀ a, ¬ a < i → Record.envParts' Cat leg cands K r i a = ⟨none, none, none⟩ := fun a ha => by
    simp [Record.envParts', ha]
  rw [Record.CapCompAt, partsAt'_eq_env Cat leg cands K r i hi, Record.capRows, dif_pos hi]
  cases heq : r.exprs[i] with
  | cup p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ
        exact fun Q pp h => absurd h PCap.not_bend
      · simp only [Option.some.injEq] at hb; subst hb
        intro Q pp h
        obtain ⟨Q', -, h⟩ := PCapB.of_one h
        exact absurd h PCap.not_bend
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
        intro Q pp h
        cases h with
        | body h =>
            cases h with
            | disc h => exact capEx_append_left (capEx_prefR (hA.1 da hda _ _ h))
            | discR h =>
                cases h with
                | disc h => exact capEx_append_right (capEx_prefR (hB.1 db hdb _ _ h))
                | discR h => cases h
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have ha : a < i := by by_contra h; rw [hnone a h] at hba; cases hba
        have hb : b < i := by by_contra h; rw [hnone b h] at hbb; cases hbb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        simp only [dif_pos ha, dif_pos hb, hba, Option.map_some, Option.getD_some]
        rw [hea] at hba; rw [heb] at hbb
        intro Q pp h
        rcases PCapB.of_append h with h' | ⟨P', rfl, h'⟩
        · exact capEx_append_left (hA.2 ba hba _ _ h')
        · exact capEx_append_right (capEx_prefR (hB.2 bb hbb _ _ h'))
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
        intro Q pp h
        cases h with
        | body h =>
            cases h with
            | disc h => exact capEx_append_left (capEx_prefR (hA.1 da hda _ _ h))
            | discR h =>
                cases h with
                | disc h => exact capEx_append_right (capEx_prefR (hB.1 db hdb _ _ h))
                | discR h => cases h
      · intro bd hbd
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have ha : a < i := by by_contra h; rw [hnone a h] at hba; cases hba
        have hb : b < i := by by_contra h; rw [hnone b h] at hbb; cases hbb
        obtain ⟨hea, hA⟩ := hsub a [Step.tens_l] ha
        obtain ⟨heb, hB⟩ := hsub b [Step.tens_r] hb
        simp only [dif_pos ha, dif_pos hb, hba, Option.map_some, Option.getD_some]
        rw [hea] at hba; rw [heb] at hbb
        intro Q pp h
        rcases PCapB.of_append h with h' | ⟨P', rfl, h'⟩
        · exact capEx_append_left (hA.2 ba hba _ _ h')
        · exact capEx_append_right (capEx_prefR (hB.2 bb hbb _ _ h'))
  | bend a k => exact absurd (List.mem_of_getElem? (hsome _ heq)) (hshape.noBend a k)
  | apply m a =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      by_cases hm : m < i
      · obtain ⟨hem, hM⟩ := hsub m [Step.compR] hm
        simp only [hem, dif_pos hm]
        exact compParts_capComp hM.2
      · simp only [hnone m hm, dif_neg hm]
        exact compParts_capComp (fun b h => by cases h)
  | mcomp a b =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts, regroupParts]
      have hC : ∀ na : NodeParts P, (∀ Δ, (compParts Cat r.program na (Record.envParts' Cat leg cands K r i b)).disc =
          some Δ → ∀ Q pp, PCap Δ Q pp → ∃ c ∈ capPrefR [Step.compR] (if h : b < i then
            Record.capRows Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2, c.1 = Q) ∧
          (∀ bd, (compParts Cat r.program na (Record.envParts' Cat leg cands K r i b)).body = some bd →
            ∀ Q pp, PCapB bd Q pp → ∃ c ∈ capPrefR [Step.tens_l] (capPrefR [Step.compR] (if h : b < i then
              Record.capRows Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2),
                c.1 = Q) := by
        intro na
        by_cases hb : b < i
        · obtain ⟨heb, hB⟩ := hsub b [Step.compR] hb
          simp only [heb, dif_pos hb]
          exact compParts_capComp hB.2
        · simp only [hnone b hb, dif_neg hb]
          exact compParts_capComp (fun b h => by cases h)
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
        · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capComp_disc_body (hA.1 _ hda)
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
      have hD : ∀ Q pp, PCap (Disc.pairing da (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
          (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
            Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) Q pp →
          ∃ c ∈ capPrefR [Step.compL] (Record.capRows Cat K r leg cands a
            (Record.childOff Cat K r i [Step.compL] o)).1 ++
              [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o, none)],
            c.1 = Q := by
        intro Q pp h
        cases h with
        | pair => exact capEx_append_right ⟨_, List.mem_singleton_self _, rfl⟩
        | pairing h => exact capEx_append_left (capEx_prefR (hA.1 da hda _ _ h))
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capComp_disc_body hD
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
      have hD := capInsR_complete (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) _ (hA.1 da hda)
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · cases hΔ; exact hD
      · cases hbd; exact capComp_disc_body hD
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
      have hD : ∀ Q pp, PCap (Disc.pairing (wrapItems Cat r.program da c.1) []
          (WordNode.dualWord (discLetters Cat r.program c.1))
          (discLetters Cat r.program c.2 ++ discLetters Cat r.program c.1)
          ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program (discLetters Cat r.program c.1)),
            WordNode.dualWord (discLetters Cat r.program c.1) ++ discLetters Cat r.program c.1, []⟩) Q pp →
          ∃ c' ∈ capPrefR (rotatePath c.1.length) (Record.capRows Cat K r leg cands a
              (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 ++
            [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o,
              some (Cat.ports r.program c.1))],
            c'.1 = Q := by
        intro Q pp h
        cases h with
        | pair => exact capEx_append_right ⟨_, List.mem_singleton_self _, rfl⟩
        | pairing h =>
            obtain ⟨Q', rfl, h'⟩ := PCap.from_wrapItems c.1 h
            obtain ⟨c0, hc0, hq⟩ := hA.1 da hda _ _ h'
            exact capEx_append_left ⟨_, List.mem_map.mpr ⟨c0, hc0, rfl⟩, by simp [rotatePath, hq]⟩
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [discParts, Option.some.injEq] at hbd; subst hbd; exact capComp_disc_body hD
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
      have hD : ∀ Q pp, PCap (rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ) Q pp →
          ∃ c ∈ capPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
            (Record.capRows Cat K r leg cands j
              (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 ++
            [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o,
              some (Cat.ports r.program cJ.1))], c.1 = Q := by
        intro Q pp h
        rcases PCap.from_rotDisc' h with rfl | ⟨Q', rfl, h'⟩
        · exact capEx_append_right ⟨_, List.mem_singleton_self _, rfl⟩
        · exact capEx_append_left (capEx_prefR (hJ.1 dJ hdj _ _ h'))
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.map_some, discParts, Option.some.injEq] at hΔ; subst hΔ; exact hD
      · simp only [Option.map_some, discParts, Option.some.injEq] at hbd; subst hbd; exact capComp_disc_body hD
  | detached t w =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · rename_i m hm
        split
        · rename_i Δ hΔ
          have hn := PCap.detachedDisc_none leg i m t (Record.gapPlan Cat K r) hΔ
          refine ⟨fun Δ' hΔ' => ?_, fun bd hbd => ?_⟩
          · simp only [discParts, Option.some.injEq] at hΔ'; subst hΔ'
            exact fun Q pp h => absurd h (hn Q pp)
          · simp only [discParts, Option.some.injEq] at hbd; subst hbd
            intro Q pp h
            obtain ⟨Q', -, h⟩ := PCapB.of_one h
            exact absurd h (hn _ _)
        · simp
      · simp
  | fixed t sr tg =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          exact fun Q pp h => absurd h PCap.not_local_legs
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          intro Q pp h
          obtain ⟨Q', -, h⟩ := PCapB.of_one h
          exact absurd h PCap.not_local_legs
      · simp
  | fixedMap t sr tg =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          exact fun Q pp h => absurd h PCap.not_local_legs
        · simp only [localParts, Option.some.injEq] at hbd; subst hbd
          intro Q pp h
          obtain ⟨Q', -, h⟩ := PCapB.of_one h
          exact absurd h PCap.not_local_legs
      · simp
  | ident p =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      refine ⟨fun Δ hΔ => by simp [nodeParts] at hΔ, fun bd hbd => ?_⟩
      simp only [nodeParts, Option.some.injEq] at hbd; subst hbd
      intro Q pp h
      cases h with
      | legR h => cases h
  | _ =>
      rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp [nodeParts]

end SymPlGH.Paper.Section14Composite
