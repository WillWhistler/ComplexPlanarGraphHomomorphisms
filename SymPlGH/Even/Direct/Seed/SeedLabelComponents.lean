module

public import SymPlGH.Even.Direct.Seed.SeedOwnerLabels
public import SymPlGH.Even.Direct.NodeStartLeaving
public import SymPlGH.Even.Direct.WrittenCorners

/-!
# The labels of the owner seed are passage components

Lemma 14.23 (a strand runs through the gates and starts once) and Lemma 14.34.

In the owner seed two letters carry one label only when they are one letter, or the two letters of one place of a strip
of a tail (`SeedPlan.ownerState_sameLabel`), which the strip joins (`SeedPlan.ownerState_stripPasses`). The seed turns
no letter, so a letter leaves its node only at the `false` end of its ribbon (`SeedPlan.ownerState_portLabels_dir`);
the ribbon of the input of a strip has two ends, at the strip and at a junction of the tail, and its `false` end is the
strip, which starts no strand. So the input of a strip carries no node start
(`SeedPlan.ownerState_stripInput_notStart`), and the labels of the owner seed are passage components
(`SeedPlan.ownerState_labelComponents`, the invariant I2 at the seed).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The nodes of the tails -/

section Tails

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The strip on the stem of every dart after the first is a node of its tail. -/
theorem tailNodes_strip (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ), ∀ e ∈ rest,
    stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e) ∈ tailNodes T E s nm g d rest
  | _, _, [] => fun _ he => absurd he List.not_mem_nil
  | g, d, e :: rest => fun e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · simp [tailNodes]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (tailNodes_strip s _ e rest e' he'))

/-- The input of the strip on the stem of every dart after the first is sent by a junction of its tail. -/
theorem tailNodes_junction (s : Bool) : ∀ (g d : ℕ) (rest : List ℕ), ∀ e ∈ rest,
    ∃ g' d', junctionNode (E.jn s g') (nm 0 d') (nm 1 d') (nm 2 e) ∈ tailNodes T E s nm g d rest
  | _, _, [] => fun _ he => absurd he List.not_mem_nil
  | g, d, e :: rest => fun e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨g, d, by simp [tailNodes]⟩
      · obtain ⟨g', d', h⟩ := tailNodes_junction s _ e rest e' he'
        exact ⟨g', d', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

end Tails

/-! ## The labels of the owner seed -/

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field) (S : SeedPlan)

/-- **The nodes of a tail of the seed are nodes of the owner seed**: a coupon node as it is, an owner with its ports. -/
theorem SeedPlan.ownerState_node_of_tail {v : SeedVertex} (hv : v ∈ S.verts) {w : MacroVertex}
    (hw : w ∈ tailNodes T E v.shore seedName (gradeOf E.N (v.rest.length + 1)) v.first v.rest) :
    ∃ w' ∈ (S.ownerState T E seedName).1.2.2, w'.2 = w.2 ∧ ∀ l, w.1 = .inl l → w' = w := by
  have hn : w ∈ S.nodes T E seedName := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, ?_⟩)
    simp only [gadgetNodes, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  refine ⟨ownerAt (seedProgram T E).length E.fixedWords.length k (S.nodes T E seedName)[k], ?_, rfl, fun l hl => ?_⟩
  · rw [S.ownerState_nodes T E seedName]
    exact List.mem_mapIdx.mpr ⟨k, hk, rfl⟩
  · generalize (S.nodes T E seedName)[k] = u at hl ⊢
    obtain ⟨u₁, ports⟩ := u
    simp only at hl
    subst hl
    rfl

/-- **A letter of the owner seed leaves its node only at the `false` end of its ribbon**: the seed turns no letter. -/
theorem SeedPlan.ownerState_portLabels_dir (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {q : ℕ × Bool} (hq : q.1 ∈ (S.ownerState T E seedName).1.ribbonNames) :
    ∀ z ∈ SymPlGH.Record.Direct.portLabels (S.ownerState T E seedName) q, z.2.2 = !q.2 := by
  intro z hz
  unfold SymPlGH.Record.Direct.portLabels at hz
  rw [S.ownerState_replay_ribbon T E inj darts states hq] at hz
  obtain ⟨e, b⟩ := q
  cases b <;> simp [dualLabels, LabelSeg.dual] at hz <;> obtain ⟨j, -, rfl⟩ := hz <;> rfl

/-- **Two letters of the owner seed carry one label** only when they are one letter, or the two letters of one place
of a strip of a tail. -/
theorem SeedPlan.ownerState_sameLabel (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    {x y : ℕ × ℕ} (hx : x ∈ drawingStarts (S.ownerState T E seedName))
    (hy : y ∈ drawingStarts (S.ownerState T E seedName))
    (h : positionLabel (S.ownerState T E seedName) x = positionLabel (S.ownerState T E seedName) y) :
    x = y ∨ ∃ v ∈ S.verts, ∃ d ∈ v.rest, x.2 = y.2 ∧
      ((x.1 = seedName 2 d ∧ y.1 = seedName 0 d) ∨ (x.1 = seedName 0 d ∧ y.1 = seedName 2 d)) := by
  rw [S.ownerState_positionLabel T E inj darts states x hx, S.ownerState_positionLabel T E inj darts states y hy,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hs, h2⟩ := h
  rcases S.stripSource_cases seedName x.1 with hx' | ⟨v, hv, d, hd, hx1, hx'⟩ <;>
    rcases S.stripSource_cases seedName y.1 with hy' | ⟨v', hv', d', hd', hy1, hy'⟩
  · left
    exact Prod.ext (by rw [← hx', ← hy', hs]) h2
  · right
    rw [hx', hy'] at hs
    exact ⟨v', hv', d', hd', h2, Or.inl ⟨hs, hy1⟩⟩
  · right
    rw [hx', hy'] at hs
    exact ⟨v, hv, d, hd, h2, Or.inr ⟨hx1, hs.symm⟩⟩
  · left
    rw [hx', hy'] at hs
    have hdd := (inj 2 d 2 d' (by omega) (by omega) hs).2
    subst hdd
    exact Prod.ext (by rw [hx1, hy1]) h2

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The strip of a tail joins the two letters of each of its places.** -/
theorem SeedPlan.ownerState_stripPasses {v : SeedVertex} (hv : v ∈ S.verts) {d : ℕ} (hd : d ∈ v.rest) {k : ℕ}
    (hk : k < (macroWord (S.ownerState T E seedName).1 (seedName 2 d)).length) :
    ∃ w ∈ (S.ownerState T E seedName).1.2.2,
      PassesAt T listOne tsrc (S.ownerState T E seedName) w (seedName 2 d, k) (seedName 0 d, k) := by
  obtain ⟨w', hw', -, hst⟩ := S.ownerState_node_of_tail T E hv
    (tailNodes_strip T E seedName v.shore _ v.first v.rest d hd)
  rw [hst _ rfl] at hw'
  exact ⟨_, hw', Or.inr ⟨seedName 2 d, seedName 0 d, k, Or.inl ⟨v.shore, seedName 3 d, seedName 4 d, rfl⟩,
    rfl, rfl, hk⟩⟩

/-- **The input of a strip of a tail carries no node start** (for Lemma 14.13): its ribbon leaves
only at its `false` end,
which is the strip. -/
theorem SeedPlan.ownerState_stripInput_notStart (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    (wf : (S.ownerState T E seedName).1.WellFormed) {v : SeedVertex} (hv : v ∈ S.verts) {d : ℕ} (hd : d ∈ v.rest)
    (k : ℕ) : (seedName 2 d, k) ∉ nodeStartPlaces T listOne tsrc (S.ownerState T E seedName) := by
  intro h
  rw [nodeStartPlaces_eq] at h
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp h
  have hlen : ∀ q ∈ w.2, (portPlaces (S.ownerState T E seedName) q).length =
      (SymPlGH.Record.Direct.portLabels (S.ownerState T E seedName) q).length := fun q hq => by
    rw [S.ownerState_portLabels_length T E inj darts states (wf.ports w hw q hq)]
    unfold portPlaces
    split_ifs <;> simp
  obtain ⟨q, hq, i, z, h₁, h₂, hz⟩ := mem_nodeStartsAt_leaving T listOne tsrc hlen hx
  have hq1 : q.1 = seedName 2 d := (mem_portPlaces (List.mem_of_getElem? h₁)).1.symm
  have hq2 : q.2 = false := by
    have := S.ownerState_portLabels_dir T E inj darts states (wf.ports w hw q hq) z (List.mem_of_getElem? h₂)
    rw [hz] at this
    cases hb : q.2
    · rfl
    · rw [hb] at this
      exact absurd this (by decide)
  have hport : (seedName 2 d, false) ∈ w.2 := by
    have := hq
    rwa [show q = (seedName 2 d, false) from Prod.ext hq1 hq2] at this
  -- the strip and the junction of the tail at `d`
  obtain ⟨st, hst, -, hst'⟩ := S.ownerState_node_of_tail T E hv
    (tailNodes_strip T E seedName v.shore _ v.first v.rest d hd)
  rw [hst' _ rfl] at hst
  obtain ⟨g', d', hjn⟩ := tailNodes_junction T E seedName v.shore _ v.first v.rest d hd
  obtain ⟨jn, hjn', hjp, -⟩ := S.ownerState_node_of_tail T E hv hjn
  by_cases hws : w = stripNode (T.strip v.shore) (seedName 3 d) (seedName 2 d) (seedName 0 d) (seedName 4 d)
  · subst hws
    cases hsh : v.shore <;> simp [nodeStartsAt, stripNode, hsh] at hx
  · -- three distinct nodes carry the ribbon `nm 2 d`
    have hne₁ : w ≠ jn := by
      intro he
      rw [he, hjp] at hport
      simp only [junctionNode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hport
      rcases hport with ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact absurd (inj 2 d 0 d' (by omega) (by omega) h0).1 (by omega)
      · exact Bool.false_ne_true h1
      · exact Bool.false_ne_true h1
    have hne₂ : stripNode (T.strip v.shore) (seedName 3 d) (seedName 2 d) (seedName 0 d) (seedName 4 d) ≠ jn := by
      intro he
      have h1 := congrArg Prod.snd he
      rw [hjp] at h1
      simp [stripNode, junctionNode] at h1
    have he : seedName 2 d ∈ (S.ownerState T E seedName).1.ribbonNames := by
      have := wf.ports w hw _ hport
      exact this
    have tw := wf.twice _ he
    have := three_le_count_flatMap (S.ownerState T E seedName).1.2.2 (fun u => u.2.map Prod.fst) (seedName 2 d)
      hw hst hjn' hws hne₁ hne₂ (List.mem_map_of_mem hport)
      (List.mem_map.mpr ⟨(seedName 2 d, false), by simp [stripNode], rfl⟩)
      (List.mem_map.mpr ⟨(seedName 2 d, true), by rw [hjp]; simp [junctionNode], rfl⟩)
    omega

/-- **The labels of the owner seed are passage components** (I2 at the seed, Lemmas 14.23 and 14.34): two letters with
one label are joined by passages, and node starts with one label are one place. -/
theorem SeedPlan.ownerState_labelComponents (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    (nx : ℕ → ℕ) (cyc : S.Cycles seedName nx) (pairing : S.Pairing) :
    LabelComponents T listOne tsrc (S.ownerState T E seedName) := by
  have wf := S.ownerState_wellFormed T E inj darts nx cyc pairing states
  refine ⟨fun x hx y hy hox hoy l hlx hly => ?_, fun x hx y hy _ _ hxy => ?_⟩
  · rcases S.ownerState_sameLabel T E inj darts states hx hy (hlx.trans hly.symm) with rfl | ⟨v, hv, d, hd, h2, hxy⟩
    · exact Relation.EqvGen.refl _
    · have hk : x.2 < (macroWord (S.ownerState T E seedName).1 (seedName 2 d)).length := by
        rcases hxy with ⟨h₁, -⟩ | ⟨-, h₁⟩
        · have := (mem_drawingStarts.mp hx).2
          rwa [h₁] at this
        · have := (mem_drawingStarts.mp hy).2
          rw [h₁, ← h2] at this
          exact this
      -- the strip joins the two letters, both old
      have hp := S.ownerState_stripPasses T E listOne tsrc hv hd hk
      rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine Relation.EqvGen.rel _ _ ⟨hox, hoy, ?_⟩
        rw [show x = (seedName 2 d, x.2) from Prod.ext h₁ rfl, show y = (seedName 0 d, x.2) from Prod.ext h₂ h2.symm]
        exact hp
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hoy, hox, ?_⟩)
        rw [show x = (seedName 0 d, x.2) from Prod.ext h₁ rfl, show y = (seedName 2 d, x.2) from Prod.ext h₂ h2.symm]
        exact hp
  · have mem : ∀ z ∈ nodeStartPlaces T listOne tsrc (S.ownerState T E seedName),
        z ∈ drawingStarts (S.ownerState T E seedName) := fun z hz => by
      rw [nodeStartPlaces_eq] at hz
      obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨q, hq, hzq⟩ := mem_nodeStartsAt T listOne tsrc hz
      obtain ⟨hz1, hz2⟩ := mem_portPlaces hzq
      exact mem_drawingStarts.mpr ⟨by rw [hz1]; exact wf.ports w hw q hq, by rw [hz1]; exact hz2⟩
    rcases S.ownerState_sameLabel T E inj darts states (mem x hx) (mem y hy) hxy with h | ⟨v, hv, d, hd, h2, hxy'⟩
    · exact h
    · exfalso
      rcases hxy' with ⟨h₁, -⟩ | ⟨-, h₁⟩
      · exact S.ownerState_stripInput_notStart T E listOne tsrc inj darts states wf hv hd x.2
          (by rw [show (seedName 2 d, x.2) = x from Prod.ext h₁.symm rfl]; exact hx)
      · exact S.ownerState_stripInput_notStart T E listOne tsrc inj darts states wf hv hd y.2
          (by rw [show (seedName 2 d, y.2) = y from Prod.ext h₁.symm rfl]; exact hy)

end Seed

end SymPlGH.Record.Direct
