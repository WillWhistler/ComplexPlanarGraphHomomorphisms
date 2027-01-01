module

public import SymPlGH.Paper.Section14PlusDiscReaderRun
public import SymPlGH.Paper.Section14PlusDiscFamilyVarBase
public import SymPlGH.Paper.Section14PlusDiscFamilyVarDisc

/-!
# The keys of the expansion along the places handed down from the root (Section 14.10, Lemma 14.47)

The keys of the expansion are not a function of the text of a node, but along the places handed down from the root they
are: the expansion of the node `i` stands at the leaf `o` at a first variable from which the keys of `D⁺` read the keys
of the node (`Record.TPart`). The first variable of a place depends on its leaf only (`PosAt.vb_eq_of_leaf`), so then
every place of the expansion at `o` carries those keys (`Record.TPart.all`). This holds at the root (`Record.tPart_root`)
and passes from a node with an expansion to each child at its leaf (`Record.tSeatSteps_run`, in the shape of
`SeatStepsRun`). With the seats of the disc it gives the seats of the seated root (`Record.SeatK`, `Record.seatK_root`,
`Record.seatKSteps_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐫𝐓" => rotTextKeys Cat r.program (r.exprLegs K)
local notation "𝐤𝐓" => Record.textKeys Cat K (𝐫𝐓) r

/-- **The keys of the expansion of the node `i` at the leaf `o`**: its expansion stands at `o` at a first variable from
which the keys of `D⁺` read the keys of the node. -/
def Record.TPart (i o : ℕ) : Prop :=
  ∃ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT ∧ Record.TSlice (𝐤𝐓) (Record.envTR Cat K r) i vbT

variable {Cat K r}

/-- **Every place of the expansion at the leaf carries the keys of the node.** -/
theorem Record.TPart.all {i o : ℕ} (h : Record.TPart Cat K r i o) :
    ∀ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT →
      Record.TSlice (𝐤𝐓) (Record.envTR Cat K r) i vbT := by
  obtain ⟨iT₀, vb₀, h0, hs⟩ := h
  intro iT vbT hp
  rw [← h0.vb_eq_of_leaf hp rfl]
  exact hs

/-- **At the root.** -/
theorem Record.tPart_root : Record.TPart Cat K r r.rootNode 0 :=
  ⟨0, 0, PosAt.refl, keysAt_zero⟩

/-- **A child standing in the expansion of a node**, with its keys inside those of the node. -/
theorem Record.TPart.child {i a o o₁ i₁ vb₁ o' : ℕ} (h : Record.TPart Cat K r i o)
    (hrel : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) o₁ i₁ vb₁)
    (hkey : KeysAt (Record.envTR Cat K r i) vb₁ (Record.envTR Cat K r a)) (ho : o' = o + o₁) :
    Record.TPart Cat K r a o' := by
  obtain ⟨iT, vbT, hp, hs⟩ := h
  subst ho
  exact ⟨_, _, hp.trans hrel, KeysAt.trans hs hkey⟩

variable (Cat K r) in
/-- **The passage of the keys of the expansion from a node with an expansion to its children**, in the shape of
`SeatStepsRun`. -/
structure TSeatStepsRun : Prop where
  juxt : ∀ i o a b, r.exprs[i]? = some (.juxt a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o →
    Record.TPart Cat K r a (Record.childOff Cat K r i [Step.tens_l] o) ∧
      Record.TPart Cat K r b (Record.childOff Cat K r i [Step.tens_r] o)
  mtensor : ∀ i o a b, r.exprs[i]? = some (.mtensor a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o →
    Record.TPart Cat K r a (Record.childOff Cat K r i [Step.tens_l] o) ∧
      Record.TPart Cat K r b (Record.childOff Cat K r i [Step.tens_r] o)
  apply : ∀ i o m a, r.exprs[i]? = some (.apply m a) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o →
    Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compL] o) ∧
      Record.TPart Cat K r m (Record.childOff Cat K r i [Step.compR] o)
  mcomp : ∀ i o a b, r.exprs[i]? = some (.mcomp a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o →
    Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compL] o) ∧
      Record.TPart Cat K r b (Record.childOff Cat K r i [Step.compR] o)
  scalar : ∀ i o c a, r.exprs[i]? = some (.scalar c a) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o → Record.TPart Cat K r a (Record.childOff Cat K r i [] o)
  placeCup : ∀ i o p a n, r.exprs[i]? = some (.placeCup p a n) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o → Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compL] o)
  close : ∀ i o a n p, r.exprs[i]? = some (.close a n p) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o → Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compL] o)
  rotate : ∀ i o a k, r.exprs[i]? = some (.rotate a k) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o →
    Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
  bend : ∀ i o a k, r.exprs[i]? = some (.bend a k) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    Record.TPart Cat K r i o → Record.TPart Cat K r a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)

/-- The node formula of the keys and the expansion at a node with an expansion: the children read off the earlier
nodes. -/
theorem Record.node_facts {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) {c : CExpr P.R.signature}
    (hc : r.plusAt Cat (rleg) K i = some c) :
    ∃ env : ℕ → List PlusVarKey, (∀ j < i, env j = Record.envTR Cat K r j) ∧
      Record.envTR Cat K r i = nodeTextKeys Cat r.program (rleg) K (𝐫𝐓) env i e ∧
      Cat.nodePlus r.program (rleg) K (r.exprLegs K) (fun j => if j < i then r.plusAt Cat (rleg) K j else none) i e =
        some c ∧ Record.xAt Cat K r i = c := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨env, h1, h2⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  have hpl := hc
  rw [plusAt_eq _ _ _ _ _ hi] at hpl
  rw [he'] at h2 hpl
  exact ⟨env, h1, h2, hpl, Record.xAt_of_plusAt hc⟩

theorem Record.child_of_env {i a : ℕ} {x : CExpr P.R.signature}
    (h : (if a < i then r.plusAt Cat (rleg) K a else none) = some x) :
    a < i ∧ r.plusAt Cat (rleg) K a = some x ∧ Record.xAt Cat K r a = x := by
  by_cases ha : a < i
  · simp only [ha, ite_true] at h; exact ⟨ha, h, Record.xAt_of_plusAt h⟩
  · simp [ha] at h

set_option maxHeartbeats 4000000 in
/-- **The keys of the expansion pass to the children.** -/
theorem Record.tSeatSteps_run : TSeatStepsRun Cat K r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i o a b he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, y, hy, rfl⟩ := hpl
    obtain ⟨ha, hxa, hxa'⟩ := Record.child_of_env hx
    obtain ⟨hb, -, hxb'⟩ := Record.child_of_env hy
    have hsh : Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by rw [hxi, hxa', hxb']
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a ++ Record.envTR Cat K r b := by
      rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb]
    have hcnt := Record.envTR_count hxa
    rw [← hxa'] at hcnt
    refine ⟨hT.child (by rw [hsh]; exact PosAt.refl.tens_l) (hk ▸ keysAt_append_left _ _) ?_,
      hT.child (by rw [hsh]; simpa using (PosAt.refl (c := CExpr.tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))).tens_r) (hcnt ▸ hk ▸ keysAt_append_right _ _) ?_⟩ <;>
      simp [Record.childOff, hsh, compressedBase]
  · intro i o a b he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, y, hy, rfl⟩ := hpl
    obtain ⟨ha, hxa, hxa'⟩ := Record.child_of_env hx
    obtain ⟨hb, -, hxb'⟩ := Record.child_of_env hy
    have hsh : Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by rw [hxi, hxa', hxb']
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a ++ Record.envTR Cat K r b := by
      rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb]
    have hcnt := Record.envTR_count hxa
    rw [← hxa'] at hcnt
    refine ⟨hT.child (by rw [hsh]; exact PosAt.refl.tens_l) (hk ▸ keysAt_append_left _ _) ?_,
      hT.child (by rw [hsh]; simpa using (PosAt.refl (c := CExpr.tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))).tens_r) (hcnt ▸ hk ▸ keysAt_append_right _ _) ?_⟩ <;>
      simp [Record.childOff, hsh, compressedBase]
  · intro i o m a he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, y, hy, rfl⟩ := hpl
    obtain ⟨ha, hxa, hxa'⟩ := Record.child_of_env hx
    obtain ⟨hm, -, hxm'⟩ := Record.child_of_env hy
    have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m) := by rw [hxi, hxa', hxm']
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a ++ Record.envTR Cat K r m := by
      rw [hkey]; simp [nodeTextKeys, henv a ha, henv m hm]
    have hcnt := Record.envTR_count hxa
    rw [← hxa'] at hcnt
    refine ⟨hT.child (by rw [hsh]; exact PosAt.refl.compL) (hk ▸ keysAt_append_left _ _) ?_,
      hT.child (by rw [hsh]; simpa using (PosAt.refl (c := CExpr.comp (Record.xAt Cat K r a) (Record.xAt Cat K r m))).compR) (hcnt ▸ hk ▸ keysAt_append_right _ _) ?_⟩ <;>
      simp [Record.childOff, hsh, compressedBase]
  · intro i o a b he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, y, hy, rfl⟩ := hpl
    obtain ⟨ha, hxa, hxa'⟩ := Record.child_of_env hx
    obtain ⟨hb, -, hxb'⟩ := Record.child_of_env hy
    have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by rw [hxi, hxa', hxb']
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a ++ Record.envTR Cat K r b := by
      rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb]
    have hcnt := Record.envTR_count hxa
    rw [← hxa'] at hcnt
    refine ⟨hT.child (by rw [hsh]; exact PosAt.refl.compL) (hk ▸ keysAt_append_left _ _) ?_,
      hT.child (by rw [hsh]; simpa using (PosAt.refl (c := CExpr.comp (Record.xAt Cat K r a) (Record.xAt Cat K r b))).compR) (hcnt ▸ hk ▸ keysAt_append_right _ _) ?_⟩ <;>
      simp [Record.childOff, hsh, compressedBase]
  · intro i o c' a he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus] at hpl
    obtain ⟨ha, -, hxa'⟩ := Record.child_of_env hpl
    have hsh : Record.xAt Cat K r i = Record.xAt Cat K r a := by rw [hxi, hxa']
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a := by rw [hkey]; simp [nodeTextKeys, henv a ha]
    exact hT.child (by rw [hsh]; exact PosAt.refl) (by rw [hk]; exact keysAt_self _) (by simp [Record.childOff, compressedBase])
  · intro i o p a n he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
    obtain ⟨ha, -, hxa'⟩ := Record.child_of_env hx
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a := by rw [hkey]; simp [nodeTextKeys, henv a ha]
    refine hT.child (o₁ := 0) (by rw [hxi, hxa']; exact PosAt.refl.compL) (by rw [hk]; exact keysAt_self _) ?_
    simp [Record.childOff, hxi, compressedBase]
  · intro i o a n p he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := hpl
    obtain ⟨ha, -, hxa'⟩ := Record.child_of_env hx
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a := by rw [hkey]; simp [nodeTextKeys, henv a ha]
    refine hT.child (o₁ := 0) (by rw [hxi, hxa']; exact PosAt.refl.compL) (by rw [hk]; exact keysAt_self _) ?_
    simp [Record.childOff, hxi, compressedBase]
  · intro i o a k he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
    obtain ⟨ha, -, hxa'⟩ := Record.child_of_env hx
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a := by rw [hkey]; simp [nodeTextKeys, henv a ha]
    have h0 : nVars (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1))) = 0 :=
      nVars_eq_zero_of_varKinds (by simp)
    have h1 : nVars (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))) = 0 :=
      nVars_eq_zero_of_varKinds (by simp)
    have hrel : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a)
        (0 + leafCount (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1))) +
          leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))))
        (0 + 1 + nComp (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1))) + 1 +
          nComp (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))))
        (0 + nVars (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1))) +
          nVars (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1)))) := by
      rw [hxi, hxa']; exact PosAt.refl.compR.compL.tens_r.tens_l
    refine hT.child hrel (by rw [h0, h1, hk]; exact keysAt_self _) ?_
    simp [Record.childOff, hxi, compressedBase, Nat.add_assoc]
  · intro i o a k he ⟨c, hc⟩ hT
    obtain ⟨env, henv, hkey, hpl, hxi⟩ := Record.node_facts he hc
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
    obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
    obtain ⟨ha, -, hxa'⟩ := Record.child_of_env hx
    have hk : Record.envTR Cat K r i = Record.envTR Cat K r a := by rw [hkey]; simp [nodeTextKeys, henv a ha]
    have h0 : nVars (CExpr.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1)))
        (Cat.idPorts r.program (Cat.ports r.program cc.2))) = 0 := nVars_eq_zero_of_varKinds (by simp [CExpr.varKinds])
    have h1 : nVars (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))) = 0 :=
      nVars_eq_zero_of_varKinds (by simp)
    have hrel : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a)
        (0 + leafCount (CExpr.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1)))
          (Cat.idPorts r.program (Cat.ports r.program cc.2))) +
          leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))))
        (0 + 1 + nComp (CExpr.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1)))
          (Cat.idPorts r.program (Cat.ports r.program cc.2))) +
          nComp (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1))))
        (0 + nVars (CExpr.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1)))
          (Cat.idPorts r.program (Cat.ports r.program cc.2))) +
          nVars (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1)))) := by
      rw [hxi, hxa']; exact PosAt.refl.compR.tens_r
    refine hT.child hrel (by rw [h0, h1, hk]; exact keysAt_self _) ?_
    simp [Record.childOff, hxi, compressedBase, Nat.add_assoc]

variable {cands : Bool → List Letter} {ext : ExtLetterEs} {Δr : Disc Letter (Section14Composite.Piece P)}
  {kD : List PlusVarKey} {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD

variable (Cat K r cands ext Δr kD rotD) in
/-- **The seat of the seated root**: a seat of the disc (or no variables) and the keys of the expansion. -/
def Record.SeatK (i o : ℕ) : Prop :=
  Record.ReaderSeatV Cat K r 𝐋 cands ext Δr kD 𝐤𝐩 i o ∧ Record.TPart Cat K r i o

/-- **The seat of the root.** -/
theorem Record.seatK_root (hΔ : (Record.partsAt' Cat 𝐋 cands K r r.rootNode).disc = some Δr)
    (hk : (𝐤𝐩 r.rootNode).disc = kD) : Record.SeatK Cat K r cands ext Δr kD rotD r.rootNode 0 :=
  ⟨Or.inl (Record.ReaderSeat.at_root hΔ hk), Record.tPart_root⟩

local notation "𝐒𝐊" => Record.SeatK Cat K r cands ext Δr kD rotD

variable (Cat K r cands ext Δr kD rotD) in
/-- **The passage of the seats of the seated root from a node with an expansion to its children.** -/
structure SeatKStepsRun : Prop where
  juxt : ∀ i o a b, r.exprs[i]? = some (.juxt a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐊 b (Record.childOff Cat K r i [Step.tens_r] o)
  mtensor : ∀ i o a b, r.exprs[i]? = some (.mtensor a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐊 b (Record.childOff Cat K r i [Step.tens_r] o)
  apply : ∀ i o m a, r.exprs[i]? = some (.apply m a) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐊 m (Record.childOff Cat K r i [Step.compR] o)
  mcomp : ∀ i o a b, r.exprs[i]? = some (.mcomp a b) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐊 b (Record.childOff Cat K r i [Step.compR] o)
  scalar : ∀ i o c a, r.exprs[i]? = some (.scalar c a) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [] o)
  placeCup : ∀ i o p a n, r.exprs[i]? = some (.placeCup p a n) → (∃ c, r.plusAt Cat (rleg) K i = some c) →
    𝐒𝐊 i o → 𝐒𝐊 a (Record.childOff Cat K r i [Step.compL] o)
  close : ∀ i o a n p, r.exprs[i]? = some (.close a n p) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.compL] o)
  rotate : ∀ i o a k, r.exprs[i]? = some (.rotate a k) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
  bend : ∀ i o a k, r.exprs[i]? = some (.bend a k) → (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐊 i o →
    𝐒𝐊 a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)

/-- **The seats of the seated root pass to the children**, from the passage of the seats of the disc. -/
theorem Record.seatKSteps_of (hS : SeatStepsRun Cat K r cands ext Δr kD rotD) :
    SeatKStepsRun Cat K r cands ext Δr kD rotD := by
  have hT := Record.tSeatSteps_run (Cat := Cat) (K := K) (r := r)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i o a b he hc h
    obtain ⟨h1, h2⟩ := hS.juxt i o a b he hc h.1
    obtain ⟨t1, t2⟩ := hT.juxt i o a b he hc h.2
    exact ⟨⟨h1, t1⟩, ⟨h2, t2⟩⟩
  · intro i o a b he hc h
    obtain ⟨h1, h2⟩ := hS.mtensor i o a b he hc h.1
    obtain ⟨t1, t2⟩ := hT.mtensor i o a b he hc h.2
    exact ⟨⟨h1, t1⟩, ⟨h2, t2⟩⟩
  · intro i o m a he hc h
    obtain ⟨h1, h2⟩ := hS.apply i o m a he hc h.1
    obtain ⟨t1, t2⟩ := hT.apply i o m a he hc h.2
    exact ⟨⟨h1, t1⟩, ⟨h2, t2⟩⟩
  · intro i o a b he hc h
    obtain ⟨h1, h2⟩ := hS.mcomp i o a b he hc h.1
    obtain ⟨t1, t2⟩ := hT.mcomp i o a b he hc h.2
    exact ⟨⟨h1, t1⟩, ⟨h2, t2⟩⟩
  · intro i o c a he hc h; exact ⟨hS.scalar i o c a he hc h.1, hT.scalar i o c a he hc h.2⟩
  · intro i o p a n he hc h; exact ⟨hS.placeCup i o p a n he hc h.1, hT.placeCup i o p a n he hc h.2⟩
  · intro i o a n p he hc h; exact ⟨hS.close i o a n p he hc h.1, hT.close i o a n p he hc h.2⟩
  · intro i o a k he hc h; exact ⟨hS.rotate i o a k he hc h.1, hT.rotate i o a k he hc h.2⟩
  · intro i o a k he hc h; exact ⟨hS.bend i o a k he hc h.1, hT.bend i o a k he hc h.2⟩

end SymPlGH.Paper.Section14Record
