module

public import SymPlGH.Paper.Section14PlusTransCurrentsRoot
public import SymPlGH.Paper.Section14PlusTextDiscRootData

/-!
# Every key of the expansion is a key of the disc with the seams (Lemma 14.36, with Lemma 14.43)

Node after node, the keys of the expansion of a node (`nodeTextKeys`, with `rotTextKeys`) are keys of each of its parts
in the family of discs with the seams (`nodeDiscKeys`, with `rotDiscKeysS`), where the part exists (`PartsCover`):

* a local tensor, a cup, an identity, a detached tree have the same keys in both (up to order);
* a rearrangement of earlier nodes lists the keys of their parts; where the second node of a composite is regrouped into
  the disc of the first, the local tensor in its port has no part, so it has no keys, and neither has its expansion;
* at the map of a rotated form (`rotMap_cover`), the keys of the map are those of its disc; a side that is the identity
  of the string of a node has no key; a side with one wire in its source and in its target, where the disc has the side
  (a wire `a` spelled `(N, true)`), is transported past the ports `D` as a dual current: the conditions of the side
  in the disc are those of the transport, the string of `D` being the string that the disc carries back across
  (`pws_dualPorts`) and the transport past the ports being the transport past their string (`trF_pws`). Its keys
  `.trans i s m`, `m < |D|`, are the reader at the source of the inclusion of the side (`m = 0`) and the readers of the
  seams (`m ≥ 1`).

So every key of the expansion of the root is a key of the disc of the root (`textKeys_subset_discKeys'`), and where the
keys of the expansion list its variables once each (`KeysInj`), every variable of the expansion has the variable of the
disc with its key (`keyVarMap_surj'`): no variable of the expansion is left without a key of the disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-! ## The keys of the transports and of the sides -/

theorem mem_transFKeys {i : ℕ} {s : Bool} : ∀ {n off : ℕ} {k : PlusVarKey}, k ∈ transFKeys i s off n →
    ∃ m, m < n ∧ k = .trans i s (off + m)
  | 0, _, _, h => by simp [transFKeys] at h
  | n + 1, off, k, h => by
      simp only [transFKeys, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨m, hm, rfl⟩ := mem_transFKeys h
        exact ⟨m + 1, by omega, by rw [show off + 1 + m = off + (m + 1) by omega]⟩
      · exact ⟨0, by omega, by simp⟩

/-- **The keys of a side of the map of a rotated form**: those of the given expression, or the keys `.trans i s m` of
the transport of a wire past the ports or their duals. -/
theorem mem_sideKeys {ws : WordProgram} {i : ℕ} {s : Bool} {D : List (ℕ × Bool)} {ok : Bool}
    {wires tgtWires : List Item} {xk : List PlusVarKey} {k : PlusVarKey}
    (hk : k ∈ sideKeys Cat ws i s D ok wires tgtWires xk) :
    k ∈ xk ∨ ∃ (a b : Letter) (N m : ℕ), wires = [.wire a] ∧ tgtWires = [.wire b] ∧ k = .trans i s m ∧
      ((Cat.wl a = [(N, true)] ∧ m < D.length) ∨ (Cat.wl a = [(N, false)] ∧ m < (dualPorts D).length)) := by
  unfold sideKeys at hk
  split_ifs at hk
  swap
  · exact Or.inl hk
  rcases wires with _ | ⟨(⟨i1, d1⟩ | a), _ | ⟨w2, rest⟩⟩ <;>
    rcases tgtWires with _ | ⟨(⟨i2, d2⟩ | b), _ | ⟨t2, rest'⟩⟩
  · simp at hk
  all_goals try (exact Or.inl hk)
  simp only [] at hk
  generalize hl : Cat.wl a = l at hk
  rcases l with _ | ⟨⟨N, o⟩, _ | ⟨c, l'⟩⟩
  · exact Or.inl hk
  · cases o with
    | true =>
      simp only [] at hk
      split_ifs at hk
      · obtain ⟨m, hm, rfl⟩ := mem_transFKeys hk
        exact Or.inr ⟨a, b, N, m, rfl, rfl, by simp, Or.inl ⟨hl, hm⟩⟩
      · exact Or.inl hk
    | false =>
      simp only [] at hk
      split_ifs at hk
      · obtain ⟨m, hm, rfl⟩ := mem_transFKeys hk
        exact Or.inr ⟨a, b, N, m, rfl, rfl, by simp, Or.inr ⟨hl, hm⟩⟩
      · exact Or.inl hk
  · cases o <;> exact Or.inl hk

/-- **A side in the transport branch**: at one wire spelled `(N, true)` whose conditions hold, the keys of the side are
those of the transport. -/
theorem sideKeys_of_guard {ws : WordProgram} {i : ℕ} {s : Bool} {D : List (ℕ × Bool)} {a b : Letter} {N : ℕ}
    {xk : List PlusVarKey} (ha : Cat.wl a = [(N, true)])
    (hg : (Cat.inclusion (Cat.side a) a).isSome = true ∧
      Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
      Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
      Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)]) :
    sideKeys Cat ws i s D true [.wire a] [.wire b] xk = transFKeys i s 0 D.length := by
  simp only [sideKeys, ↓reduceIte, ha, hg, and_self]

/-! ## The map of a rotated form -/

section Rot

/-- The keys of the disc with the seams at the node `i` contain the reader at the source of the inclusion of a side that
is a map `β`, where the string has a port. -/
theorem trans0_mem_inclKeys {i tR tL j k ji ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    {Yf uS uT : Word} {sp : RotSide P}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT (some sp)) (s : Bool) {nports : ℕ}
    (hn : 0 < nports) :
    PlusVarKey.trans i s 0 ∈ rotSideInclKeys (Record.discLeg Cat K r) i ji s nports (some sp) := by
  obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, -, -, rfl⟩ := h
  simp only [rotSideInclKeys, ha]
  rw [rotOccKeys_incl hi hji]
  simp [rotInclKey, hn, hji]

/-- The keys of the seams contain the reader of every seam `m = 1, …, n - 1` of a side that is a map `β`. -/
theorem transm_mem_seamKeys {i : ℕ} (n : ℕ) (hasR hasL : Bool) (s : Bool) (hs : (if s then hasR else hasL) = true)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < n) :
    PlusVarKey.trans i s m ∈ (seamOrder n hasR hasL).flatMap
      (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) := by
  rw [List.mem_flatMap]
  refine ⟨(s, m), ?_, by simp [seamKeys]⟩
  unfold seamOrder
  rw [List.mem_flatMap]
  refine ⟨m, by simp [List.mem_filter]; omega, ?_⟩
  cases s <;> simp_all

variable (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
include hnil happ

set_option maxHeartbeats 2000000 in
/-- **The keys of one side of the map of a rotated form are keys of its disc with the seams**: a side that is the
identity of a node has none; a side with one wire in its source and its target, where the disc has the side, is
transported as a dual current, with the keys `.trans i s m` of the disc. -/
theorem side_cover {i tR tL j k ji ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    {cJ : List Item × List Item} (s : Bool) (wires tgtWires : List Item) {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja
      (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program wires)
      (itemsWord r.program tgtWires) o)
    (xk : List PlusVarKey) (hshape : xk = [] ∨ ∃ a b, wires = [.wire a] ∧ tgtWires = [.wire b])
    (seams : List PlusVarKey)
    (hseams : ∀ sp, o = some sp → ∀ m, 1 ≤ m → m < (dualPorts (Cat.ports r.program cJ.1)).length →
      PlusVarKey.trans i s m ∈ seams) :
    sideKeys Cat r.program i s (dualPorts (Cat.ports r.program cJ.1)) true wires tgtWires xk ⊆
      rotSideInclKeys (Record.discLeg Cat K r) i ji s (Cat.ports r.program cJ.1).length o ++ seams := by
  have hY : Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)) =
      WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) :=
    pws_dualPorts (Cat := Cat) (ws := r.program) (Cat.ports r.program cJ.1)
  have hlenD : (dualPorts (Cat.ports r.program cJ.1)).length = (Cat.ports r.program cJ.1).length := by
    simp [dualPorts]
  -- a key `.trans i s m` with `m < |D|` of a side that is a map `β` is a key of the disc
  have hmem : ∀ sp, o = some sp → ∀ m, m < (dualPorts (Cat.ports r.program cJ.1)).length →
      PlusVarKey.trans i s m ∈ rotSideInclKeys (Record.discLeg Cat K r) i ji s (Cat.ports r.program cJ.1).length o ++
        seams := by
    intro sp hsp m hm
    subst hsp
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · exact List.mem_append_left _ (trans0_mem_inclKeys hi hji h s (by omega))
    · exact List.mem_append_right _ (hseams sp rfl m hm1 hm)
  intro key hkey
  cases o with
  | none =>
      obtain ⟨hS, -⟩ := h
      rcases mem_sideKeys hkey with hx | ⟨a, b, N, m, rfl, -, -, -⟩
      · rcases hshape with rfl | ⟨a, b, rfl, -⟩
        · simp at hx
        · simp [itemsWord, Item.word] at hS
      · simp [itemsWord, Item.word] at hS
  | some sp =>
      have h' := h
      obtain ⟨a, b, N, x, y, hS, hT, -, -, ha, hbk, htr, hb, hx, -, -⟩ := h'
      -- the side has one wire in its source and one in its target: the transport branch
      have hguard : ∀ a' b', wires = [.wire a'] → tgtWires = [.wire b'] →
          a' = a ∧ b' = b ∧ sideKeys Cat r.program i s (dualPorts (Cat.ports r.program cJ.1)) true wires tgtWires xk =
            transFKeys i s 0 (dualPorts (Cat.ports r.program cJ.1)).length := by
        intro a' b' hw ht
        subst hw ht
        have ha' : a' = a := by simpa [itemsWord, Item.word] using hS
        have hb' : b' = b := by simpa [itemsWord, Item.word] using hT
        subst ha' hb'
        refine ⟨rfl, rfl, sideKeys_of_guard ha ⟨?_, ?_, ?_, ?_⟩⟩
        · obtain ⟨kx, hkx, -⟩ := Option.map_eq_some_iff.mp hx
          rw [hkx]; rfl
        · rw [hY]; exact hbk
        · rw [trF_pws hnil happ, pws_dualPorts, hY]; exact htr
        · rw [hY]; exact hb
      rcases mem_sideKeys hkey with hxk | ⟨a', b', N', m, hw, ht, rfl, hbr⟩
      · rcases hshape with rfl | ⟨a', b', hw, ht⟩
        · simp at hxk
        · obtain ⟨-, -, he⟩ := hguard a' b' hw ht
          rw [he] at hkey
          obtain ⟨m, hm, rfl⟩ := mem_transFKeys hkey
          rw [Nat.zero_add]; exact hmem sp rfl m (by simpa using hm)
      · obtain ⟨rfl, rfl, -⟩ := hguard a' b' hw ht
        rcases hbr with ⟨-, hm⟩ | ⟨ha', -⟩
        · exact hmem sp rfl m hm
        · rw [ha] at ha'; simp at ha'

set_option maxHeartbeats 2000000 in
/-- **The keys of the map of a rotated form in the expansion are keys of its disc with the seams** (the T-only
variables of the node are none): where the disc of the node exists, its sides are identities of nodes or have one wire
in their source and their target, and the keys of the map are keys of its disc. -/
theorem rotMap_cover (cands : Bool → List Letter) {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (envK : ℕ → List PlusVarKey) (dk : List PlusVarKey) (hj : envK j ⊆ dk)
    (hshape : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
      (envK tR = [] ∨ ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧
        (envK tL = [] ∨ ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]))
    {Δj Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ) :
    rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envK ⊆
      rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk := by
  unfold rotMapDisc' at hΔ
  unfold rotTextKeys rotDiscKeysS
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt :=
          ⟨hi, lR, lL, lJ, e2, e3, e4, f1, f2, f3, f4, f5, hn⟩
        obtain ⟨shR, shL⟩ := hshape cJ cR cL cLt cRt hnode
        have hRs := rotSidePieces_spec Cat _ _ g1
        have hLs := rotSidePieces_spec Cat _ _ g2
        have hne : ∀ m, 1 ≤ m → m < (dualPorts (Cat.ports r.program cJ.1)).length →
            m < (rotPorts Cat r.program cJ.1).length := by
          intro m hm1 hm
          have hne : dualPorts (Cat.ports r.program cJ.1) ≠ [] := by
            intro h; rw [h] at hm; simp at hm
          have hrp : rotPorts Cat r.program cJ.1 = dualPorts (Cat.ports r.program cJ.1) := by
            unfold rotPorts; split <;> simp_all
          rw [hrp]; exact hm
        set seams := (seamOrder (rotPorts Cat r.program cJ.1).length oR.isSome oL.isSome).flatMap
          (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) with hseams
        have kR := side_cover hnil happ hi (by decide : (0 : ℕ) < 2) (cJ := cJ) true cR.1 cRt.2 hRs (envK tR) shR seams
          (fun sp hsp m hm1 hm => transm_mem_seamKeys _ _ _ true (by simp [hsp]) hm1 (hne m hm1 hm))
        have kL := side_cover hnil happ hi (by decide : (1 : ℕ) < 2) (cJ := cJ) false cL.1 cLt.2 hLs (envK tL) shL seams
          (fun sp hsp m hm1 hm => transm_mem_seamKeys _ _ _ false (by simp [hsp]) hm1 (hne m hm1 hm))
        intro key hkey
        simp only [List.mem_append] at hkey ⊢
        rcases hkey with (hk | hk) | hk
        · rcases List.mem_append.mp (kL hk) with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · rcases List.mem_append.mp (kR hk) with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr (hj hk)
      · cases hΔ
    · cases hΔ
  · cases hΔ

end Rot

/-! ## The legs of the expansion and of the discs give the same keys -/

section LegCongr

variable (Cat)

theorem legKeysAt_congr {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ) :
    ∀ (off : ℕ) (w : Word), legKeysAt legT i j off w = legKeysAt legD i j off w
  | _, [] => rfl
  | off, a :: w => by simp only [legKeysAt, h j off a, legKeysAt_congr h j (off + 1) w]

theorem occKeys_congr {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ) (u v : Word) :
    occKeys legT i j u v = occKeys legD i j u v := by
  simp only [occKeys, legKeysAt_congr h]

mutual
theorem treeKeys_congr {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), treeKeys Cat legT i s t j = treeKeys Cat legD i s t j
  | .equality cs, j => by rw [treeKeys, treeKeys]; exact forestKeys_congr h s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys, treeKeys]; exact treeKeys_congr h s c j
  | .readout _ k' _ d, j => by rw [treeKeys, treeKeys, occKeys_congr h]
  | .corner _, j => by rw [treeKeys, treeKeys]

theorem forestKeys_congr {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}
    (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), forestKeys Cat legT i s cs j = forestKeys Cat legD i s cs j
  | .nil, j => by rw [forestKeys, forestKeys]
  | .cons t .nil, j => by rw [forestKeys, forestKeys]; exact treeKeys_congr h s t j
  | .cons t (.cons t' rest), j => by
      simp only [forestKeys, occKeys_congr h, treeKeys_congr h s t (j + 1), forestKeys_congr h s (.cons t' rest)]
end

/-- **The keys of the expansion of a node do not depend on the legs where they agree**: at every node other than a map
of a rotated form, whose keys do not use the legs. -/
theorem nodeTextKeys_congr (ws : WordProgram) {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (K : RecordKit) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (env : ℕ → List PlusVarKey) (i : ℕ) (e : ENode)
    (h : (∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) :
    nodeTextKeys Cat ws legT K rotT env i e = nodeTextKeys Cat ws legD K rotT env i e := by
  cases e with
  | rotMap tR tL j k => rfl
  | fixed t s g => simp only [nodeTextKeys, occKeys_congr (h (by intros; simp))]
  | fixedMap t s g => simp only [nodeTextKeys, occKeys_congr (h (by intros; simp))]
  | detached t w =>
      have h' := h (by intros; simp)
      simp only [nodeTextKeys, detTopKeys, occKeys_congr h', treeKeys_congr Cat h']
  | _ => rfl

theorem textKeysFrom_congr (ws : WordProgram) {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (K : RecordKit) (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (es₀ : List ENode)
    (h : ∀ i, (∀ tR tL j k, es₀.getD i (.cup 0) ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) :
    ∀ (i : ℕ) (acc : List (List PlusVarKey)) (es : List ENode), es₀.drop i = es →
      textKeysFrom Cat ws legT K rotT i acc es = textKeysFrom Cat ws legD K rotT i acc es
  | _, _, [], _ => rfl
  | i, acc, e :: rest, hd => by
      have he : es₀.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [textKeysFrom, textKeysFrom, nodeTextKeys_congr Cat ws K rotT _ i e (fun hne => h i (he ▸ hne))]
      exact textKeysFrom_congr ws K rotT es₀ h (i + 1) _ rest (by rw [← List.drop_drop, hd]; rfl)

end LegCongr

theorem discLeg_eq_runLeg (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i : ℕ)
    (h : ∀ tR tL j k, r.exprs.getD i (.cup 0) ≠ .rotMap tR tL j k) (j o : ℕ) (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      Record.discLeg Cat K r i j o a := by
  unfold Record.discLeg
  have hs : Record.discStarts Cat K r i j o = Record.runStarts Cat K r i j o := by
    unfold Record.discStarts
    split
    · rename_i tR tL j' k hr; exact absurd hr (h tR tL j' k)
    · rfl
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hs]

/-! ## The parts of the nodes -/

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐝" => plusKinds Cat r.program
local notation "𝐏𝐓" => plusTermLeaves Cat r.program

/-- **The keys of the expansion of a node are keys of each of its parts** (where the part exists). -/
def PartsCover (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ Δ, np.disc = some Δ → kT ⊆ kp.disc) ∧ (∀ b, np.body = some b → kT ⊆ kp.body) ∧
    ∀ t, np.port = some t → kT ⊆ kp.port

theorem partsCover_none (kT : List PlusVarKey) (kp : KeyParts) :
    PartsCover kT (⟨none, none, none⟩ : NodeParts P) kp :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem partsCover_nil (np : NodeParts P) (kp : KeyParts) : PartsCover [] np kp :=
  ⟨fun _ _ => List.nil_subset _, fun _ _ => List.nil_subset _, fun _ _ => List.nil_subset _⟩

theorem partsCover_discParts {Δ : Disc Letter (Section14Composite.Piece P)} {kT ks : List PlusVarKey} (h : kT ⊆ ks) :
    PartsCover kT (discParts Δ) (KeyParts.ofDisc ks) :=
  ⟨fun _ _ => h, fun _ _ => h, fun _ h' => by cases h'⟩

theorem partsCover_compParts {na nm : NodeParts P} {ka km : KeyParts} {ta tm : List PlusVarKey}
    (ha : PartsCover ta na ka) (hm : PartsCover tm nm km) :
    PartsCover (ta ++ tm) (compParts Cat r.program na nm) (KeyParts.comp ka km) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · exact partsCover_discParts (List.append_subset.mpr
        ⟨(ha.2.2 l hl).trans (List.subset_append_left _ _), (hm.2.1 b hb).trans (List.subset_append_right _ _)⟩)
    · exact partsCover_none _ _
  · exact partsCover_none _ _

theorem termLeaves_atoms_zero : ∀ t : Term Letter (Section14Composite.Piece P), t.atoms = 0 → 𝐏𝐓 t = []
  | .atom _, h => by simp [Term.atoms] at h
  | .ident w, _ => termLeaves_ident Cat r.program w
  | .comp f g, h => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      rw [termLeaves_comp, termLeaves_atoms_zero f h.1, termLeaves_atoms_zero g h.2]; rfl
  | .tensor f g, h => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      rw [termLeaves_tensor, termLeaves_atoms_zero f h.1, termLeaves_atoms_zero g h.2]; rfl

/-! ## Node after node -/

theorem keyCover_append_subset {a b c d : List PlusVarKey} (h1 : a ⊆ c) (h2 : b ⊆ d) : a ++ b ⊆ c ++ d :=
  List.append_subset.mpr ⟨h1.trans (List.subset_append_left _ _), h2.trans (List.subset_append_right _ _)⟩

section Nodes

variable (cands : Bool → List Letter) (G : List ℕ)
  (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
  (hshape : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
    ((∃ p, r.exprs.getD tR (.cup 0) = .ident p) ∨ ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧
      ((∃ p, r.exprs.getD tL (.cup 0) = .ident p) ∨ ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]))

include hnil happ hshape in
set_option maxHeartbeats 4000000 in
/-- **The keys of the expansion of a node are keys of its parts** in the family with the seams, when those of the
earlier nodes are, the parts of the earlier nodes are keyed, and the identities of nodes have no keys. -/
theorem partsCover_node (env : ℕ → NodeParts P) (envK : ℕ → KeyParts) (envT : ℕ → List PlusVarKey)
    (penv : ℕ → NodeParts P)
    (henvR : ∀ j, PartsRel Cat r (KeyLeaf Cat K r (Record.discLeg Cat K r)) (env j) (envK j))
    (henvC : ∀ j, PartsCover (envT j) (env j) (envK j))
    (hid : ∀ j p, r.exprs.getD j (.cup 0) = .ident p → envT j = []) {i : ℕ}
    (hpenv : ∀ j < i, penv j = env j) (hnone : ∀ j, i ≤ j → env j = ⟨none, none, none⟩) {e : ENode}
    (he : r.exprs[i]? = some e) :
    PartsCover (nodeTextKeys Cat r.program (Record.discLeg Cat K r) K (rotTextKeys Cat r.program (r.exprLegs K))
        envT i e)
      (nodePartsWith Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) G
        (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) env i e)
      (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) penv envK i e) := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  by_cases hrm : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [nodePartsWith_rotMap]
    simp only [nodeDiscKeys, nodeTextKeys]
    cases hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (env j).disc i tR tL j k with
    | none => exact partsCover_none _ _
    | some Δ =>
      cases hdj : (env j).disc with
      | none =>
          rw [hdj] at hΔ
          simp [rotMapDisc'] at hΔ
      | some Δj =>
          rw [hdj] at hΔ
          refine partsCover_discParts (rotMap_cover hnil happ cands hget envT (envK j).disc ((henvC j).1 Δj hdj)
            (fun cJ cR cL cLt cRt hn => ?_) hΔ)
          obtain ⟨hR, hL⟩ := hshape i tR tL j k cJ cR cL cLt cRt hn
          refine ⟨hR.imp (fun ⟨p, hp⟩ => hid tR p hp) id, hL.imp (fun ⟨p, hp⟩ => hid tL p hp) id⟩
  have hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k := fun tR tL j k h => hrm ⟨tR, tL, j, k, h⟩
  rw [nodePartsWith_of_ne Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) G _ env i e hne]
  cases e with
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)
  | fixed t s g =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · exact ⟨fun _ _ => List.Subset.refl _, fun _ _ => List.Subset.refl _, fun _ _ => List.Subset.refl _⟩
      · exact partsCover_none _ _
  | fixedMap t s g =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · exact ⟨fun _ _ => List.Subset.refl _, fun _ _ => List.Subset.refl _, fun _ _ => List.Subset.refl _⟩
      · exact partsCover_none _ _
  | cup p => exact partsCover_nil _ _
  | ident p => exact partsCover_nil _ _
  | juxt a b =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, (fun t' h => by cases h)⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact keyCover_append_subset ((henvC a).1 da hda) ((henvC b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        exact keyCover_append_subset ((henvC a).2.1 ba hba) ((henvC b).2.1 bb' hbb)
  | mtensor a b =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        exact keyCover_append_subset ((henvC a).1 da hda) ((henvC b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        exact keyCover_append_subset ((henvC a).2.1 ba hba) ((henvC b).2.1 bb' hbb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := h
        exact keyCover_append_subset ((henvC a).2.2 pa hpa) ((henvC b).2.2 pb hpb)
  | placeCup p a n =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
        · obtain ⟨da, hda, -⟩ := Option.map_eq_some_iff.mp h
          exact (henvC a).1 da hda
        · obtain ⟨da, hda, -⟩ := Option.map_eq_some_iff.mp h
          exact (henvC a).1 da hda
        · obtain ⟨t₀, ht₀, -⟩ := Option.bind_eq_some_iff.mp h
          exact (henvC a).2.2 t₀ ht₀
      · exact partsCover_none _ _
  | rotate a k =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · rename_i da c hda _
        exact partsCover_discParts ((henvC a).1 da hda)
      · exact partsCover_none _ _
  | close a n p =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · rename_i da cd hda _
        exact partsCover_discParts ((henvC a).1 da hda)
      · exact partsCover_none _ _
  | apply m a =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      exact partsCover_compParts (henvC a) (henvC m)
  | mcomp a b =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      by_cases hab : a < i ∧ b < i
      · rw [hpenv a hab.1, hpenv b hab.2]
        unfold regroupParts
        split
        · rename_i Δ t T hΔ ht hT
          simp only [hΔ, ht, hT]
          split_ifs with hc
          · refine partsCover_discParts (List.append_subset.mpr ⟨(henvC a).1 Δ hΔ, ?_⟩)
            have hp := (henvR b).2.2 t ht
            rw [termLeaves_atoms_zero t hc.1] at hp
            have hb := (henvC b).2.2 t ht
            rw [List.forall₂_nil_right_iff.mp hp] at hb
            rw [List.eq_nil_of_subset_nil hb]
            exact List.nil_subset _
          · exact partsCover_compParts (henvC a) (henvC b)
        · rename_i hno
          split
          · rename_i Δ t T hΔ ht hT
            exfalso; exact hno Δ t T hΔ ht hT
          · exact partsCover_compParts (henvC a) (henvC b)
      · have hnp : regroupParts Cat r.program (env a) (env b) ((r.exprLegs K b).map Prod.snd) =
            ⟨none, none, none⟩ := by
          rcases not_and_or.mp hab with ha | hb
          · rw [hnone a (Nat.le_of_not_lt ha)]
            rfl
          · rw [hnone b (Nat.le_of_not_lt hb)]
            unfold regroupParts compParts
            split <;> simp_all
        rw [hnp]
        exact partsCover_none _ _
  | scalar c a =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      exact henvC a
  | bend a n =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · rename_i da c hda _
        exact partsCover_discParts ((henvC a).1 da hda)
      · exact partsCover_none _ _
  | transport p w inv =>
      simp only [nodeParts]
      exact partsCover_none _ _
  | detached t w =>
      simp only [nodeParts, nodeDiscKeys, nodeTextKeys]
      split
      · rename_i m hm
        simp only [hm]
        split
        · refine partsCover_discParts ?_
          intro key hk
          simp only [List.mem_append] at hk ⊢
          tauto
        · exact partsCover_none _ _
      · exact partsCover_nil _ _

theorem partsCover_append {acc : List (NodeParts P)} {accK : List KeyParts} {accT : List (List PlusVarKey)}
    (hl : accK.length = acc.length) (hlT : accT.length = acc.length)
    (h : ∀ j, PartsCover (accT.getD j []) (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩))
    {np : NodeParts P} {kp : KeyParts} {kT : List PlusVarKey} (hn : PartsCover kT np kp) :
    ∀ j, PartsCover ((accT ++ [kT]).getD j []) ((acc ++ [np]).getD j ⟨none, none, none⟩)
      ((accK ++ [kp]).getD j ⟨[], [], []⟩) := by
  intro j
  rcases Nat.lt_trichotomy j acc.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (by omega : j < accK.length),
      List.getD_append _ _ _ _ (by omega : j < accT.length)]
    exact h j
  · have e1 : (acc ++ [np]).getD acc.length ⟨none, none, none⟩ = np := by simp
    have e2 : (accK ++ [kp]).getD acc.length ⟨[], [], []⟩ = kp := by rw [← hl]; simp
    have e3 : (accT ++ [kT]).getD acc.length [] = kT := by rw [← hlT]; simp
    rw [e1, e2, e3]
    exact hn
  · have e1 : (acc ++ [np]).getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ :=
      List.getD_eq_default _ _ (by simp; omega)
    rw [e1]
    exact partsCover_none _ _

include hnil happ hshape in
theorem partsCover_partsFromWith (F : List (NodeParts P)) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)) (accK : List KeyParts)
      (accT : List (List PlusVarKey)), acc.length = i → accK.length = i → accT.length = i →
      r.exprs.drop i = rest →
      partsFromWith Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) G
        (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) i acc rest = F →
      (∀ j, PartsRel Cat r (KeyLeaf Cat K r (Record.discLeg Cat K r)) (acc.getD j ⟨none, none, none⟩)
        (accK.getD j ⟨[], [], []⟩)) →
      (∀ j, PartsCover (accT.getD j []) (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩)) →
      (∀ j p, r.exprs.getD j (.cup 0) = .ident p → accT.getD j [] = []) →
      ∀ j, PartsCover
        ((textKeysFrom Cat r.program (Record.discLeg Cat K r) K (rotTextKeys Cat r.program (r.exprLegs K)) i accT
          rest).getD j [])
        ((partsFromWith Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) G
          (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) i acc rest).getD j
          ⟨none, none, none⟩)
        ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K)
          (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
          (fun j => F.getD j ⟨none, none, none⟩) i accK rest).getD j ⟨[], [], []⟩)
  | [], i, acc, accK, accT, _, _, _, _, _, _, hC, _ => by simpa [partsFromWith, discKeysFrom, textKeysFrom] using hC
  | e :: rest, i, acc, accK, accT, hi, hk, ht, hd, hF, hR, hC, hI => by
      have he : r.exprs[i]? = some e := by
        have := congrArg (fun l => l[0]?) hd
        simpa [List.getElem?_drop] using this
      have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
      have hpre := partsFromWith_prefix' (Cat := Cat) (K := K) (r := r) (leg := Record.discLeg Cat K r) G
        (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K)) (e :: rest) i acc
      rw [hF] at hpre
      have hpenv : ∀ j < i, F.getD j ⟨none, none, none⟩ = acc.getD j ⟨none, none, none⟩ := by
        intro j hj
        obtain ⟨l, hl⟩ := hpre
        rw [← hl, List.getD_append _ _ _ _ (hi ▸ hj)]
      have hnil' : ∀ j, i ≤ j → acc.getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ := fun j hj =>
        List.getD_eq_default _ _ (by omega)
      have hrot := fun i' tR tL j k Δj Δ ksJ hi' hJ hΔ =>
        rotDiscKeysS_rel Cat K r cands (KeyLeaf Cat K r (Record.discLeg Cat K r)) (fun _ _ h => h.1) i' tR tL j k Δj
          Δ ksJ hi' hJ hΔ
      have hnR := partsRel_nodeWith G (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K))
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
        (fun key x h _ => h) (fun i tR tL j k => by unfold rotMapDisc'; rfl) hrot
        (fun j => acc.getD j ⟨none, none, none⟩) (fun j => accK.getD j ⟨[], [], []⟩)
        (fun j => F.getD j ⟨none, none, none⟩) hR hpenv hnil' he
      have hnC := partsCover_node cands G hnil happ hshape (fun j => acc.getD j ⟨none, none, none⟩)
        (fun j => accK.getD j ⟨[], [], []⟩) (fun j => accT.getD j []) (fun j => F.getD j ⟨none, none, none⟩) hR hC hI
        hpenv hnil' he
      rw [partsFromWith, discKeysFrom, textKeysFrom]
      rw [partsFromWith] at hF
      refine partsCover_partsFromWith F rest (i + 1) _ _ _ (by simp [hi]) (by simp [hk]) (by simp [ht]) ?_ hF
        (partsRel_append (hk.trans hi.symm) hR hnR) (partsCover_append (hk.trans hi.symm) (ht.trans hi.symm) hC hnC)
        (fun j p hp => ?_)
      · rw [← List.drop_drop, hd]; rfl
      · rcases Nat.lt_trichotomy j accT.length with hj | rfl | hj
        · rw [List.getD_append _ _ _ _ hj]; exact hI j p hp
        · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
          rw [ht] at hp
          rw [hget] at hp
          subst hp
          rfl
        · rw [List.getD_eq_default _ _ (by simp; omega)]

include hnil happ hshape in
/-- **Every key of the expansion of the node `root` is a key of the disc of `root` with the seams**, where that disc
exists (with the legs of the discs for the keys of the local tensors of the expansion). -/
theorem textKeysFrom_subset_discKeys' (root : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r root = some Δ) :
    (textKeysFrom Cat r.program (Record.discLeg Cat K r) K (rotTextKeys Cat r.program (r.exprLegs K)) 0 []
        r.exprs).getD root [] ⊆
      Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root :=
  (partsCover_partsFromWith cands (Record.gapPlan Cat K r) hnil happ hshape _ r.exprs 0 [] [] [] rfl rfl rfl rfl rfl
    (fun j => by simpa using partsRel_none _) (fun j => by simpa using partsCover_none _ _)
    (fun j p _ => by simp) root).1 Δ hΔ

include hnil happ hshape in
/-- **Every key of the expansion of a record is a key of the disc of its root with the seams**, where that disc
exists. -/
theorem textKeys_subset_discKeys' (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r r.rootNode = some Δ) :
    Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r ⊆
      Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) r.rootNode := by
  unfold Record.textKeys
  rw [textKeysFrom_congr Cat r.program K _ r.exprs (legD := Record.discLeg Cat K r)
    (fun i h j o a => discLeg_eq_runLeg Cat K r i h j o a) 0 [] r.exprs rfl]
  exact textKeysFrom_subset_discKeys' cands hnil happ hshape r.rootNode Δ hΔ

end Nodes

/-! ## No variable of the expansion without a key of the disc -/

section Surj

variable {psT psD : List ℕ}

theorem idxOf_getElem_le : ∀ (l : List PlusVarKey) (i : ℕ) (h : i < l.length), l.idxOf l[i] ≤ i
  | [], _, h => absurd h (by simp)
  | b :: l, 0, _ => by simp
  | b :: l, i + 1, h => by
      have ih := idxOf_getElem_le l i (by simp at h; omega)
      simp only [List.getElem_cons_succ]
      rw [List.idxOf_cons]
      split <;> omega

/-- **Every variable of `T` has the variable of `D` with its key**, where the keys of `T` list its variables once each
and are keys of `D`, and `D` has a variable at every key. -/
theorem keyVarMap_surj (keysT keysD : List PlusVarKey) (hlenT : psT.length ≤ keysT.length)
    (hlenD : keysD.length ≤ psD.length) (hinj : KeysInj keysT psT.length) (hsub : keysT ⊆ keysD)
    (v' : Fin psT.length) : ∃ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = some v' := by
  have hv' : v'.val < keysT.length := lt_of_lt_of_le v'.2 hlenT
  set k := keysT[v'.val] with hk
  obtain ⟨w, hw, hwk⟩ := List.getElem_of_mem (hsub (List.getElem_mem hv'))
  have hidx : keysT.idxOf k < keysT.length := List.idxOf_lt_length_of_mem (List.getElem_mem hv')
  have hidx_le : keysT.idxOf k ≤ v'.val := idxOf_getElem_le keysT v'.val hv'
  have heq : keysT.idxOf k = v'.val := by
    refine hinj _ _ (lt_of_le_of_lt hidx_le v'.2) v'.2 ?_
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hv', List.getElem_idxOf hidx]
  refine ⟨⟨w, lt_of_lt_of_le hw hlenD⟩, ?_⟩
  unfold keyVarMap
  rw [List.getElem?_eq_getElem hw, hwk]
  simp only []
  rw [← hk]
  split_ifs with hh
  · exact congrArg some (Fin.ext heq)
  · exact absurd (heq ▸ v'.2) hh

end Surj

end SymPlGH.Paper.Section14Record
