module

public import SymPlGH.Paper.Section14PlusKeyCover
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves

/-!
# Every key of the disc with the seams is a key of the expansion or a key of a map of a rotated form
(Lemma 14.36, with Lemma 14.43)

Node after node, every key of a part of a node in the family of discs with the seams (`nodeDiscKeys`, with
`rotDiscKeysS`) is a key `.rot i j o` of a map of a rotated form or a key of the expansion of the node
(`nodeTextKeys`, with `rotTextKeys`):

* a local tensor, a cup, an identity, a detached tree have the same keys in both (up to order); a rearrangement of
  earlier nodes lists keys of their parts, and its expansion lists the keys of their expansions;
* at the map of a rotated form, the keys of its disc with the seams are those of the local tensors of the inclusions,
  of their adjoints and of the seams (`.rot i j o`), the readers `.trans i s m` of the seams (`1 ≤ m`) and of the
  source of the inclusion of a side (`m = 0`), and the keys of the disc of the map; the readers `.trans i s m` are
  keys of the transport of the side in the expansion, whose conditions are those of the side in the disc.

So every key of the disc of the root with the seams is a key `.rot i j o` or a key of the expansion of the root
(`discKeys'_rotOrIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-- **Every key of `l` is a key of a map of a rotated form or a key of `kT`.** -/
def RotOrIn (kT l : List PlusVarKey) : Prop :=
  ∀ key ∈ l, (∃ i j o, key = PlusVarKey.rot i j o) ∨ key ∈ kT

/-- Every key of each part of a node is a key of a map of a rotated form or a key of `kT`. -/
def KeyPartsRotOrIn (kT : List PlusVarKey) (kp : KeyParts) : Prop :=
  RotOrIn kT kp.disc ∧ RotOrIn kT kp.body ∧ RotOrIn kT kp.port

theorem rotOrIn_nil (kT : List PlusVarKey) : RotOrIn kT [] := fun _ h => by simp at h

theorem rotOrIn_refl (l : List PlusVarKey) : RotOrIn l l := fun _ h => Or.inr h

theorem rotOrIn_mono {kT kT' l : List PlusVarKey} (h : kT ⊆ kT') (hl : RotOrIn kT l) : RotOrIn kT' l :=
  fun key hk => (hl key hk).imp id (fun h' => h h')

theorem rotOrIn_append {kT l₁ l₂ : List PlusVarKey} (h₁ : RotOrIn kT l₁) (h₂ : RotOrIn kT l₂) :
    RotOrIn kT (l₁ ++ l₂) := by
  intro key hk
  rcases List.mem_append.mp hk with h | h
  · exact h₁ key h
  · exact h₂ key h

theorem rotOrIn_append_both {a b c d : List PlusVarKey} (h₁ : RotOrIn c a) (h₂ : RotOrIn d b) :
    RotOrIn (c ++ d) (a ++ b) :=
  rotOrIn_append (rotOrIn_mono (List.subset_append_left _ _) h₁) (rotOrIn_mono (List.subset_append_right _ _) h₂)

theorem keyPartsRotOrIn_nil (kT : List PlusVarKey) : KeyPartsRotOrIn kT ⟨[], [], []⟩ :=
  ⟨rotOrIn_nil _, rotOrIn_nil _, rotOrIn_nil _⟩

theorem keyPartsRotOrIn_ofDisc {kT l : List PlusVarKey} (h : RotOrIn kT l) : KeyPartsRotOrIn kT (KeyParts.ofDisc l) :=
  ⟨h, h, rotOrIn_nil _⟩

/-! ## The keys of the map of a rotated form -/

section Rot

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem rotLegKeysAt_rot (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) :
    ∀ (off : ℕ) (w : Word), ∀ k ∈ rotLegKeysAt leg i j off w, ∃ o, k = .rot i j o
  | _, [] => by simp [rotLegKeysAt]
  | off, a :: rest => by
      intro k hk
      simp only [rotLegKeysAt, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨t, -, rfl⟩ | hk
      · exact ⟨_, rfl⟩
      · exact rotLegKeysAt_rot leg i j (off + 1) rest k hk

theorem rotOccKeys_rot (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ) (u v : Word) :
    ∀ k ∈ rotOccKeys leg i j u v, ∃ o, k = .rot i j o := by
  intro k hk
  simp only [rotOccKeys, List.mem_append, List.mem_singleton] at hk
  rcases hk with (hk | rfl) | hk
  · exact rotLegKeysAt_rot leg i j 0 u k hk
  · exact ⟨_, rfl⟩
  · exact rotLegKeysAt_rot leg i j u.length v k hk

theorem mem_rotSideInclKeys' (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {i j : ℕ} {s : Bool} {n : ℕ}
    {o : Option (RotSide P)} {k : PlusVarKey} (hk : k ∈ rotSideInclKeys leg i j s n o) :
    (∃ i' j' o', k = .rot i' j' o') ∨ (k = .trans i s 0 ∧ 0 < n ∧ o.isSome) := by
  cases o with
  | none => simp [rotSideInclKeys] at hk
  | some sp =>
      simp only [rotSideInclKeys, List.mem_map] at hk
      obtain ⟨k₀, hk₀, rfl⟩ := hk
      obtain ⟨o', rfl⟩ := rotOccKeys_rot leg i j _ _ k₀ hk₀
      rcases o' with _ | ⟨a, b⟩
      · exact Or.inl ⟨_, _, _, rfl⟩
      · cases a <;> cases b <;> simp only [rotInclKey] <;> (try split_ifs) <;>
          first
          | exact Or.inl ⟨_, _, _, rfl⟩
          | (rename_i hc; exact Or.inr ⟨rfl, hc.1, rfl⟩)

theorem mem_rotSideAdjKeys' (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {i j : ℕ} {o : Option (RotSide P)}
    {k : PlusVarKey} (hk : k ∈ rotSideAdjKeys leg i j o) : ∃ i' j' o', k = .rot i' j' o' := by
  cases o with
  | none => simp [rotSideAdjKeys] at hk
  | some sp =>
      obtain ⟨o', rfl⟩ := rotOccKeys_rot leg i j _ _ k hk
      exact ⟨_, _, _, rfl⟩

theorem mem_seamKeys' {i n : ℕ} {hasR hasL : Bool} {jA jI : Bool → ℕ → ℕ} {k : PlusVarKey}
    (hk : k ∈ (seamOrder n hasR hasL).flatMap (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2))) :
    (∃ i' j' o', k = .rot i' j' o') ∨
      ∃ s m, k = .trans i s m ∧ 1 ≤ m ∧ m < n ∧ (if s then hasR else hasL) = true := by
  obtain ⟨⟨s, m⟩, hsm, hk⟩ := List.mem_flatMap.mp hk
  simp only [seamKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact Or.inl ⟨_, _, _, rfl⟩
  · right
    refine ⟨s, m, rfl, ?_⟩
    unfold seamOrder at hsm
    obtain ⟨m', hm', hsm⟩ := List.mem_flatMap.mp hsm
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm'
    cases hasL <;> cases hasR <;> cases s <;> simp at hsm <;> obtain ⟨-, rfl⟩ := hsm <;> simp <;> omega
  · exact Or.inl ⟨_, _, _, rfl⟩

theorem trans_mem_transFKeys {i : ℕ} {s : Bool} : ∀ {n off m : ℕ}, m < n → PlusVarKey.trans i s (off + m) ∈
    transFKeys i s off n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, off, m, h => by
      simp only [transFKeys, List.mem_append, List.mem_singleton]
      rcases m with _ | m
      · exact Or.inr rfl
      · left
        have := trans_mem_transFKeys (i := i) (s := s) (n := n) (off := off + 1) (m := m) (by omega)
        rwa [show off + 1 + m = off + (m + 1) by omega] at this

variable (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
include hnil happ

set_option maxHeartbeats 2000000 in
/-- **The readers of the transport of a side in the expansion**: at a side with one wire in its source and its target
that the disc has, the expansion transports the wire past the ports `D` as a dual current, with the keys
`.trans i s m`, `m < |D|`. -/
theorem trans_mem_sideKeys (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {i ji ja : ℕ}
    {cJ : List Item × List Item} (s : Bool) (wires tgtWires : List Item) {sp : RotSide P}
    (h : SideSpec Cat r.program leg K i ji ja
      (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program wires)
      (itemsWord r.program tgtWires) (some sp))
    (hw : ∃ a b, wires = [.wire a] ∧ tgtWires = [.wire b]) (xk : List PlusVarKey) {m : ℕ}
    (hm : m < (dualPorts (Cat.ports r.program cJ.1)).length) :
    PlusVarKey.trans i s m ∈ sideKeys Cat r.program i s (dualPorts (Cat.ports r.program cJ.1)) true wires tgtWires xk := by
  have hY : Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)) =
      WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) :=
    pws_dualPorts (Cat := Cat) (ws := r.program) (Cat.ports r.program cJ.1)
  obtain ⟨a, b, N, x, y, hS, hT, -, -, ha, hbk, htr, hb, hx, -, -⟩ := h
  obtain ⟨a', b', rfl, rfl⟩ := hw
  have ha' : a' = a := by simpa [itemsWord, Item.word] using hS
  have hb' : b' = b := by simpa [itemsWord, Item.word] using hT
  subst ha' hb'
  rw [sideKeys_of_guard ha ⟨?_, ?_, ?_, ?_⟩]
  · have := trans_mem_transFKeys (i := i) (s := s) (off := 0) hm
    rwa [Nat.zero_add] at this
  · obtain ⟨kx, hkx, -⟩ := Option.map_eq_some_iff.mp hx
    rw [hkx]; rfl
  · rw [hY]; exact hbk
  · rw [trF_pws hnil happ, pws_dualPorts, hY]; exact htr
  · rw [hY]; exact hb

set_option maxHeartbeats 4000000 in
/-- **Every key of the disc with the seams of the map of a rotated form is a key `.rot i j o`, a key of the disc of
the map, or a key of the map in the expansion**, where the sides that the disc has have one wire in their source and
their target (`hwire`). -/
theorem rotDiscKeysS_rotOrIn {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hwire : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL,
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      ((∀ sp, oR = some sp → ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧ (oR = none → cR.1 = [] ∧ cRt.2 = [])) ∧
        ((∀ sp, oL = some sp → ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]) ∧ (oL = none → cL.1 = [] ∧ cLt.2 = [])))
    (envT : ℕ → List PlusVarKey) (dk : List PlusVarKey) (hdk : RotOrIn (envT j) dk) :
    RotOrIn (rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envT)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk) := by
  unfold rotTextKeys rotDiscKeysS
  rcases e2 : r.exprLegs K tR with _ | lR
  · exact rotOrIn_nil _
  rcases e3 : r.exprLegs K tL with _ | lL
  · exact rotOrIn_nil _
  rcases e4 : r.exprLegs K j with _ | lJ
  · exact rotOrIn_nil _
  simp only []
  rcases f1 : splitItems r.program k lJ.2 with _ | cJ
  · exact rotOrIn_nil _
  rcases f2 : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
  · exact rotOrIn_nil _
  rcases f3 : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
  · exact rotOrIn_nil _
  rcases f4 : splitItems r.program k lL.2 with _ | cLt
  · exact rotOrIn_nil _
  rcases f5 : splitItems r.program k lR.2 with _ | cRt
  · exact rotOrIn_nil _
  simp only []
  by_cases hn : cJ.1.all (itemIsNode r.program) = true
  swap
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact rotOrIn_nil _
  simp only [hn, ↓reduceIte]
  rcases g1 : rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 0 3
      (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
      (itemsWord r.program cRt.2) with _ | oR
  · exact rotOrIn_nil _
  rcases g2 : rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 1 2
      (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
      (itemsWord r.program cLt.2) with _ | oL
  · exact rotOrIn_nil _
  simp only []
  have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt := ⟨hi, lR, lL, lJ, e2, e3, e4, f1, f2, f3, f4, f5, hn⟩
  have hRs := rotSidePieces_spec Cat _ _ g1
  have hLs := rotSidePieces_spec Cat _ _ g2
  obtain ⟨⟨wR, -⟩, ⟨wL, -⟩⟩ := hwire cJ cR cL cLt cRt hnode oR oL hRs hLs
  have hlenD : (dualPorts (Cat.ports r.program cJ.1)).length = (Cat.ports r.program cJ.1).length := by
    simp [dualPorts]
  have hrp : ∀ m, 1 ≤ m → m < (rotPorts Cat r.program cJ.1).length →
      m < (dualPorts (Cat.ports r.program cJ.1)).length := by
    intro m hm1 hm
    unfold rotPorts at hm
    split at hm
    · simp at hm; omega
    · exact hm
  -- the keys `.trans i s m` of a side that the disc has are keys of its transport in the expansion
  have hR : ∀ m, m < (dualPorts (Cat.ports r.program cJ.1)).length → oR.isSome = true →
      PlusVarKey.trans i true m ∈ rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envT := by
    intro m hm ho
    obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp ho
    unfold rotTextKeys
    simp only [e2, e3, e4, f1, f2, f3, f4, f5, hn, List.mem_append]
    exact Or.inl (Or.inr (trans_mem_sideKeys hnil happ _ true cR.1 cRt.2 hRs (wR sp rfl) _ hm))
  have hL : ∀ m, m < (dualPorts (Cat.ports r.program cJ.1)).length → oL.isSome = true →
      PlusVarKey.trans i false m ∈ rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envT := by
    intro m hm ho
    obtain ⟨sp, rfl⟩ := Option.isSome_iff_exists.mp ho
    unfold rotTextKeys
    simp only [e2, e3, e4, f1, f2, f3, f4, f5, hn, List.mem_append]
    exact Or.inl (Or.inl (trans_mem_sideKeys hnil happ _ false cL.1 cLt.2 hLs (wL sp rfl) _ hm))
  have hJ : envT j ⊆ rotTextKeys Cat r.program (r.exprLegs K) i tR tL j k envT := by
    intro key hk
    unfold rotTextKeys
    simp only [e2, e3, e4, f1, f2, f3, f4, f5, List.mem_append]
    exact Or.inr hk
  unfold rotTextKeys at hR hL hJ
  simp only [e2, e3, e4, f1, f2, f3, f4, f5, hn] at hR hL hJ
  intro key hkey
  simp only [List.mem_append] at hkey
  rcases hkey with ((((h | h) | h) | h) | h) | h
  · rcases mem_rotSideInclKeys' _ h with h' | ⟨rfl, hp, ho⟩
    · exact Or.inl h'
    · exact Or.inr (hR 0 (by omega) ho)
  · rcases mem_rotSideInclKeys' _ h with h' | ⟨rfl, hp, ho⟩
    · exact Or.inl h'
    · exact Or.inr (hL 0 (by omega) ho)
  · rcases mem_seamKeys' h with h' | ⟨s, m, rfl, hm1, hm, hs⟩
    · exact Or.inl h'
    · cases s
      · exact Or.inr (hL m (hrp m hm1 hm) (by simpa using hs))
      · exact Or.inr (hR m (hrp m hm1 hm) (by simpa using hs))
  · exact Or.inl (mem_rotSideAdjKeys' _ h)
  · exact Or.inl (mem_rotSideAdjKeys' _ h)
  · exact (hdk key h).imp id (fun h' => hJ h')

end Rot

/-! ## Node after node -/

section Nodes

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
  (hwire : ∀ i tR tL j k, ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL,
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      ((∀ sp, oR = some sp → ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧ (oR = none → cR.1 = [] ∧ cRt.2 = [])) ∧
        ((∀ sp, oL = some sp → ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]) ∧ (oL = none → cL.1 = [] ∧ cLt.2 = [])))
include hnil happ hwire

set_option maxHeartbeats 4000000 in
/-- **Every key of the parts of a node in the family with the seams is a key `.rot i j o` or a key of the expansion of
the node**, when this holds at the earlier nodes. -/
theorem nodeDiscKeys_rotOrIn (legs : ℕ → Option (List Item × List Item)) (penv : ℕ → NodeParts P)
    (envK : ℕ → KeyParts) (envT : ℕ → List PlusVarKey) (henv : ∀ j, KeyPartsRotOrIn (envT j) (envK j)) {i : ℕ}
    {e : ENode} (he : r.exprs.getD i (.cup 0) = e) :
    KeyPartsRotOrIn (nodeTextKeys Cat r.program (Record.discLeg Cat K r) K (rotTextKeys Cat r.program (r.exprLegs K))
        envT i e)
      (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K legs
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) penv envK i e) := by
  cases e with
  | fixed t s g => exact ⟨rotOrIn_refl _, rotOrIn_refl _, rotOrIn_refl _⟩
  | fixedMap t s g => exact ⟨rotOrIn_refl _, rotOrIn_refl _, rotOrIn_refl _⟩
  | cup p => exact keyPartsRotOrIn_nil _
  | ident p => exact keyPartsRotOrIn_nil _
  | juxt a b =>
      exact ⟨rotOrIn_append_both (henv a).1 (henv b).1, rotOrIn_append_both (henv a).2.1 (henv b).2.1,
        rotOrIn_nil _⟩
  | mtensor a b =>
      exact ⟨rotOrIn_append_both (henv a).1 (henv b).1, rotOrIn_append_both (henv a).2.1 (henv b).2.1,
        rotOrIn_append_both (henv a).2.2 (henv b).2.2⟩
  | placeCup p a n => exact ⟨(henv a).1, (henv a).1, (henv a).2.2⟩
  | rotate a n => exact keyPartsRotOrIn_ofDisc (henv a).1
  | close a n p => exact keyPartsRotOrIn_ofDisc (henv a).1
  | apply m a => exact keyPartsRotOrIn_ofDisc (rotOrIn_append_both (henv a).2.2 (henv m).2.1)
  | mcomp a b =>
      simp only [nodeDiscKeys, nodeTextKeys]
      split
      · split_ifs
        · exact keyPartsRotOrIn_ofDisc (rotOrIn_mono (List.subset_append_left _ _) (henv a).1)
        · exact keyPartsRotOrIn_ofDisc (rotOrIn_append_both (henv a).2.2 (henv b).2.1)
      · exact keyPartsRotOrIn_ofDisc (rotOrIn_append_both (henv a).2.2 (henv b).2.1)
  | scalar c a => exact henv a
  | bend a n => exact keyPartsRotOrIn_ofDisc (henv a).1
  | transport p w inv => exact keyPartsRotOrIn_nil _
  | detached t w =>
      simp only [nodeDiscKeys, nodeTextKeys]
      split
      · refine keyPartsRotOrIn_ofDisc fun key hk => Or.inr ?_
        simp only [List.mem_append] at hk ⊢
        tauto
      · exact keyPartsRotOrIn_nil _
  | rotMap tR tL j k =>
      exact keyPartsRotOrIn_ofDisc (rotDiscKeysS_rotOrIn hnil happ he (hwire i tR tL j k) envT _ (henv j).1)

theorem discKeysFrom_rotOrIn (legs : ℕ → Option (List Item × List Item)) (penv : ℕ → NodeParts P) :
    ∀ (rest : List ENode) (i : ℕ) (accD : List KeyParts) (accT : List (List PlusVarKey)), r.exprs.drop i = rest →
      accD.length = accT.length → (∀ j, KeyPartsRotOrIn (accT.getD j []) (accD.getD j ⟨[], [], []⟩)) →
      ∀ j, KeyPartsRotOrIn
        ((textKeysFrom Cat r.program (Record.discLeg Cat K r) K (rotTextKeys Cat r.program (r.exprLegs K)) i accT
          rest).getD j [])
        ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K legs
          (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) penv i accD
            rest).getD j ⟨[], [], []⟩)
  | [], _, _, _, _, _, h => h
  | e :: rest, i, accD, accT, hd, hlen, h => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [discKeysFrom, textKeysFrom]
      refine discKeysFrom_rotOrIn legs penv rest (i + 1) _ _ (by rw [← List.drop_drop, hd]; rfl)
        (by simp [hlen]) fun j => ?_
      have hn := nodeDiscKeys_rotOrIn hnil happ hwire legs penv (fun j => accD.getD j ⟨[], [], []⟩)
        (fun j => accT.getD j []) h he
      rcases Nat.lt_trichotomy j accD.length with hj | rfl | hj
      · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hlen ▸ hj)]; exact h j
      · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, hlen,
          List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
        exact hn
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
        exact keyPartsRotOrIn_nil _

/-- **Every key of the disc of the node `root` with the seams is a key `.rot i j o` or a key of the expansion of the
node `root`.** -/
theorem discKeys'_rotOrIn (cands : Bool → List Letter) (root : ℕ) :
    RotOrIn ((textKeysFrom Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
        (rotTextKeys Cat r.program (r.exprLegs K)) 0 [] r.exprs).getD root [])
      (Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root) := by
  rw [textKeysFrom_congr Cat r.program K _ r.exprs (legD := Record.discLeg Cat K r)
    (fun i h j o a => discLeg_eq_runLeg Cat K r i h j o a) 0 [] r.exprs rfl]
  exact (discKeysFrom_rotOrIn hnil happ hwire (r.exprLegs K) _ r.exprs 0 [] [] rfl rfl (fun j => by simp
    [keyPartsRotOrIn_nil]) root).1

end Nodes

end SymPlGH.Paper.Section14Record
