module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNormSites
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeMates
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeUp

/-!
# A node at one place of a tree: its occurrences at the target of the map of the tree are paired (Lemma 14.40, (R3); Lemma 14.22)

Two occurrences of a node `Q` in a list of ports `D` **are paired** by a partner function (`PairPorts`) when they are
one, or the partner of the place of the first letter of the first is the place of the first letter of the second, a
condition `A` holding.

Let the node `q` occur at exactly one place of a tree `t` (`TreeQSite`). The ports of the duals of the items of `t`
carry the occurrences of `q` either at one port, once (a readout leaf, or a crossing whose two sides are then two
places), or at the two sides of one crossing, once each: the letters of one side are paired with the letters of the
other side backwards by the map of `t` (`crossPart`), and the occurrence read at one side is the occurrence read
backwards at the other. So any two occurrences of `q` in these ports are one, or paired by the map of `t`; in the
second case no readout leaf of `t` holds `q` at its concatenations, since no other node of `t` carries `q`
(`treeAvoid_of_treeQFree`). This is `pairPorts_of_treeQSite`, in the form the chains of the occurrences of a node of
the normal form in a box ask for (`hcase_of_treeQSite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **Any two occurrences of `Q` in the ports `D` are one, or paired by `part`** with `A` holding. -/
def PairPorts (Q : ℕ) (D : List (ℕ × Bool)) (A : Prop) (part : ℕ → Option ℕ) : Prop :=
  ∀ (L : List (ℕ × Bool)) (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool) (L' : List (ℕ × Bool))
    (w' : ℕ × Bool) (R' : List (ℕ × Bool)) (kd' : ℕ × Bool),
    D = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    D = L' ++ w' :: R' → kd' ∈ portOccs (Cat.plusProgram ws) Q w' →
    (L = L' ∧ kd = kd') ∨
      (A ∧ part (Cat.pLen ws L + Cat.occPos ws Q kd 0) = some (Cat.pLen ws L' + Cat.occPos ws Q kd' 0))

theorem pLen_app_np (A B : List (ℕ × Bool)) : Cat.pLen ws (A ++ B) = Cat.pLen ws A + Cat.pLen ws B := by
  simp [PlusCatalogue.pLen]

theorem pLen_dualPorts_np (L : List (ℕ × Bool)) : Cat.pLen ws (dualPorts L) = Cat.pLen ws L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e : dualPorts (a :: L) = dualPorts L ++ [(a.1, !a.2)] := by simp [dualPorts]
    rw [e, pLen_app_np, ih]
    simp only [PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [plen_eq, plen_eq]
    dsimp only
    omega

/-- A port carrying an occurrence of `Q` in `D₁ ++ D₂ ++ D₃`, the outer parts carrying none, is a port of `D₂`. -/
theorem locate_mid_np {Q : ℕ} {D₁ D₂ D₃ L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    (h₁ : ∀ w ∈ D₁, portOccs (Cat.plusProgram ws) Q w = []) (h₃ : ∀ w ∈ D₃, portOccs (Cat.plusProgram ws) Q w = [])
    (hD : D₁ ++ D₂ ++ D₃ = L ++ w :: R) (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) :
    ∃ L₂ R₂, D₂ = L₂ ++ w :: R₂ ∧ L = D₁ ++ L₂ := by
  rcases split_ports hD with ⟨R₁, h12, -⟩ | ⟨L₃, h3, -⟩
  · rcases split_ports h12 with ⟨R₀, h1, -⟩ | ⟨L₂, h2, hL⟩
    · exfalso; rw [h₁ w (by rw [h1]; simp)] at hk; simp at hk
    · exact ⟨L₂, R₁, h2, hL⟩
  · exfalso; rw [h₃ w (by rw [h3]; simp)] at hk; simp at hk

theorem PairPorts.free {Q : ℕ} {D : List (ℕ × Bool)} {A : Prop} {part : ℕ → Option ℕ}
    (h : ∀ w ∈ D, portOccs (Cat.plusProgram ws) Q w = []) : PairPorts Cat ws Q D A part := by
  intro L w R kd _ _ _ _ hD hk
  rw [h w (by rw [hD]; simp)] at hk; simp at hk

/-- **Pairs in the middle of a list of ports**, the outer parts carrying no occurrence. -/
theorem PairPorts.mid {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {D₁ D₂ D₃ : List (ℕ × Bool)} {A A' : Prop}
    {part₂ part : ℕ → Option ℕ}
    (h₁ : ∀ w ∈ D₁, portOccs (Cat.plusProgram ws) Q w = []) (h₃ : ∀ w ∈ D₃, portOccs (Cat.plusProgram ws) Q w = [])
    (h : PairPorts Cat ws Q D₂ A part₂) (hA : A → A')
    (hp : ∀ k k', k < Cat.pLen ws D₂ → part₂ k = some k' → part (Cat.pLen ws D₁ + k) = some (Cat.pLen ws D₁ + k')) :
    PairPorts Cat ws Q (D₁ ++ D₂ ++ D₃) A' part := by
  intro L w R kd L' w' R' kd' hD hk hD' hk'
  obtain ⟨L₂, R₂, e₂, rfl⟩ := locate_mid_np h₁ h₃ hD hk
  obtain ⟨L₂', R₂', e₂', rfl⟩ := locate_mid_np h₁ h₃ hD' hk'
  rcases h L₂ w R₂ kd L₂' w' R₂' kd' e₂ hk e₂' hk' with ⟨rfl, rfl⟩ | ⟨hA0, hpt⟩
  · exact .inl ⟨rfl, rfl⟩
  · right
    refine ⟨hA hA0, ?_⟩
    have hlt := (first_place_range (L := L₂) (R := R₂) hk hQ).2
    rw [← e₂] at hlt
    rw [pLen_app_np, pLen_app_np, Nat.add_assoc, Nat.add_assoc]
    exact hp _ _ hlt hpt

/-- **One port carrying `Q` at most once**: every two occurrences are one. -/
theorem PairPorts.one {Q : ℕ} {A₀ C : List (ℕ × Bool)} {w₀ : ℕ × Bool} {A : Prop} {part : ℕ → Option ℕ}
    (hA₀ : ∀ w ∈ A₀, portOccs (Cat.plusProgram ws) Q w = []) (hC : ∀ w ∈ C, portOccs (Cat.plusProgram ws) Q w = [])
    (h1 : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q w₀, ∀ kd' ∈ portOccs (Cat.plusProgram ws) Q w₀, kd = kd') :
    PairPorts Cat ws Q (A₀ ++ w₀ :: C) A part := by
  have loc : ∀ L w R kd, A₀ ++ w₀ :: C = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → L = A₀ ∧ w = w₀ := by
    intro L w R kd hD hk
    have hD' : A₀ ++ [w₀] ++ C = L ++ w :: R := by rw [← hD]; simp
    obtain ⟨L₂, R₂, e, rfl⟩ := locate_mid_np hA₀ hC hD' hk
    cases L₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨by simp, e.1.symm⟩
    | cons _ _ => simp at e
  intro L w R kd L' w' R' kd' hD hk hD' hk'
  obtain ⟨rfl, rfl⟩ := loc L w R kd hD hk
  obtain ⟨rfl, rfl⟩ := loc L' w' R' kd' hD' hk'
  exact .inl ⟨rfl, h1 kd hk kd' hk'⟩

theorem portOccs_one_of_length {Q : ℕ} {Pa : ℕ} (h1 : (portOccs (Cat.plusProgram ws) Q (Pa, false)).length = 1)
    (b : Bool) : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q (Pa, b), ∀ kd' ∈ portOccs (Cat.plusProgram ws) Q (Pa, b),
      kd = kd' := by
  obtain ⟨k0, hk0⟩ := List.length_eq_one_iff.mp h1
  intro kd hk kd' hk'
  cases b
  · rw [hk0, List.mem_singleton] at hk hk'; rw [hk, hk']
  · rw [portOccs_true_eq, hk0] at hk hk'
    rw [List.mem_singleton.mp hk, List.mem_singleton.mp hk']

/-- **The occurrences read at the two sides of a node carrying `Q` once**: their first letters are mirrored. -/
theorem occPos_mirror {Q Pa : ℕ} (h1 : (portOccs (Cat.plusProgram ws) Q (Pa, false)).length = 1)
    (hQ : 0 < Cat.qLen ws Q) {b : Bool} {kd kd' : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q (Pa, b)) (hk' : kd' ∈ portOccs (Cat.plusProgram ws) Q (Pa, !b)) :
    Cat.occPos ws Q kd 0 + Cat.occPos ws Q kd' 0 + 1 = Cat.plen ws (Pa, false) := by
  obtain ⟨k0, hk0⟩ := List.length_eq_one_iff.mp h1
  have hle := occ_le Cat ws (w := (Pa, false)) (kd := k0) (by rw [hk0]; simp)
  have ht : portOccs (Cat.plusProgram ws) Q (Pa, true) =
      [(((Cat.plusProgram ws).word Pa).length - k0.1 - ((Cat.plusProgram ws).word Q).length, !k0.2)] := by
    rw [portOccs_true_eq, hk0]; rfl
  have hW : Cat.plen ws (Pa, false) = ((Cat.plusProgram ws).word Pa).length := plen_eq Cat ws _
  rw [hW] at hle ⊢
  unfold PlusCatalogue.occPos
  unfold PlusCatalogue.qLen at hQ hle ⊢
  cases b
  · simp only [Bool.not_false] at hk'
    rw [hk0, List.mem_singleton] at hk
    rw [ht, List.mem_singleton] at hk'
    rw [hk, hk']
    cases hr : k0.2 <;> simp only [hr, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [Bool.not_true] at hk'
    rw [ht, List.mem_singleton] at hk
    rw [hk0, List.mem_singleton] at hk'
    rw [hk, hk']
    cases hr : k0.2 <;> simp only [hr, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **The two sides of a crossing carrying `Q` once, nothing between them carrying it**, are paired by the map of the
crossing. -/
theorem PairPorts.cross {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {Pa : ℕ} {inv : Bool} {Dc : List (ℕ × Bool)} {A : Prop}
    {n : ℕ} {part : ℕ → Option ℕ}
    (h1 : (portOccs (Cat.plusProgram ws) Q (Pa, false)).length = 1)
    (hc : ∀ w ∈ Dc, portOccs (Cat.plusProgram ws) Q w = []) (hA : A) (hn : Cat.pLen ws Dc = n) :
    PairPorts Cat ws Q ((Pa, !inv) :: (Dc ++ [(Pa, inv)])) A (crossPart (Cat.plen ws (Pa, false)) n part) := by
  have hpl : ∀ b, Cat.plen ws (Pa, b) = Cat.plen ws (Pa, false) := fun b => by rw [plen_eq, plen_eq]
  set W := Cat.plen ws (Pa, false) with hWdef
  have loc : ∀ L w R kd, (Pa, !inv) :: (Dc ++ [(Pa, inv)]) = L ++ w :: R →
      kd ∈ portOccs (Cat.plusProgram ws) Q w →
      (L = [] ∧ w = (Pa, !inv)) ∨ (L = (Pa, !inv) :: Dc ∧ w = (Pa, inv)) := by
    intro L w R kd hD hk
    cases L with
    | nil => simp only [List.nil_append, List.cons.injEq] at hD; exact .inl ⟨rfl, hD.1.symm⟩
    | cons x L₁ =>
      simp only [List.cons_append, List.cons.injEq] at hD
      obtain ⟨rfl, hD⟩ := hD
      have hD' : ([] : List (ℕ × Bool)) ++ Dc ++ [(Pa, inv)] = L₁ ++ w :: R := by rw [← hD]; simp
      rcases split_ports hD' with ⟨R₁, h1', -⟩ | ⟨L₂, h2, hL⟩
      · exfalso; rw [hc w (by simp at h1'; rw [h1']; simp)] at hk; simp at hk
      · cases L₂ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2
          refine .inr ⟨?_, h2.1.symm⟩
          simp at hL; rw [hL]
        | cons _ _ => simp at h2
  intro L w R kd L' w' R' kd' hD hk hD' hk'
  rcases loc L w R kd hD hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases loc L' w' R' kd' hD' hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, portOccs_one_of_length h1 _ kd hk kd' hk'⟩
  · right
    refine ⟨hA, ?_⟩
    have hm := occPos_mirror h1 hQ hk (by simpa using hk')
    have hlt : Cat.occPos ws Q kd 0 < W := by
      have := runOccPos_lt Cat ws Q hk hQ; rw [hpl] at this; exact this
    have e0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
    have e1 : Cat.pLen ws ((Pa, !inv) :: Dc) = W + n := by
      rw [pLen_cons, hpl, hn]
    rw [e0, e1, Nat.zero_add]
    unfold crossPart
    rw [if_pos hlt]
    congr 1
    omega
  · right
    refine ⟨hA, ?_⟩
    have hm := occPos_mirror h1 hQ hk (by simpa using hk')
    have hlt : Cat.occPos ws Q kd 0 < W := by
      have := runOccPos_lt Cat ws Q hk hQ; rw [hpl] at this; exact this
    have e0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
    have e1 : Cat.pLen ws ((Pa, !inv) :: Dc) = W + n := by
      rw [pLen_cons, hpl, hn]
    rw [e0, e1, Nat.zero_add]
    unfold crossPart
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  · exact .inl ⟨rfl, portOccs_one_of_length h1 _ kd hk kd' hk'⟩

/-! ## Readout leaves and trees free of `q` avoid `q` -/

section Avoid

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

theorem nodeOccs_self_np : (0, false) ∈ nodeOccs Cat ws q q := by
  unfold nodeOccs portOccs
  simp [subOcc]

/-- **A node of the program carrying no occurrence of `q`** is not `q`, nor are the nodes it is made of. -/
theorem ne_of_nodeOccs_np {p : ℕ} (h : (nodeOccs Cat ws q p).length = 0) : p ≠ q := by
  rintro rfl
  have := nodeOccs_self_np (Cat := Cat) hFC hB hq
  rw [List.length_eq_zero_iff.mp h] at this; simp at this

theorem nodeOccs_cat_left_np {p a x : ℕ} (hp : p < ws.length) (h : ws.getD p .empty = .cat a x)
    (h0 : (nodeOccs Cat ws q p).length = 0) : (nodeOccs Cat ws q a).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro kd hk
  have := flat_mem_cat_left hFC hB hq hp h hk
  unfold nodeOccs at h0
  rw [List.length_eq_zero_iff.mp h0] at this; simp at this

theorem nodeOccs_cat_right_np {p a x : ℕ} (hp : p < ws.length) (h : ws.getD p .empty = .cat a x)
    (h0 : (nodeOccs Cat ws q p).length = 0) : (nodeOccs Cat ws q x).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro kd hk
  have := flat_mem_cat_right hFC hB hq hp h hk
  unfold nodeOccs at h0
  rw [List.length_eq_zero_iff.mp h0] at this; simp at this

/-- **A readout node carrying no occurrence of `q` avoids `q`.** -/
theorem readoutAvoid_of_free : ∀ (d p : ℕ), (nodeOccs Cat ws q p).length = 0 → ReadoutAvoid ws q d p
  | 0, _, _ => trivial
  | d + 1, p, h => by
    refine ⟨ne_of_nodeOccs_np hFC hB hq h, fun a l x z h1 h2 => ?_⟩
    have hp : p < ws.length := by
      by_contra hp
      rw [List.getD_eq_default _ _ (by omega)] at h1
      cases h1
    have ha : a < ws.length := lt_of_lt_of_le (backward_cat_getD hB hp h1).1 (by omega)
    have h0a := nodeOccs_cat_left_np hFC hB hq hp h1 h
    have h0l := nodeOccs_cat_left_np hFC hB hq ha h2 h0a
    have h0z := nodeOccs_cat_right_np hFC hB hq ha h2 h0a
    exact ⟨ne_of_nodeOccs_np hFC hB hq h0a, ne_of_nodeOccs_np hFC hB hq h0l, readoutAvoid_of_free d z h0z⟩

mutual
/-- **A tree with no occurrence of `q` at its nodes avoids `q`.** -/
theorem treeAvoid_of_treeQFree : ∀ (t : RTree), TreeQFree Cat ws q t → TreeAvoid ws q t
  | .equality cs, h => forestAvoid_of_forestQFree cs h
  | .crossing _ _ _ c, h => treeAvoid_of_treeQFree c h.2
  | .readout _ _ p d, h => readoutAvoid_of_free hFC hB hq d p h
  | .corner _, _ => trivial

theorem forestAvoid_of_forestQFree : ∀ (cs : RForest), ForestQFree Cat ws q cs → ForestAvoid ws q cs
  | .nil, _ => trivial
  | .cons t rest, h => ⟨treeAvoid_of_treeQFree t h.1, forestAvoid_of_forestQFree rest h.2⟩
end

end Avoid

/-! ## The lengths of the ports of the items -/

mutual
/-- **The letters of the ports of the items of a tree** are the places of the target of its map. -/
theorem pLen_ports_itemsT : ∀ (t : RTree) (l : List Item), t.items = some l → WidthOK Cat ws t →
    Cat.pLen ws (Cat.ports ws l) = mapTreeLen Cat ws t
  | .equality cs, l, h, hw => pLen_ports_itemsTF cs l h hw
  | .crossing _ p inv c, l, h, hw => by
    simp only [RTree.items] at h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ports_crossingItems, pLen_app_np, pLen_app_np, pLen_ports_itemsT c l' h' hw.2]
    simp only [PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      mapTreeLen]
    rw [plen_eq, plen_eq]
    rfl
  | .readout _ _ p d, l, h, hw => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      mapTreeLen]
    rw [hw.2]
    rfl
  | .corner _, l, h, _ => by simp [RTree.items] at h

theorem pLen_ports_itemsTF : ∀ (cs : RForest) (l : List Item), cs.items = some l → WidthOKF Cat ws cs →
    Cat.pLen ws (Cat.ports ws l) = mapForestLen Cat ws cs
  | .nil, l, h, _ => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h; rfl
  | .cons t rest, l, h, hw => by
    simp only [RForest.items] at h
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lr, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
    have e : Cat.ports ws (lt ++ lr) = Cat.ports ws lt ++ Cat.ports ws lr := by simp [PlusCatalogue.ports]
    rw [e, pLen_app_np, pLen_ports_itemsT t lt ht hw.1, pLen_ports_itemsTF rest lr hr hw.2]
    simp only [mapForestLen]
    omega
end

/-! ## The pairs at one place of a tree -/

theorem dualPorts_crossing_np (p : ℕ) (inv : Bool) (X : List (ℕ × Bool)) :
    dualPorts ([(Cat.flatAddr ws p, !inv)] ++ X ++ [(Cat.flatAddr ws p, inv)]) =
      (Cat.flatAddr ws p, !inv) :: (dualPorts X ++ [(Cat.flatAddr ws p, inv)]) := by
  simp [dualPorts]

section Pairs

variable {q : ℕ} (hFC : Cat.FlatCat) (hB : Backward ws) (hq : q < ws.length)
  (hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q))
include hFC hB hq hQ

mutual
/-- **The occurrences of a node at one place of a tree are one, or paired by the map of the tree** (see the head of
the file), read at the duals of its items. -/
theorem pairPorts_of_treeQSite : ∀ (t : RTree) (l : List Item), t.items = some l → WidthOK Cat ws t →
    TreeQSite Cat ws q t →
    PairPorts Cat ws (Cat.flatAddr ws q) (dualPorts (Cat.ports ws l)) (TreeAvoid ws q t) (mapTreePart Cat ws t)
  | .equality cs, l, h, hw, hs => pairPorts_of_forestQSite cs l h hw hs
  | .crossing _ p inv c, l, h, hw, hs => by
    simp only [RTree.items] at h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ports_crossingItems, dualPorts_crossing_np]
    have hlen : Cat.pLen ws (dualPorts (Cat.ports ws l')) = mapTreeLen Cat ws c := by
      rw [pLen_dualPorts_np, pLen_ports_itemsT c l' h' hw.2]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact PairPorts.cross hQ h1 (free_dualPorts (ports_free_of_treeQFree c l' h2 h'))
        (treeAvoid_of_treeQFree hFC hB hq c h2) hlen
    · have hp : ∀ v : Bool, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, v) = [] := fun v => by
        rw [portOccs_eq_nil_iff_false]; exact List.length_eq_zero_iff.mp h1
      have e : (Cat.flatAddr ws p, !inv) :: (dualPorts (Cat.ports ws l') ++ [(Cat.flatAddr ws p, inv)]) =
          [(Cat.flatAddr ws p, !inv)] ++ dualPorts (Cat.ports ws l') ++ [(Cat.flatAddr ws p, inv)] := by simp
      rw [e]
      refine PairPorts.mid hQ (fun w hw' => ?_) (fun w hw' => ?_) (pairPorts_of_treeQSite c l' h' hw.2 h2) id
        (fun k k' hk hpk => ?_)
      · simp only [List.mem_singleton] at hw'; subst hw'; exact hp _
      · simp only [List.mem_singleton] at hw'; subst hw'; exact hp _
      · have e1 : Cat.pLen ws [(Cat.flatAddr ws p, !inv)] = Cat.bLam ws p := by
          show _ = Cat.plen ws (Cat.flatAddr ws p, false)
          simp only [PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [plen_eq, plen_eq]
        rw [hlen] at hk
        rw [e1]
        simp only [mapTreePart, crossPart]
        rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hpk]
        simp [Nat.add_comm]
  | .readout _ _ z _, l, h, _, hs => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    have e : dualPorts (Cat.ports ws [Item.node z false]) = [] ++ (Cat.flatAddr ws z, true) :: [] := by
      simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualPorts]
    rw [e]
    exact PairPorts.one (fun w hw => by simp at hw) (fun w hw => by simp at hw) (portOccs_one_of_length hs true)
  | .corner _, _, _, _, hs => hs.elim

theorem pairPorts_of_forestQSite : ∀ (cs : RForest) (l : List Item), cs.items = some l → WidthOKF Cat ws cs →
    ForestQSite Cat ws q cs →
    PairPorts Cat ws (Cat.flatAddr ws q) (dualPorts (Cat.ports ws l)) (ForestAvoid ws q cs) (mapForestPart Cat ws cs)
  | .nil, _, _, _, hs => hs.elim
  | .cons t rest, l, h, hw, hs => by
    simp only [RForest.items] at h
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lr, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
    have e : dualPorts (Cat.ports ws (lt ++ lr)) = dualPorts (Cat.ports ws lr) ++ dualPorts (Cat.ports ws lt) := by
      simp [PlusCatalogue.ports, dualPorts]
    have hlr : Cat.pLen ws (dualPorts (Cat.ports ws lr)) = mapForestLen Cat ws rest := by
      rw [pLen_dualPorts_np, pLen_ports_itemsTF rest lr hr hw.2]
    rw [e]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e' : dualPorts (Cat.ports ws lr) ++ dualPorts (Cat.ports ws lt) =
          dualPorts (Cat.ports ws lr) ++ dualPorts (Cat.ports ws lt) ++ [] := by simp
      rw [e']
      refine PairPorts.mid hQ (free_dualPorts (ports_free_of_forestQFree rest lr h2 hr)) (fun w hw' => by simp at hw')
        (pairPorts_of_treeQSite t lt ht hw.1 h1) (fun ha => ⟨ha, forestAvoid_of_forestQFree hFC hB hq rest h2⟩)
        (fun k k' _ hpk => ?_)
      rw [hlr]
      simp only [mapForestPart]
      rw [if_neg (by omega), Nat.add_sub_cancel_left, hpk]
      simp [Nat.add_comm]
    · have e' : dualPorts (Cat.ports ws lr) ++ dualPorts (Cat.ports ws lt) =
          [] ++ dualPorts (Cat.ports ws lr) ++ dualPorts (Cat.ports ws lt) := by simp
      rw [e']
      refine PairPorts.mid hQ (fun w hw' => by simp at hw') (free_dualPorts (ports_free_of_treeQFree t lt h1 ht))
        (pairPorts_of_forestQSite rest lr hr hw.2 h2) (fun ha => ⟨treeAvoid_of_treeQFree hFC hB hq t h1, ha⟩)
        (fun k k' hk hpk => ?_)
      rw [hlr] at hk
      have e0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
      rw [e0, Nat.zero_add, Nat.zero_add]
      simp only [mapForestPart]
      rw [if_pos hk, hpk]
end

/-- **The occurrences of a node at one place of a tree, at the ports of the duals of its items**, in the form of the
chains of a node of the normal form in a box. -/
theorem hcase_of_treeQSite {t : RTree} (hw : WidthOK Cat ws t) (hs : TreeQSite Cat ws q t) :
    ∀ l, t.items = some l → ∀ L w R' kd L' w' R'' kd',
      Cat.ports ws (dualItems l) = L ++ w :: R' →
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w →
      Cat.ports ws (dualItems l) = L' ++ w' :: R'' →
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w' →
      (L = L' ∧ kd = kd') ∨ (TreeAvoid ws q t ∧
        mapTreePart Cat ws t (Cat.pLen ws L + Cat.occPos ws (Cat.flatAddr ws q) kd 0) =
          some (Cat.pLen ws L' + Cat.occPos ws (Cat.flatAddr ws q) kd' 0)) := by
  intro l hl
  rw [ports_dualItems_of_nodes l (RTree.items_allNodes _ l hl)]
  exact pairPorts_of_treeQSite hFC hB hq hQ t l hl hw hs

end Pairs

end SymPlGH.Paper.Section14Record
