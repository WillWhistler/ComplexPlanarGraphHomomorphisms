module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksSidesMap

/-!
# Occurrences at the target of the map of a tree, carried down or through their mates (Lemma 14.40, (R3); Lemma 14.22)

An occurrence of a node `Q` in a port of a list `F` **stands at a port of `C`** when an occurrence of `Q` in a port of
`C` has its letters at the same places (`PortsAt`). The ports `F` **carry the occurrences down to `C` through mates**
(`PortMapW`) when every occurrence in a port of `F` stands at a port of `C`, or the place of its first letter has a
partner and every occurrence in a port of `F` with its first letter at that partner stands at a port of `C`. Lists of
ports with this property concatenate, when the partners keep the two parts (`PortMapW.append`).

The partners of the places of the target of the map of a tree are places of the target (`mapTreePart_lt`). So when the
ports of the target of the map of a tree carry the occurrences down to `C` through the partners of its places, every
occurrence of the map is chained to one standing at its target, read as `C`: an occurrence at a place with a partner
is chained to one at the partner (`pair_treeMap`), which stands at a port of `C` (`freshRepX_treeMap_mates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **An occurrence at the places `f` stands at a port of `C`.** -/
def PortsAt (Q : ℕ) (C : List (ℕ × Bool)) (f : ℕ → ℕ) : Prop :=
  ∃ L' w' R' kd', C = L' ++ w' :: R' ∧ kd' ∈ portOccs (Cat.plusProgram ws) Q w' ∧
    ∀ p < Cat.qLen ws Q, Cat.pLen ws L' + Cat.occPos ws Q kd' p = f p

variable (Cat ws) in
/-- **The ports `F` carry the occurrences down to the ports `C` through the partners `part`** (see the head of the
file). -/
def PortMapW (Q : ℕ) (F C : List (ℕ × Bool)) (part : ℕ → Option ℕ) : Prop :=
  ∀ L w R kd, F = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
    PortsAt Cat ws Q C (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p) ∨
    (0 < Cat.qLen ws Q ∧ ∃ k', part (Cat.pLen ws L + Cat.occPos ws Q kd 0) = some k' ∧
      ∀ L₂ w₂ R₂ kd₂, F = L₂ ++ w₂ :: R₂ → kd₂ ∈ portOccs (Cat.plusProgram ws) Q w₂ →
        Cat.pLen ws L₂ + Cat.occPos ws Q kd₂ 0 = k' →
        PortsAt Cat ws Q C (fun p => Cat.pLen ws L₂ + Cat.occPos ws Q kd₂ p))

theorem PortMap.toW {Q : ℕ} {F C : List (ℕ × Bool)} (h : PortMap Cat ws Q F C) (part : ℕ → Option ℕ) :
    PortMapW Cat ws Q F C part := fun L w R kd hF hk => by
  obtain ⟨L', w', R', kd', hC, hk', hpos⟩ := h L w R kd hF hk
  exact .inl ⟨L', w', R', kd', hC, hk', hpos⟩

theorem PortsAt.append_left {Q : ℕ} {C₁ : List (ℕ × Bool)} (C₂ : List (ℕ × Bool)) {f : ℕ → ℕ}
    (h : PortsAt Cat ws Q C₁ f) : PortsAt Cat ws Q (C₁ ++ C₂) f := by
  obtain ⟨L', w', R', kd', hC, hk, hpos⟩ := h
  exact ⟨L', w', R' ++ C₂, kd', by rw [hC]; simp, hk, hpos⟩

theorem PortsAt.append_right {Q : ℕ} (C₁ : List (ℕ × Bool)) {C₂ : List (ℕ × Bool)} {f : ℕ → ℕ}
    (h : PortsAt Cat ws Q C₂ f) : PortsAt Cat ws Q (C₁ ++ C₂) (fun p => Cat.pLen ws C₁ + f p) := by
  obtain ⟨L', w', R', kd', hC, hk, hpos⟩ := h
  refine ⟨C₁ ++ L', w', R', kd', by rw [hC]; simp, hk, fun p hp => ?_⟩
  rw [pLen_append, Nat.add_assoc, hpos p hp]

/-- A port of a concatenation is a port of its first part or of its second part. -/
theorem split_ports {F₁ F₂ L R : List (ℕ × Bool)} {w : ℕ × Bool} (h : F₁ ++ F₂ = L ++ w :: R) :
    (∃ R₁, F₁ = L ++ w :: R₁ ∧ R = R₁ ++ F₂) ∨ (∃ L₂, F₂ = L₂ ++ w :: R ∧ L = F₁ ++ L₂) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hB'⟩ | ⟨c', hA', hR⟩
  · exact .inr ⟨a', hB', hL⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hA' hR
      exact .inr ⟨[], by rw [hR]; rfl, by rw [hA']; simp⟩
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      exact .inl ⟨c'', hA', hR⟩

/-- The first letter of an occurrence in a port stands in that port. -/
theorem first_place_range {Q : ℕ} {L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) (hQ : 0 < Cat.qLen ws Q) :
    Cat.pLen ws L ≤ Cat.pLen ws L + Cat.occPos ws Q kd 0 ∧
      Cat.pLen ws L + Cat.occPos ws Q kd 0 < Cat.pLen ws (L ++ w :: R) := by
  have := runOccPos_lt Cat ws Q hk hQ
  rw [pLen_append, pLen_cons]
  omega

/-- **Lists of ports carrying the occurrences down through partners concatenate**, when the partners keep the two
parts. -/
theorem PortMapW.append {Q : ℕ} {F₁ C₁ F₂ C₂ : List (ℕ × Bool)} {part₁ part₂ part : ℕ → Option ℕ}
    (h₁ : PortMapW Cat ws Q F₁ C₁ part₁) (h₂ : PortMapW Cat ws Q F₂ C₂ part₂) (hl : Cat.pLen ws F₁ = Cat.pLen ws C₁)
    (hp₁ : ∀ k k', k < Cat.pLen ws F₁ → part₁ k = some k' → k' < Cat.pLen ws F₁ ∧ part k = some k')
    (hp₂ : ∀ k k', k < Cat.pLen ws F₂ → part₂ k = some k' →
      part (Cat.pLen ws F₁ + k) = some (Cat.pLen ws F₁ + k')) :
    PortMapW Cat ws Q (F₁ ++ F₂) (C₁ ++ C₂) part := by
  intro L w R kd hF hk
  rcases split_ports hF with ⟨R₁, hF₁, -⟩ | ⟨L₂, hF₂, rfl⟩
  · rcases h₁ L w R₁ kd hF₁ hk with hd | ⟨hQ, k', hpart, hall⟩
    · exact .inl (hd.append_left C₂)
    · have hr := first_place_range (L := L) (R := R₁) hk hQ
      rw [← hF₁] at hr
      obtain ⟨hk'lt, hpk⟩ := hp₁ _ _ hr.2 hpart
      refine .inr ⟨hQ, k', hpk, fun L' w' R' kd' hF' hk' he => ?_⟩
      rcases split_ports hF' with ⟨R₁', hF₁', -⟩ | ⟨L₂', hF₂', rfl⟩
      · exact (hall L' w' R₁' kd' hF₁' hk' he).append_left C₂
      · exfalso
        have := (first_place_range (L := F₁ ++ L₂') (R := R') hk' hQ).1
        have e2 : Cat.pLen ws (F₁ ++ L₂') = Cat.pLen ws F₁ + Cat.pLen ws L₂' := pLen_append Cat ws _ _
        omega
  · rcases h₂ L₂ w R kd hF₂ hk with hd | ⟨hQ, k', hpart, hall⟩
    · left
      have := hd.append_right C₁
      rw [← hl] at this
      convert this using 2
      rw [pLen_append, Nat.add_assoc]
    · have hr := first_place_range (L := L₂) (R := R) hk hQ
      rw [← hF₂] at hr
      have hpk := hp₂ _ _ hr.2 hpart
      refine .inr ⟨hQ, Cat.pLen ws F₁ + k', ?_, fun L' w' R' kd' hF' hk' he => ?_⟩
      · rw [pLen_append, Nat.add_assoc]; exact hpk
      rcases split_ports hF' with ⟨R₁', hF₁', -⟩ | ⟨L₂', hF₂', rfl⟩
      · exfalso
        have := (first_place_range (L := L') (R := R₁') hk' hQ).2
        rw [← hF₁'] at this
        omega
      · rw [pLen_append, Nat.add_assoc] at he
        have := (hall L₂' w' R' kd' hF₂' hk' (by omega)).append_right C₁
        rw [← hl] at this
        convert this using 2
        rw [pLen_append, Nat.add_assoc]

/-- Partners that agree on the places of the ports carry the same occurrences. -/
theorem PortMapW.congr_part {Q : ℕ} {F C : List (ℕ × Bool)} {part part' : ℕ → Option ℕ}
    (h : PortMapW Cat ws Q F C part) (hp : ∀ k, k < Cat.pLen ws F → part k = part' k) :
    PortMapW Cat ws Q F C part' := by
  intro L w R kd hF hk
  rcases h L w R kd hF hk with hd | ⟨hQ, k', hpart, hall⟩
  · exact .inl hd
  · have hr := first_place_range (L := L) (R := R) hk hQ
    rw [← hF] at hr
    exact .inr ⟨hQ, k', by rw [← hp _ hr.2]; exact hpart, hall⟩

/-! ## The partners of the places of the target of the map of a tree -/

theorem readoutPart_lt : ∀ (d p k k' : ℕ), k < readoutLen Cat ws d p → readoutPart Cat ws d p k = some k' →
    k' < readoutLen Cat ws d p
  | 0, _, _, _, _, h => by simp [readoutPart] at h
  | d + 1, p, k, k', hk, h => by
    simp only [readoutPart, readoutLen] at h hk ⊢
    split at h
    · next x z hxz =>
      rw [hxz] at hk
      simp only at hk
      split at h
      · cases h; omega
      split at h
      · obtain ⟨k'', h'', rfl⟩ := Option.map_eq_some_iff.mp h
        have := readoutPart_lt d z (k - Cat.bLam ws x) k'' (by omega) h''
        omega
      · cases h; omega
    · cases h

mutual
theorem mapTreePart_lt : ∀ (t : RTree) (k k' : ℕ), k < mapTreeLen Cat ws t → mapTreePart Cat ws t k = some k' →
    k' < mapTreeLen Cat ws t
  | .equality cs, k, k', hk, h => mapForestPart_lt cs k k' hk h
  | .crossing _ p _ c, k, k', hk, h => by
    simp only [mapTreePart, mapTreeLen, crossPart] at h hk ⊢
    split at h
    · cases h; omega
    split at h
    · obtain ⟨k'', h'', rfl⟩ := Option.map_eq_some_iff.mp h
      have := mapTreePart_lt c (k - Cat.bLam ws p) k'' (by omega) h''
      omega
    · cases h; omega
  | .readout _ _ p d, k, k', hk, h => readoutPart_lt d p k k' hk h
  | .corner _, _, _, _, h => by simp [mapTreePart] at h

theorem mapForestPart_lt : ∀ (cs : RForest) (k k' : ℕ), k < mapForestLen Cat ws cs →
    mapForestPart Cat ws cs k = some k' → k' < mapForestLen Cat ws cs
  | .nil, _, _, _, h => by simp [mapForestPart] at h
  | .cons t rest, k, k', hk, h => by
    simp only [mapForestPart, mapForestLen] at h hk ⊢
    split at h
    · next hlt =>
      have := mapForestPart_lt rest k k' hlt h
      omega
    · obtain ⟨k'', h'', rfl⟩ := Option.map_eq_some_iff.mp h
      have := mapTreePart_lt t (k - mapForestLen Cat ws rest) k'' (by omega) h''
      omega
end

/-! ## Every occurrence of the map of a tree chained to one standing at its target -/

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

/-- **Every occurrence of the map of a tree is chained to one standing at its target, read as `C`**, when the ports of
the target carry the occurrences down to `C` through the partners of their places. -/
theorem freshRepX_treeMap_mates (hQl : 0 < Cat.qLen ws Q) {i : ℕ} {s : Bool}
    (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) {t : RTree} {j : ℕ} {e : CExpr P.R.signature} {j' : ℕ}
    (htm : Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j')) (hok : TreeOK Cat ws s t)
    {Q' : ℕ → ℕ → Word → Word → Prop} (hblk : Blk Cat ws Q' e) {C : List (ℕ × Bool)}
    (hW : PortMapW Cat ws Q (mapTreePorts Cat ws s t) C (mapTreePart Cat ws t)) :
    FreshRepX Cat ws e C Q := by
  intro B hB
  obtain ⟨L, w, R, kd, TB, ⟨hF, hk, hTB, hlet⟩, hc⟩ := freshRepX_treeMap hQ hQl hcol htm hok hblk B hB
  rcases hW L w R kd hF hk with ⟨L', w', R', kd', hC, hk', hpos⟩ | ⟨-, k', hpart, hall⟩
  · exact ⟨L', w', R', kd', TB, ⟨hC, hk', hTB, fun p hp => by rw [hpos p hp]; exact hlet p hp⟩, hc⟩
  · have hx := hlet 0 hQl
    have hklt : Cat.pLen ws L + Cat.occPos ws Q kd 0 < mapTreeLen Cat ws t := by
      have h1 := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨π, -, -, hlen, -⟩ := mapSpec_treeMap i s hcol t j e j' htm hok 0
      rw [length_tgtL, hlen] at h1
      exact h1
    obtain ⟨TB', hTB', hx', hc'⟩ := pair_treeMap hQ hcol htm hok 0 hklt hpart hTB hQl hx
    obtain ⟨L₂, w₂, R₂, kd₂, hF₂, hk₂, he₂, hlet₂⟩ :=
      (sideTied_treeMap hQ i s hcol t j e j' htm hok 0).1 TB' 0 k' hTB' hQl hx'
    obtain ⟨L₃, w₃, R₃, kd₃, hC, hk₃, hpos⟩ := hall L₂ w₂ R₂ kd₂ hF₂ hk₂ he₂.symm
    exact ⟨L₃, w₃, R₃, kd₃, TB', ⟨hC, hk₃, hTB', fun p hp => by rw [hpos p hp]; exact hlet₂ p hp⟩,
      hc.trans _ _ _ hc'⟩

end SymPlGH.Paper.Section14Record
