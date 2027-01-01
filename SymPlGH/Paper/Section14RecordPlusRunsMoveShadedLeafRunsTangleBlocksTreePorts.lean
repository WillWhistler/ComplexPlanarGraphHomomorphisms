module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeMates
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusReadoutNodeShape

/-!
# The ports of the map of a tree carry the occurrences down to the ports of its items (Lemma 14.40, (R3); Lemma 14.22)

A listed readout with `d + 1` absorbed crossings sits on a node `X^∨ Z X` written `cat (cat L Z) X` where one of `L`,
`X` is the dual of the other (`ReadoutCatShape`). Then every occurrence of a node of the program in a port of the
target of its map (`readoutPorts`) is an occurrence in the dual port of the readout node, moved by the letters of the
ports before it, or it is the node `X = L^∨` itself in the last port, whose first letter is paired with the last
letter of the first port, where every occurrence is one in the dual port of the readout node (`readout_inside`), when
the flattening keeps the occurrences of concatenations and duals (`PlusCatalogue.FlatCat`). So the ports of the
target of the map of a tree carry the occurrences down to the ports of the duals of its items through the partners of
their places (`portMap_mapTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **A port with one occurrence for every occurrence of a list of ports**, moved by the letters before it. -/
theorem portMap_one {Q : ℕ} {A : List (ℕ × Bool)} {w₀ : ℕ × Bool}
    (h : ∀ L w R kd, A = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
      (Cat.pLen ws L + kd.1, kd.2) ∈ portOccs (Cat.plusProgram ws) Q w₀) : PortMap Cat ws Q A [w₀] := by
  intro L w R kd hA hk
  refine ⟨[], w₀, [], _, rfl, h L w R kd hA hk, fun p _ => ?_⟩
  simp only [PlusCatalogue.occPos, PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
  split <;> omega

theorem PortMap.dead {Q : ℕ} {A B : List (ℕ × Bool)} (h : ∀ w ∈ A, portOccs (Cat.plusProgram ws) Q w = []) :
    PortMap Cat ws Q A B := by
  intro L w R kd hA hk
  rw [h w (by rw [hA]; simp)] at hk
  simp at hk

/-! ## Occurrences in concatenations and duals of the flattened program -/

theorem backward_cat_getD {p a b : ℕ} (hB : Backward ws) (hp : p < ws.length) (h : ws.getD p .empty = .cat a b) :
    a < p ∧ b < p := by
  have := hB p hp
  rw [List.getD_eq_getElem _ _ hp] at h
  rw [h] at this; exact this

theorem backward_dual_getD {p a : ℕ} (hB : Backward ws) (hp : p < ws.length) (h : ws.getD p .empty = .dual a) :
    a < p := by
  have := hB p hp
  rw [List.getD_eq_getElem _ _ hp] at h
  rw [h] at this; exact this

/-- The letters of the flattened node. -/
abbrev flen' (Cat : PlusCatalogue P) (ws : WordProgram) (q : ℕ) : ℕ :=
  ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length

theorem flen'_eq {q : ℕ} (hq : q < ws.length) : flen' Cat ws q = (Cat.flatW (ws.word q)).length := by
  unfold flen'; rw [Cat.word_flatAddr ws q hq]; rfl

theorem flen'_cat {p a b : ℕ} (hB : Backward ws) (hp : p < ws.length) (h : ws.getD p .empty = .cat a b) :
    flen' Cat ws p = flen' Cat ws a + flen' Cat ws b := by
  obtain ⟨ha, hb⟩ := backward_cat_getD hB hp h
  rw [flen'_eq hp, flen'_eq (by omega), flen'_eq (by omega), cat_facts (ws := ws) h]
  simp [PlusCatalogue.flatW, ha, hb]

theorem flen'_dual {p a : ℕ} (hB : Backward ws) (hp : p < ws.length) (h : ws.getD p .empty = .dual a) :
    flen' Cat ws p = flen' Cat ws a := by
  have ha := backward_dual_getD hB hp h
  rw [flen'_eq hp, flen'_eq (by omega), dual_facts (ws := ws) h]
  simp only [ha, ↓reduceIte, length_flatW_dualWord]

theorem portOccs_flip_true {Q : ℕ} {w : ℕ} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q (w, false)) :
    (((Cat.plusProgram ws).word w).length - kd.1 - ((Cat.plusProgram ws).word Q).length, !kd.2) ∈
      portOccs (Cat.plusProgram ws) Q (w, true) := by
  simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id', List.mem_map] at h ⊢
  exact ⟨kd, h, rfl⟩

theorem portOccs_unflip {Q : ℕ} {w : ℕ} {kd : ℕ × Bool} (h : kd ∈ portOccs (Cat.plusProgram ws) Q (w, true)) :
    ∃ k₀ ∈ portOccs (Cat.plusProgram ws) Q (w, false),
      kd = (((Cat.plusProgram ws).word w).length - k₀.1 - ((Cat.plusProgram ws).word Q).length, !k₀.2) := by
  simp only [portOccs, ↓reduceIte, List.mem_map] at h
  obtain ⟨k₀, hk₀, rfl⟩ := h
  refine ⟨k₀, ?_, rfl⟩
  simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id']
  exact hk₀

section Flat

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

theorem flat_mem_cat_left {i a b : ℕ} (hi : i < ws.length) (h : ws.getD i .empty = .cat a b) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false)) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) := by
  rw [(hFC ws hB i hi q hq).1 a b h]
  simp [hk]

theorem flat_mem_cat_right {i a b : ℕ} (hi : i < ws.length) (h : ws.getD i .empty = .cat a b) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws b, false)) :
    (kd.1 + flen' Cat ws a, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) := by
  rw [(hFC ws hB i hi q hq).1 a b h]
  simp only [List.mem_append, List.mem_map]
  exact .inr ⟨kd, hk, rfl⟩

theorem flat_mem_dual {i j : ℕ} (hi : i < ws.length) (h : ws.getD i .empty = .dual j) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws j, true)) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) := by
  rw [(hFC ws hB i hi q hq).2.1 j h]
  simp [hk]

end Flat

/-! ## The readouts with absorbed crossings -/

/-- **The shape of a readout node with `d` absorbed crossings**: `cat (cat L Z) X` with one of `L`, `X` the dual of
the other, the readout `Z` with `d - 1` absorbed crossings of the same shape. -/
def ReadoutCatShape (ws : WordProgram) : ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, p => p < ws.length ∧ ∃ a l x z, ws.getD p .empty = .cat a x ∧ ws.getD a .empty = .cat l z ∧
      (ws.getD l .empty = .dual x ∨ ws.getD x .empty = .dual l) ∧ ReadoutCatShape ws d z

theorem readoutSplit_of_shape {p a l x z : ℕ} (h1 : ws.getD p .empty = .cat a x) (h2 : ws.getD a .empty = .cat l z) :
    readoutSplit ws p = some (x, z) := by
  unfold readoutSplit; rw [h1]; simp only []; rw [h2]

/-- An occurrence at a place of a single port stands there. -/
theorem portsAt_one {Q a : ℕ} {w₀ : ℕ × Bool} {kd : ℕ × Bool}
    (h : (a + kd.1, kd.2) ∈ portOccs (Cat.plusProgram ws) Q w₀) :
    PortsAt Cat ws Q [w₀] (fun p => a + Cat.occPos ws Q kd p) := by
  refine ⟨[], w₀, [], _, rfl, h, fun p _ => ?_⟩
  simp only [PlusCatalogue.occPos, PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
  split <;> omega

theorem portsAt_single {Q : ℕ} {w₀ : ℕ × Bool} {f : ℕ → ℕ} (h : PortsAt Cat ws Q [w₀] f) :
    ∃ kd' ∈ portOccs (Cat.plusProgram ws) Q w₀, ∀ p < Cat.qLen ws Q, Cat.occPos ws Q kd' p = f p := by
  obtain ⟨L', w', R', kd', hC, hk, hpos⟩ := h
  cases L' with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hC
    obtain ⟨rfl, -⟩ := hC
    exact ⟨kd', hk, fun p hp => by have := hpos p hp; simpa [PlusCatalogue.pLen] using this⟩
  | cons _ _ => simp at hC

/-- The three parts of the ports of a readout with absorbed crossings. -/
theorem ports_three {A L R : List (ℕ × Bool)} {u v w : ℕ × Bool} (hA : u :: (A ++ [v]) = L ++ w :: R) :
    (L = [] ∧ w = u) ∨ (∃ L₁ R₁, L = u :: L₁ ∧ A = L₁ ++ w :: R₁) ∨ (L = u :: A ∧ w = v) := by
  cases L with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hA
    exact .inl ⟨rfl, hA.1.symm⟩
  | cons y L₁ =>
    simp only [List.cons_append, List.cons.injEq] at hA
    obtain ⟨rfl, hA⟩ := hA
    rcases List.append_eq_append_iff.mp hA with ⟨a', ha', hb'⟩ | ⟨c', hc', hd'⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inr (.inr ⟨by simp [ha'], rfl⟩)
      | cons _ _ => simp at hb'
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, List.append_nil] at hd' hc'
        obtain ⟨rfl, -⟩ := hd'
        exact .inr (.inr ⟨by rw [hc'], rfl⟩)
      | cons y' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hd'
        obtain ⟨rfl, -⟩ := hd'
        exact .inr (.inl ⟨L₁, c'', rfl, hc'⟩)

theorem readoutLen_eq_bLam (s : Bool) (k : ℕ) (hB : Backward ws) :
    ∀ (d p : ℕ), ReadoutCatShape ws d p → MapReadoutOK Cat ws s k d p →
      Cat.pLen ws (readoutPorts Cat ws s k d p) = Cat.bLam ws p
  | 0, p, _, hok => by
    simp only [readoutPorts]
    rw [pLen_leafPorts _ (Cat.wl_listed _), hok.1]
  | d + 1, p, hsh, hok => by
    obtain ⟨hp, a, l, x, z, h1, h2, h3, hsh'⟩ := hsh
    obtain ⟨x', z', hxz, hx, hok'⟩ := hok
    rw [readoutSplit_of_shape h1 h2] at hxz
    simp only [Option.some.injEq, Prod.mk.injEq] at hxz
    obtain ⟨rfl, rfl⟩ := hxz
    obtain ⟨hap, hxp⟩ := backward_cat_getD hB hp h1
    have ha : a < ws.length := by omega
    obtain ⟨hla, hza⟩ := backward_cat_getD hB ha h2
    have hl : l < ws.length := by omega
    have ihl := readoutLen_eq_bLam s k hB d z hsh' hok'
    have ep : flen' Cat ws p = flen' Cat ws a + flen' Cat ws x := flen'_cat hB hp h1
    have ea : flen' Cat ws a = flen' Cat ws l + flen' Cat ws z := flen'_cat hB ha h2
    have el : flen' Cat ws l = flen' Cat ws x := by
      rcases h3 with h3 | h3
      · exact flen'_dual hB hl h3
      · exact (flen'_dual hB hx h3).symm
    have hbl : ∀ y, Cat.bLam ws y = flen' Cat ws y := fun y => rfl
    have hpx : ∀ b, Cat.plen ws (Cat.flatAddr ws x, b) = flen' Cat ws x := fun b => plen_flat_bLam x b
    have hports : readoutPorts Cat ws s k (d + 1) p = (Cat.flatAddr ws x, true) ::
        (readoutPorts Cat ws s k d z ++ [(Cat.flatAddr ws x, false)]) := by
      simp only [readoutPorts, readoutSplit_of_shape h1 h2]
    rw [hbl] at ihl
    rw [hports, pLen_cons, pLen_append, ihl, pLen_cons, hpx, hpx, hbl]
    simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil]
    omega

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

/-- **The ports of a readout with absorbed crossings carry its occurrences into the dual port of its node, or through
the partners of their places** (see the head of the file). -/
theorem readout_inside (s : Bool) (k : ℕ) : ∀ (d p : ℕ), ReadoutCatShape ws d p → MapReadoutOK Cat ws s k d p →
    PortMapW Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k d p) [(Cat.flatAddr ws p, true)]
      (readoutPart Cat ws d p)
  | 0, p, _, hok => by
    intro L w R kd hA hk
    simp only [readoutPorts] at hA
    have hw : w ∈ (Cat.wl (Cat.readoutWire s k)).map fun a => (Cat.leafAddr ws a, false) := by rw [hA]; simp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have hlt : Cat.flatAddr ws q < Cat.n0 ws := Cat.flatAddr_lt ws q hq
    rw [portOccs_leaf_plus (Cat.wl_listed _ a ha) hlt] at hk
    simp at hk
  | d + 1, p, hsh, hok => by
    have hlen := readoutLen_eq_bLam s k hB (d + 1) p hsh hok
    obtain ⟨hp, a, l, x, z, h1, h2, h3, hsh'⟩ := hsh
    obtain ⟨x', z', hxz, hx, hok'⟩ := hok
    rw [readoutSplit_of_shape h1 h2] at hxz
    simp only [Option.some.injEq, Prod.mk.injEq] at hxz
    obtain ⟨rfl, rfl⟩ := hxz
    obtain ⟨hap, hxp⟩ := backward_cat_getD hB hp h1
    have ha : a < ws.length := by omega
    obtain ⟨hla, hza⟩ := backward_cat_getD hB ha h2
    have hl : l < ws.length := by omega
    have ihW := readout_inside s k d z hsh' hok'
    have ihl := readoutLen_eq_bLam s k hB d z hsh' hok'
    have ep : flen' Cat ws p = flen' Cat ws a + flen' Cat ws x := flen'_cat hB hp h1
    have ea : flen' Cat ws a = flen' Cat ws l + flen' Cat ws z := flen'_cat hB ha h2
    have el : flen' Cat ws l = flen' Cat ws x := by
      rcases h3 with h3 | h3
      · exact flen'_dual hB hl h3
      · exact (flen'_dual hB hx h3).symm
    have hbl : ∀ y, Cat.bLam ws y = flen' Cat ws y := fun y => rfl
    have hpx : ∀ b, Cat.plen ws (Cat.flatAddr ws x, b) = flen' Cat ws x := fun b => plen_flat_bLam x b
    have hrl : readoutLen Cat ws d z = flen' Cat ws z := by rw [← pLen_readoutPorts s k d z hok', ihl]; rfl
    have hports : readoutPorts Cat ws s k (d + 1) p = (Cat.flatAddr ws x, true) ::
        (readoutPorts Cat ws s k d z ++ [(Cat.flatAddr ws x, false)]) := by
      simp only [readoutPorts, readoutSplit_of_shape h1 h2]
    have hQx : ∀ {w' : ℕ} {kd' : ℕ × Bool},
        kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (w', false) →
        kd'.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length ≤ ((Cat.plusProgram ws).word w').length :=
      fun h => by
        have := occ_le Cat ws h
        simpa [PlusCatalogue.qLen, plen_eq] using this
    -- the three kinds of ports, carried into the dual port of the node
    have hF : ∀ kd : ℕ × Bool, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true) →
        (0 + kd.1, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true) := by
      intro kd hk
      obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hk
      have hb := hQx hk₀
      have h₂ := portOccs_flip_true (flat_mem_cat_right hFC hB hq hp h1 hk₀)
      convert h₂ using 2
      simp only [flen'] at ep hb ⊢
      omega
    have hM : ∀ kd : ℕ × Bool, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, true) →
        (flen' Cat ws x + kd.1, kd.2) ∈
          portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true) := by
      intro kd hk
      obtain ⟨k₀, hk₀, hke⟩ := portOccs_unflip hk
      have hb := hQx hk₀
      have h₂ := portOccs_flip_true
        (flat_mem_cat_left hFC hB hq hp h1 (flat_mem_cat_right hFC hB hq ha h2 hk₀))
      convert h₂ using 2
      · have := congrArg Prod.fst hke
        simp only [flen'] at ep ea el hb this ⊢
        omega
      · have := congrArg Prod.snd hke
        simpa using this
    have hL : ∀ kd : ℕ × Bool, (kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, false) ∧
          ws.getD l .empty = .dual x) ∨
        kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws l, true) →
        (flen' Cat ws x + flen' Cat ws z + kd.1, kd.2) ∈
          portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true) := by
      rintro kd (⟨hk, h3'⟩ | hk)
      · have hb := hQx hk
        have h₂ := portOccs_flip_true (flat_mem_cat_left hFC hB hq hp h1
          (flat_mem_cat_left hFC hB hq ha h2 (flat_mem_dual hFC hB hq hl h3' (portOccs_flip_true hk))))
        convert h₂ using 2
        · simp only [flen'] at ep ea el hb ⊢
          omega
        · simp
      · obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hk
        have hb := hQx hk₀
        have h₂ := portOccs_flip_true (flat_mem_cat_left hFC hB hq hp h1 (flat_mem_cat_left hFC hB hq ha h2 hk₀))
        convert h₂ using 2
        simp only [flen'] at ep ea el hb ⊢
        omega
    have hpart : ∀ j, flen' Cat ws x ≤ j → j < flen' Cat ws x + flen' Cat ws z →
        readoutPart Cat ws (d + 1) p j = (readoutPart Cat ws d z (j - flen' Cat ws x)).map (· + flen' Cat ws x) := by
      intro j hj1 hj2
      simp only [readoutPart, readoutSplit_of_shape h1 h2, hbl, hrl]
      rw [if_neg (by omega), if_pos (by omega)]
    have hpart₂ : ∀ j, flen' Cat ws x + flen' Cat ws z ≤ j →
        readoutPart Cat ws (d + 1) p j = some (2 * flen' Cat ws x + flen' Cat ws z - 1 - j) := by
      intro j hj
      simp only [readoutPart, readoutSplit_of_shape h1 h2, hbl, hrl]
      rw [if_neg (by omega), if_neg (by omega)]
    have hp1 : Cat.pLen ws [(Cat.flatAddr ws x, true)] = flen' Cat ws x := by
      rw [pLen_cons, hpx]; simp [PlusCatalogue.pLen]
    have hpz : Cat.pLen ws (readoutPorts Cat ws s k d z) = flen' Cat ws z := ihl
    have hp0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
    -- the places of the first letters in the three parts
    have hfirst : ∀ L w R kd, readoutPorts Cat ws s k (d + 1) p = L ++ w :: R →
        kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w → 0 < Cat.qLen ws (Cat.flatAddr ws q) →
        (L = [] ∧ Cat.pLen ws L + Cat.occPos ws (Cat.flatAddr ws q) kd 0 < flen' Cat ws x) ∨
        (flen' Cat ws x ≤ Cat.pLen ws L + Cat.occPos ws (Cat.flatAddr ws q) kd 0 ∧
          ∃ L₁ R₁, L = (Cat.flatAddr ws x, true) :: L₁ ∧ readoutPorts Cat ws s k d z = L₁ ++ w :: R₁) ∨
        (flen' Cat ws x + flen' Cat ws z ≤ Cat.pLen ws L + Cat.occPos ws (Cat.flatAddr ws q) kd 0 ∧
          L = (Cat.flatAddr ws x, true) :: readoutPorts Cat ws s k d z ∧ w = (Cat.flatAddr ws x, false)) := by
      intro L w R kd hA hk hQ
      have hr := first_place_range (L := L) (R := R) hk hQ
      rw [hports] at hA
      rcases ports_three hA with ⟨rfl, rfl⟩ | ⟨L₁, R₁, rfl, hA₁⟩ | ⟨rfl, rfl⟩
      · refine .inl ⟨rfl, ?_⟩
        have := runOccPos_lt Cat ws (Cat.flatAddr ws q) hk hQ
        rw [hpx] at this; rw [hp0]; omega
      · refine .inr (.inl ⟨?_, L₁, R₁, rfl, hA₁⟩)
        have := hr.1; rw [pLen_cons, hpx] at this ⊢; omega
      · refine .inr (.inr ⟨?_, rfl, rfl⟩)
        have := hr.1; rw [pLen_cons, hpz, hpx] at this ⊢; omega
    have hmid : ∀ {L₁ : List (ℕ × Bool)} {f : ℕ → ℕ},
        PortsAt Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws z, true)] f →
        PortsAt Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws p, true)] (fun p' => flen' Cat ws x + f p') := by
      intro L₁ f h
      obtain ⟨kd', hk', hpos⟩ := portsAt_single h
      obtain ⟨L', w', R', kd'', hC, hk'', hpos'⟩ := portsAt_one (hM kd' hk')
      exact ⟨L', w', R', kd'', hC, hk'', fun p' hp' => by
        have h1 := hpos' p' hp'; have h2 := hpos p' hp'; simp only at h1 h2 ⊢; omega⟩
    intro L w R kd hA hk
    have hA' := hA
    rw [hports] at hA'
    rcases ports_three hA' with ⟨rfl, rfl⟩ | ⟨L₁, R₁, rfl, hA₁⟩ | ⟨rfl, rfl⟩
    · -- the dual of the last crossing, first
      left
      rw [hp0]
      exact portsAt_one (hF kd hk)
    · -- the readout with the other crossings
      rcases ihW L₁ w R₁ kd hA₁ hk with hd | ⟨hQ, k', hk', hall⟩
      · left
        have := hmid (L₁ := L₁) hd
        convert this using 2
        rw [pLen_cons, hpx, Nat.add_assoc]
      · right
        have hr := first_place_range (L := L₁) (R := R₁) hk hQ
        rw [← hA₁, hpz] at hr
        have hk'lt := readoutPart_lt d z _ k' (by rw [hrl]; exact hr.2) hk'
        rw [hrl] at hk'lt
        refine ⟨hQ, k' + flen' Cat ws x, ?_, fun L₂ w₂ R₂ kd₂ hA₂ hk₂ he => ?_⟩
        · rw [pLen_cons, hpx, hpart _ (by omega) (by omega)]
          rw [show flen' Cat ws x + Cat.pLen ws L₁ + Cat.occPos ws (Cat.flatAddr ws q) kd 0 - flen' Cat ws x =
            Cat.pLen ws L₁ + Cat.occPos ws (Cat.flatAddr ws q) kd 0 by omega, hk']
          rfl
        rcases hfirst L₂ w₂ R₂ kd₂ hA₂ hk₂ hQ with ⟨-, hlt⟩ | ⟨-, L₂₁, R₂₁, rfl, hA₂₁⟩ | ⟨hge, -, -⟩
        · omega
        · rw [pLen_cons, hpx] at he
          have := hmid (L₁ := L₂₁) (hall L₂₁ w₂ R₂₁ kd₂ hA₂₁ hk₂ (by omega))
          convert this using 2
          rw [pLen_cons, hpx, Nat.add_assoc]
        · omega
    · -- the last crossing
      rcases h3 with h3 | h3
      · left
        have := portsAt_one (hL kd (.inl ⟨hk, h3⟩))
        convert this using 2
        rw [pLen_cons, hpz, hpx]
      · have hxl := backward_dual_getD hB hx h3
        have hkx := hk
        rw [(hFC ws hB x hx q hq).2.1 l h3] at hkx
        rcases List.mem_append.mp hkx with hself | hkl
        · -- the occurrence of `x` itself: through the partner of its first letter
          split at hself
          · next hxq =>
            simp only [List.mem_singleton] at hself
            subst hxq hself
            by_cases hQ : 0 < Cat.qLen ws (Cat.flatAddr ws x)
            · right
              have hqx : Cat.qLen ws (Cat.flatAddr ws x) = flen' Cat ws x := rfl
              refine ⟨hQ, flen' Cat ws x - 1, ?_, fun L₂ w₂ R₂ kd₂ hA₂ hk₂ he => ?_⟩
              · rw [pLen_cons, hpz, hpx, hpart₂ _ (by simp [PlusCatalogue.occPos])]
                simp only [PlusCatalogue.occPos, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Option.some.injEq]
                omega
              rcases hfirst L₂ w₂ R₂ kd₂ hA₂ hk₂ hQ with ⟨rfl, -⟩ | ⟨hge, -⟩ | ⟨hge, -⟩
              · have h' := hA₂
                rw [hports] at h'
                simp only [List.nil_append, List.cons.injEq] at h'
                obtain ⟨rfl, -⟩ := h'
                rw [hp0]
                exact portsAt_one (hF kd₂ hk₂)
              · omega
              · omega
            · left
              have hk1 := hF _ (portOccs_flip_true hk)
              refine ⟨[], _, [], _, rfl, hk1, fun p' hp' => absurd hp' (by omega)⟩
          · simp at hself
        · left
          have := portsAt_one (hL kd (.inr hkl))
          convert this using 2
          rw [pLen_cons, hpz, hpx]

mutual
/-- **The readouts of a tree with absorbed crossings have the shape `cat (cat L Z) X`**, one of `L`, `X` the dual of
the other. -/
def TreeCatShape (ws : WordProgram) : RTree → Prop
  | .equality cs => ForestCatShape ws cs
  | .crossing _ _ _ c => TreeCatShape ws c
  | .readout _ _ p d => ReadoutCatShape ws d p
  | .corner _ => True

/-- The readouts of a forest with absorbed crossings have the shape `cat (cat L Z) X`. -/
def ForestCatShape (ws : WordProgram) : RForest → Prop
  | .nil => True
  | .cons t rest => TreeCatShape ws t ∧ ForestCatShape ws rest
end

mutual
/-- **The ports of the target of the map of a tree carry the occurrences down to the ports of the duals of its
items, or through the partners of their places**, with as many letters. -/
theorem portMap_mapTree (s : Bool) : ∀ (t : RTree) (l : List Item), t.items = some l → TreeOK Cat ws s t →
    TreeCatShape ws t →
    PortMapW Cat ws (Cat.flatAddr ws q) (mapTreePorts Cat ws s t) (Cat.ports ws (dualItems l))
        (mapTreePart Cat ws t) ∧
      Cat.pLen ws (mapTreePorts Cat ws s t) = Cat.pLen ws (Cat.ports ws (dualItems l))
  | .equality cs, l, h, hok, hsh => portMap_mapForest s cs l h hok hsh
  | .crossing _ p inv c, l, h, hok, hsh => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨lc, hlc, rfl⟩ := h
    obtain ⟨ihM, ihL⟩ := portMap_mapTree s c lc hlc hok.2 hsh
    have hcl := pLen_mapTreePorts s c hok.2
    have hlt : ∀ k k', k < Cat.pLen ws (mapTreePorts Cat ws s c) → mapTreePart Cat ws c k = some k' →
        k' < Cat.pLen ws (mapTreePorts Cat ws s c) := fun k k' hk h' => by
      rw [hcl] at hk ⊢; exact mapTreePart_lt c k k' hk h'
    have hbp : ∀ b, Cat.pLen ws [(Cat.flatAddr ws p, b)] = Cat.bLam ws p := fun b => by
      rw [pLen_cons, plen_flat_bLam]; simp [PlusCatalogue.pLen]
    have key : ∀ b : Bool, PortMapW Cat ws (Cat.flatAddr ws q)
        ([(Cat.flatAddr ws p, b)] ++ (mapTreePorts Cat ws s c ++ [(Cat.flatAddr ws p, !b)]))
        ([(Cat.flatAddr ws p, b)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, !b)]))
        (crossPart (Cat.bLam ws p) (mapTreeLen Cat ws c) (mapTreePart Cat ws c)) := fun b =>
      PortMapW.append (part₁ := fun _ => none)
        (part₂ := fun k => if k < mapTreeLen Cat ws c then mapTreePart Cat ws c k else none) ((PortMap.refl _ _).toW _)
        (PortMapW.append (part₂ := fun _ => none) ihM ((PortMap.refl _ _).toW _) ihL
          (fun k k' hk h' => ⟨hlt k k' hk h', by rw [hcl] at hk; simp only [if_pos hk]; exact h'⟩)
          (fun _ _ _ h' => by cases h')) rfl
        (fun _ _ _ h' => by cases h')
        (fun k k' hk h' => by
          split at h'
          · next hkc =>
            rw [hbp, crossPart, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, h']
            simp only [Option.map_some]; congr 1; omega
          · cases h')
    cases inv
    · have e : Cat.ports ws (dualItems (Item.node p true :: lc ++ [Item.node p false])) =
          [(Cat.flatAddr ws p, true)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, false)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [Bool.false_eq_true, ↓reduceIte, mapTreePorts, mapTreePart, e]
      refine ⟨key true, ?_⟩
      rw [pLen_cons, pLen_append, ihL, ← pLen_append]; rfl
    · have e : Cat.ports ws (dualItems (Item.node p false :: lc ++ [Item.node p true])) =
          [(Cat.flatAddr ws p, false)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, true)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [↓reduceIte, mapTreePorts, mapTreePart, e]
      refine ⟨key false, ?_⟩
      rw [pLen_cons, pLen_append, ihL, ← pLen_append]; rfl
  | .readout _ k p d, l, h, hok, hsh => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    have h1 := readoutLen_eq_bLam s k hB d p hsh hok
    have e : Cat.ports ws (dualItems [Item.node p false]) = [(Cat.flatAddr ws p, true)] := by
      simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    simp only [mapTreePorts, mapTreePart, e]
    refine ⟨readout_inside hFC hB hq s k d p hsh hok, ?_⟩
    rw [h1, pLen_cons, plen_flat_bLam]; simp [PlusCatalogue.pLen]
  | .corner _, l, h, _, _ => by simp [RTree.items] at h

theorem portMap_mapForest (s : Bool) : ∀ (cs : RForest) (l : List Item), cs.items = some l → ForestOK Cat ws s cs →
    ForestCatShape ws cs →
    PortMapW Cat ws (Cat.flatAddr ws q) (mapForestPorts Cat ws s cs) (Cat.ports ws (dualItems l))
        (mapForestPart Cat ws cs) ∧
      Cat.pLen ws (mapForestPorts Cat ws s cs) = Cat.pLen ws (Cat.ports ws (dualItems l))
  | .nil, l, h, _, _ => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h
    exact ⟨(PortMap.refl _ _).toW _, rfl⟩
  | .cons t .nil, l, h, hok, hsh => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h
    obtain ⟨lt, hlt, rfl⟩ := h
    rw [List.append_nil]
    obtain ⟨hM, hL⟩ := portMap_mapTree s t lt hlt hok.1 hsh.1
    refine ⟨hM.congr_part fun k _ => ?_, hL⟩
    simp [mapForestPart, mapForestLen]
  | .cons t (.cons t' r'), l, h, hok, hsh => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨lt, hlt, lr, hlr, rfl⟩ := h
    have hlr' : (RForest.cons t' r').items = some lr := by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr
    obtain ⟨hR, hRl⟩ := portMap_mapForest s (.cons t' r') lr hlr' hok.2 hsh.2
    obtain ⟨hT, hTl⟩ := portMap_mapTree s t lt hlt hok.1 hsh.1
    have hrl := pLen_mapForestPorts s (.cons t' r') hok.2
    have e : Cat.ports ws (dualItems (lt ++ lr)) = Cat.ports ws (dualItems lr) ++ Cat.ports ws (dualItems lt) := by
      simp [dualItems, PlusCatalogue.ports, List.flatMap_append]
    simp only [mapForestPorts, e]
    refine ⟨PortMapW.append hR hT hRl (fun k k' hk h' => ?_) (fun k k' hk h' => ?_), ?_⟩
    · rw [hrl] at hk
      refine ⟨by rw [hrl]; exact mapForestPart_lt _ k k' hk h', ?_⟩
      simp only [mapForestPart]
      rw [if_pos hk]; exact h'
    · simp only [mapForestPart]
      rw [hrl, if_neg (by omega), Nat.add_sub_cancel_left, h']
      simp only [Option.map_some]; congr 1; omega
    · rw [pLen_append, pLen_append, hRl, hTl]
end

omit hFC hB hq in
theorem readoutCatShape_of_node : ∀ (d p : ℕ), ReadoutNodeShape ws d p → ReadoutCatShape ws d p
  | 0, _, _ => trivial
  | d + 1, _, ⟨hp, a, l, x, z, _, _, _, _, h1, h2, h3, h4⟩ =>
    ⟨hp, a, l, x, z, h1, h2, h3, readoutCatShape_of_node d z h4⟩

omit hFC hB hq in
mutual
/-- **The readouts of a tree whose readout leaves have the node shape have the shape `cat (cat L Z) X`.** -/
theorem treeCatShape_of_nodeShape : ∀ (t : RTree), t.ReadoutsNodeShape ws → TreeCatShape ws t
  | .equality cs, h => forestCatShape_of_nodeShape cs fun o ho => h o (by simpa [RTree.readoutLeaves] using ho)
  | .crossing _ _ _ c, h => treeCatShape_of_nodeShape c fun o ho => h o (by simpa [RTree.readoutLeaves] using ho)
  | .readout key k p d, h => readoutCatShape_of_node d p (h (key, k, p, d) (by simp [RTree.readoutLeaves]))
  | .corner _, _ => trivial

theorem forestCatShape_of_nodeShape : ∀ (cs : RForest),
    (∀ o ∈ cs.readoutLeaves, ReadoutNodeShape ws o.2.2.2 o.2.2.1) → ForestCatShape ws cs
  | .nil, _ => trivial
  | .cons t rest, h => ⟨treeCatShape_of_nodeShape t fun o ho => h o (by simp [RForest.readoutLeaves, ho]),
      forestCatShape_of_nodeShape rest fun o ho => h o (by simp [RForest.readoutLeaves, ho])⟩
end

end SymPlGH.Paper.Section14Record
