module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreePorts

/-!
# Occurrences at paired places of the target of the map of a tree come from both sides (Lemma 14.40, (R3); Lemma 14.22)

An occurrence of `Q` in a port of `F` or `C` **covers** a place when one of its letters stands there (`Covers`). At a
place, **the occurrences cross** between `F` and `C` when every occurrence of one list covering it stands at a port of
the other list at the same places (`LiftCrossOK`). The places of `C` where an occurrence has its first letter are
`HasFirst`. **The occurrences cross at paired first letters** (`PairLift`) when at two places paired by `part`, each
the place of the first letter of an occurrence in `C`, the occurrences cross. The property concatenates when the
partners keep the parts (`PairLift.append`), and holds around a middle part between two equal lists of ports when the
partners of their places are again there (`PairLift.sandwich`).

For a listed readout with absorbed crossings on a node `cat (cat L Z) X` with one of `L`, `X` the dual of the other,
an occurrence of the node or of `cat L Z` in the dual port of the node is the only occurrence of that node there, so two
occurrences at paired first letters are of a smaller node; those cross in the dual of the last crossing, in the readout
with the other crossings and in the last crossing, except an occurrence of the dual node itself, which has no
occurrence at the partner place (`pairLift_readout`). So the ports of the target of the map of a tree and the ports of
the duals of its items cross at paired first letters (`pairLift_mapTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **An occurrence covers a place**: one of its letters stands there. -/
def Covers (Q : ℕ) (L : List (ℕ × Bool)) (kd : ℕ × Bool) (k : ℕ) : Prop :=
  ∃ i < Cat.qLen ws Q, Cat.pLen ws L + Cat.occPos ws Q kd i = k

variable (Cat ws) in
/-- **The occurrences cross at a place** between the ports `F` and `C` (see the head of the file). -/
def LiftCrossOK (Q : ℕ) (F C : List (ℕ × Bool)) (k : ℕ) : Prop :=
  (∀ L w R kd, F = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → Covers Cat ws Q L kd k →
    PortsAt Cat ws Q C (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p)) ∧
  (∀ L w R kd, C = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → Covers Cat ws Q L kd k →
    PortsAt Cat ws Q F (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p))

variable (Cat ws) in
/-- **The place of the first letter of an occurrence in a port of `C`.** -/
def HasFirst (Q : ℕ) (C : List (ℕ × Bool)) (k : ℕ) : Prop :=
  ∃ L w R kd, C = L ++ w :: R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q w ∧ Cat.pLen ws L + Cat.occPos ws Q kd 0 = k

variable (Cat ws) in
/-- **The occurrences cross at paired first letters** (see the head of the file). -/
def PairLift (Q : ℕ) (F C : List (ℕ × Bool)) (part : ℕ → Option ℕ) : Prop :=
  ∀ k k', k < Cat.pLen ws F → part k = some k' → HasFirst Cat ws Q C k → HasFirst Cat ws Q C k' →
    LiftCrossOK Cat ws Q F C k ∧ LiftCrossOK Cat ws Q F C k'

theorem covers_range {Q : ℕ} {L : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool} {k : ℕ}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) (h : Covers Cat ws Q L kd k) :
    Cat.pLen ws L ≤ k ∧ k < Cat.pLen ws L + Cat.plen ws w := by
  obtain ⟨i, hi, rfl⟩ := h
  have := runOccPos_lt Cat ws Q hk hi
  omega

/-! ## Concatenations -/

theorem PortsAt.shift_left {Q : ℕ} {C₁ : List (ℕ × Bool)} (C₂ : List (ℕ × Bool)) {f : ℕ → ℕ}
    (h : PortsAt Cat ws Q C₁ f) : PortsAt Cat ws Q (C₁ ++ C₂) f := h.append_left C₂

theorem LiftCrossOK.append_left {Q : ℕ} {F₁ C₁ : List (ℕ × Bool)} (F₂ C₂ : List (ℕ × Bool)) {k : ℕ}
    (h : LiftCrossOK Cat ws Q F₁ C₁ k) (hk : k < Cat.pLen ws F₁) (hl : Cat.pLen ws F₁ = Cat.pLen ws C₁) :
    LiftCrossOK Cat ws Q (F₁ ++ F₂) (C₁ ++ C₂) k := by
  refine ⟨fun L w R kd hF hkd hc => ?_, fun L w R kd hC hkd hc => ?_⟩
  · rcases split_ports hF with ⟨R₁, hF₁, -⟩ | ⟨L₂, hF₂, rfl⟩
    · exact (h.1 L w R₁ kd hF₁ hkd hc).append_left C₂
    · have := (covers_range hkd hc).1; rw [pLen_append] at this; omega
  · rcases split_ports hC with ⟨R₁, hC₁, -⟩ | ⟨L₂, hC₂, rfl⟩
    · exact (h.2 L w R₁ kd hC₁ hkd hc).append_left F₂
    · have := (covers_range hkd hc).1; rw [pLen_append] at this; omega

theorem covers_shift {Q : ℕ} {L : List (ℕ × Bool)} (A : List (ℕ × Bool)) {kd : ℕ × Bool} {k : ℕ}
    (h : Covers Cat ws Q (A ++ L) kd (Cat.pLen ws A + k)) : Covers Cat ws Q L kd k := by
  obtain ⟨i, hi, he⟩ := h
  rw [pLen_append] at he
  exact ⟨i, hi, by omega⟩

theorem LiftCrossOK.append_right {Q : ℕ} (F₁ C₁ : List (ℕ × Bool)) {F₂ C₂ : List (ℕ × Bool)} {k : ℕ}
    (h : LiftCrossOK Cat ws Q F₂ C₂ k) (hl : Cat.pLen ws F₁ = Cat.pLen ws C₁) :
    LiftCrossOK Cat ws Q (F₁ ++ F₂) (C₁ ++ C₂) (Cat.pLen ws F₁ + k) := by
  refine ⟨fun L w R kd hF hkd hc => ?_, fun L w R kd hC hkd hc => ?_⟩
  · rcases split_ports hF with ⟨R₁, hF₁, -⟩ | ⟨L₂, hF₂, rfl⟩
    · have := (covers_range hkd hc).2
      have e : Cat.pLen ws F₁ = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws R₁ := by
        rw [hF₁, pLen_append, pLen_cons]; omega
      omega
    · have := (h.1 L₂ w R kd hF₂ hkd (covers_shift F₁ hc)).append_right C₁
      rw [← hl] at this
      convert this using 2
      rw [pLen_append, Nat.add_assoc]
  · rcases split_ports hC with ⟨R₁, hC₁, -⟩ | ⟨L₂, hC₂, rfl⟩
    · have := (covers_range hkd hc).2
      have e : Cat.pLen ws C₁ = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws R₁ := by
        rw [hC₁, pLen_append, pLen_cons]; omega
      omega
    · rw [hl] at hc
      have := (h.2 L₂ w R kd hC₂ hkd (covers_shift C₁ hc)).append_right F₁
      rw [hl] at this
      convert this using 2
      rw [pLen_append, Nat.add_assoc]

theorem HasFirst.left {Q : ℕ} {C₁ C₂ : List (ℕ × Bool)} {k : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (h : HasFirst Cat ws Q (C₁ ++ C₂) k) (hk : k < Cat.pLen ws C₁) : HasFirst Cat ws Q C₁ k := by
  obtain ⟨L, w, R, kd, hC, hkd, rfl⟩ := h
  rcases split_ports hC with ⟨R₁, hC₁, -⟩ | ⟨L₂, hC₂, rfl⟩
  · exact ⟨L, w, R₁, kd, hC₁, hkd, rfl⟩
  · exfalso
    have := (first_place_range (L := C₁ ++ L₂) (R := R) hkd hQ).1
    have e : Cat.pLen ws (C₁ ++ L₂) = Cat.pLen ws C₁ + Cat.pLen ws L₂ := pLen_append Cat ws _ _
    omega

theorem HasFirst.right {Q : ℕ} {C₁ C₂ : List (ℕ × Bool)} {k : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (h : HasFirst Cat ws Q (C₁ ++ C₂) (Cat.pLen ws C₁ + k)) : HasFirst Cat ws Q C₂ k := by
  obtain ⟨L, w, R, kd, hC, hkd, he⟩ := h
  rcases split_ports hC with ⟨R₁, hC₁, -⟩ | ⟨L₂, hC₂, rfl⟩
  · exfalso
    have := (first_place_range (L := L) (R := R₁) hkd hQ).2
    rw [← hC₁] at this
    omega
  · refine ⟨L₂, w, R, kd, hC₂, hkd, ?_⟩
    rw [pLen_append] at he
    omega

/-- **Crossing at paired first letters concatenates**, when the partners keep the parts. -/
theorem PairLift.append {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {F₁ C₁ F₂ C₂ : List (ℕ × Bool)}
    {part₁ part₂ part : ℕ → Option ℕ}
    (h₁ : PairLift Cat ws Q F₁ C₁ part₁) (h₂ : PairLift Cat ws Q F₂ C₂ part₂) (hl : Cat.pLen ws F₁ = Cat.pLen ws C₁)
    (hp₁ : ∀ k, k < Cat.pLen ws F₁ → part k = part₁ k)
    (hb₁ : ∀ k k', k < Cat.pLen ws F₁ → part₁ k = some k' → k' < Cat.pLen ws F₁)
    (hp₂ : ∀ k, k < Cat.pLen ws F₂ → part (Cat.pLen ws F₁ + k) = (part₂ k).map (Cat.pLen ws F₁ + ·)) :
    PairLift Cat ws Q (F₁ ++ F₂) (C₁ ++ C₂) part := by
  intro k k' hk hpart hf hf'
  by_cases hk₁ : k < Cat.pLen ws F₁
  · rw [hp₁ k hk₁] at hpart
    have hk'₁ := hb₁ k k' hk₁ hpart
    obtain ⟨c1, c2⟩ := h₁ k k' hk₁ hpart (hf.left hQ (by omega)) (hf'.left hQ (by omega))
    exact ⟨c1.append_left F₂ C₂ hk₁ hl, c2.append_left F₂ C₂ hk'₁ hl⟩
  · obtain ⟨k₂, rfl⟩ : ∃ k₂, k = Cat.pLen ws F₁ + k₂ := ⟨k - Cat.pLen ws F₁, by omega⟩
    rw [pLen_append] at hk
    rw [hp₂ k₂ (by omega)] at hpart
    obtain ⟨k₂', hk₂', rfl⟩ := Option.map_eq_some_iff.mp hpart
    rw [hl] at hf hf'
    obtain ⟨c1, c2⟩ := h₂ k₂ k₂' (by omega) hk₂' (hf.right hQ) (hf'.right hQ)
    exact ⟨c1.append_right F₁ C₁ hl, c2.append_right F₁ C₁ hl⟩

theorem PairLift.congr_part {Q : ℕ} {F C : List (ℕ × Bool)} {part part' : ℕ → Option ℕ}
    (h : PairLift Cat ws Q F C part) (hp : ∀ k, k < Cat.pLen ws F → part k = part' k) :
    PairLift Cat ws Q F C part' := fun k k' hk hpart hf hf' => h k k' hk (by rw [hp k hk]; exact hpart) hf hf'

/-- **At a place of a port common to both sides at the same place**, the occurrences cross. -/
theorem crossOK_same {Q : ℕ} {A F' C' B : List (ℕ × Bool)} (hl : Cat.pLen ws F' = Cat.pLen ws C') {k : ℕ}
    (hk : k < Cat.pLen ws A ∨ Cat.pLen ws A + Cat.pLen ws F' ≤ k) :
    LiftCrossOK Cat ws Q (A ++ (F' ++ B)) (A ++ (C' ++ B)) k := by
  have side : ∀ {X X' : List (ℕ × Bool)}, Cat.pLen ws X = Cat.pLen ws X' →
      (k < Cat.pLen ws A ∨ Cat.pLen ws A + Cat.pLen ws X ≤ k) →
      ∀ L w R kd, A ++ (X ++ B) = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → Covers Cat ws Q L kd k →
        PortsAt Cat ws Q (A ++ (X' ++ B)) (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p) := by
    intro X X' hX hk L w R kd hF hkd hc
    have hr := covers_range hkd hc
    rcases split_ports hF with ⟨R₁, hF₁, -⟩ | ⟨L₂, hF₂, rfl⟩
    · exact ⟨L, w, R₁ ++ (X' ++ B), kd, by rw [hF₁]; simp, hkd, fun _ _ => rfl⟩
    · rcases split_ports hF₂ with ⟨R₁, hXs, -⟩ | ⟨L₃, hB, rfl⟩
      · exfalso
        have e2 : Cat.pLen ws X = Cat.pLen ws L₂ + Cat.plen ws w + Cat.pLen ws R₁ := by
          rw [hXs, pLen_append, pLen_cons]; omega
        have e3 : Cat.pLen ws (A ++ L₂) = Cat.pLen ws A + Cat.pLen ws L₂ := pLen_append Cat ws _ _
        have := hr.1
        have := hr.2
        omega
      · refine ⟨A ++ (X' ++ L₃), w, R, kd, by rw [hB]; simp, hkd, fun p _ => ?_⟩
        simp only [pLen_append]; rw [hX]
  exact ⟨side hl hk, side hl.symm (by rw [← hl]; exact hk)⟩

/-- **Crossing at paired first letters around a middle part** between two equal lists of ports, when the partners
of the places of the outer lists are again there. -/
theorem PairLift.sandwich {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {A F' C' B : List (ℕ × Bool)}
    {part' part : ℕ → Option ℕ} (h : PairLift Cat ws Q F' C' part') (hl : Cat.pLen ws F' = Cat.pLen ws C')
    (hin : ∀ k, k < Cat.pLen ws F' → part (Cat.pLen ws A + k) = (part' k).map (Cat.pLen ws A + ·))
    (hb : ∀ k k', k < Cat.pLen ws F' → part' k = some k' → k' < Cat.pLen ws F')
    (hout : ∀ k k', k < Cat.pLen ws (A ++ (F' ++ B)) → (k < Cat.pLen ws A ∨ Cat.pLen ws A + Cat.pLen ws F' ≤ k) →
      part k = some k' → k' < Cat.pLen ws A ∨ Cat.pLen ws A + Cat.pLen ws F' ≤ k') :
    PairLift Cat ws Q (A ++ (F' ++ B)) (A ++ (C' ++ B)) part := by
  intro k k' hk hpart hf hf'
  by_cases hm : Cat.pLen ws A ≤ k ∧ k < Cat.pLen ws A + Cat.pLen ws F'
  · obtain ⟨k₂, rfl⟩ : ∃ k₂, k = Cat.pLen ws A + k₂ := ⟨k - Cat.pLen ws A, by omega⟩
    rw [hin k₂ (by omega)] at hpart
    obtain ⟨k₂', hk₂', rfl⟩ := Option.map_eq_some_iff.mp hpart
    have hb' := hb k₂ k₂' (by omega) hk₂'
    have hfr := hf.right hQ
    have hfr' := hf'.right hQ
    obtain ⟨c1, c2⟩ := h k₂ k₂' (by omega) hk₂' (hfr.left hQ (by rw [← hl]; omega))
      (hfr'.left hQ (by rw [← hl]; omega))
    have e1 := (c1.append_left B B (by omega) hl).append_right A A rfl
    have e2 := (c2.append_left B B hb' hl).append_right A A rfl
    exact ⟨e1, e2⟩
  · have hk' : k < Cat.pLen ws A ∨ Cat.pLen ws A + Cat.pLen ws F' ≤ k := by omega
    exact ⟨crossOK_same hl hk', crossOK_same hl (hout k k' hk hk' hpart)⟩

/-! ## The partners of a listed readout -/

theorem readoutPart_ne : ∀ (d p k k' : ℕ), k < readoutLen Cat ws d p → readoutPart Cat ws d p k = some k' → k' ≠ k
  | 0, _, _, _, _, h => by simp [readoutPart] at h
  | d + 1, p, k, k', hk, h => by
    simp only [readoutPart, readoutLen] at h hk
    split at h
    · next x z hxz =>
      rw [hxz] at hk
      simp only at hk
      split at h
      · cases h; omega
      split at h
      · obtain ⟨k'', h'', rfl⟩ := Option.map_eq_some_iff.mp h
        have := readoutPart_ne d z (k - Cat.bLam ws x) k'' (by omega) h''
        omega
      · cases h; omega
    · cases h

theorem hasFirst_single {Q : ℕ} {w₀ : ℕ × Bool} {k : ℕ} (h : HasFirst Cat ws Q [w₀] k) :
    ∃ kd ∈ portOccs (Cat.plusProgram ws) Q w₀, Cat.occPos ws Q kd 0 = k := by
  obtain ⟨L, w, R, kd, hC, hkd, he⟩ := h
  cases L with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hC
    obtain ⟨rfl, -⟩ := hC
    exact ⟨kd, hkd, by simpa [PlusCatalogue.pLen] using he⟩
  | cons _ _ => simp at hC

theorem single_split {w₀ w : ℕ × Bool} {L R : List (ℕ × Bool)} (h : [w₀] = L ++ w :: R) : L = [] ∧ w = w₀ := by
  cases L with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1.symm⟩
  | cons _ _ => simp at h

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

omit hq in
theorem noOcc_lt {n : ℕ} (hnq : n < q) (hqw : q < ws.length) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws n, b) = [] :=
  portOccs_of_lt _ ((hFC ws hB n (by omega) q hqw).2.2 hnq)

/-- **The occurrences at paired first letters of a listed readout with absorbed crossings cross** (see the head of
the file). -/
theorem pairLift_readout (hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q)) (s : Bool) (k : ℕ) :
    ∀ (d p : ℕ), ReadoutCatShape ws d p → MapReadoutOK Cat ws s k d p →
      PairLift Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k d p) [(Cat.flatAddr ws p, true)]
        (readoutPart Cat ws d p)
  | 0, _, _, _ => fun _ _ _ h => by simp [readoutPart] at h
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
    have hz : z < ws.length := by omega
    have ihP := pairLift_readout hQ s k d z hsh' hok'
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
    have hpz : Cat.pLen ws (readoutPorts Cat ws s k d z) = flen' Cat ws z := ihl
    have hp1 : Cat.pLen ws [(Cat.flatAddr ws x, true)] = flen' Cat ws x := by
      rw [pLen_cons, hpx]; simp [PlusCatalogue.pLen]
    have hp0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
    have hQx : ∀ {w' : ℕ} {kd' : ℕ × Bool}, kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (w', false) →
        kd'.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length ≤ ((Cat.plusProgram ws).word w').length := fun h => by
      have := occ_le Cat ws h
      simpa [PlusCatalogue.qLen, plen_eq] using this
    have hql : Cat.qLen ws (Cat.flatAddr ws q) = ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := rfl
    have hlenw : ∀ y, ((Cat.plusProgram ws).word (Cat.flatAddr ws y)).length = flen' Cat ws y := fun y => rfl
    -- the occurrences in the dual port of the node
    have hC : ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true),
        (p = q ∧ kd = (0, true)) ∨ (a = q ∧ kd = (flen' Cat ws x, true)) ∨
        kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true) ∨
        (∃ kz ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, true), kd = (flen' Cat ws x + kz.1, kz.2)) ∨
        (∃ kl ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws l, true),
          kd = (flen' Cat ws x + flen' Cat ws z + kl.1, kl.2)) := by
      intro kd hkd
      obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hkd
      have hb := hQx hk₀
      rw [(hFC ws hB p hp q hq).1 a x h1] at hk₀
      simp only [List.mem_append, List.mem_map] at hk₀
      rcases hk₀ with (hself | hka) | ⟨kx, hkx, rfl⟩
      · split at hself
        · next hpq =>
          simp only [List.mem_singleton] at hself
          subst hself
          left
          refine ⟨hpq, ?_⟩
          subst hpq
          simp
        · simp at hself
      · have hba := hQx hka
        rw [(hFC ws hB a ha q hq).1 l z h2] at hka
        simp only [List.mem_append, List.mem_map] at hka
        rcases hka with (hself | hkl) | ⟨kz, hkz, rfl⟩
        · split at hself
          · next haq =>
            simp only [List.mem_singleton] at hself
            subst hself
            right; left
            refine ⟨haq, ?_⟩
            subst haq
            simp only [hlenw] at ep ⊢
            ext
            · simp only; omega
            · simp
          · simp at hself
        · right; right; right; right
          have hbl' := hQx hkl
          refine ⟨_, portOccs_flip_true hkl, ?_⟩
          simp only [hlenw] at ep ea el hb hbl' ⊢
          ext
          · simp only; omega
          · simp
        · right; right; right; left
          have hbz := hQx hkz
          refine ⟨_, portOccs_flip_true hkz, ?_⟩
          simp only [hlenw] at ep ea el hb hbz ⊢
          ext
          · simp only; omega
          · simp
      · right; right; left
        have hbx := hQx hkx
        convert portOccs_flip_true hkx using 2
        simp only [hlenw] at ep ea el hb hbx ⊢
        omega
    have hnone : ∀ n b, n < q → portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws n, b) = [] :=
      fun n b hn => noOcc_lt hFC hB hn hq b
    have hsh : ∀ (c : ℕ) (kd : ℕ × Bool) (i : ℕ), i < Cat.qLen ws (Cat.flatAddr ws q) →
        Cat.occPos ws (Cat.flatAddr ws q) (c + kd.1, kd.2) i = c + Cat.occPos ws (Cat.flatAddr ws q) kd i :=
      fun c kd i hi => by
        unfold PlusCatalogue.occPos; split <;> omega
    have hlt : ∀ {w : ℕ × Bool} {kd : ℕ × Bool} {i : ℕ}, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w →
        i < Cat.qLen ws (Cat.flatAddr ws q) → Cat.occPos ws (Cat.flatAddr ws q) kd i < Cat.plen ws w :=
      fun h hi => runOccPos_lt Cat ws _ h hi
    have hpzl : ∀ b, Cat.plen ws (Cat.flatAddr ws z, b) = flen' Cat ws z := fun b => plen_flat_bLam z b
    have hpll : ∀ b, Cat.plen ws (Cat.flatAddr ws l, b) = flen' Cat ws l := fun b => plen_flat_bLam l b
    -- the occurrences in the ports, carried into the dual port of the node
    have hFm : ∀ kd : ℕ × Bool, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true) →
        (0 + kd.1, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true) := by
      intro kd hk
      obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hk
      have hb := hQx hk₀
      have h₂ := portOccs_flip_true (flat_mem_cat_right hFC hB hq hp h1 hk₀)
      convert h₂ using 2
      simp only [flen'] at ep hb ⊢
      omega
    have hMm : ∀ kd : ℕ × Bool, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, true) →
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
    have hLm : ∀ kd : ℕ × Bool, (kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, false) ∧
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
    -- the partners of the places
    have hpart₀ : ∀ j, j < flen' Cat ws x →
        readoutPart Cat ws (d + 1) p j = some (2 * flen' Cat ws x + flen' Cat ws z - 1 - j) := by
      intro j hj
      simp only [readoutPart, readoutSplit_of_shape h1 h2, hbl, hrl]
      rw [if_pos hj]
    have hpart₁ : ∀ j, flen' Cat ws x ≤ j → j < flen' Cat ws x + flen' Cat ws z →
        readoutPart Cat ws (d + 1) p j = (readoutPart Cat ws d z (j - flen' Cat ws x)).map (· + flen' Cat ws x) := by
      intro j hj1 hj2
      simp only [readoutPart, readoutSplit_of_shape h1 h2, hbl, hrl]
      rw [if_neg (by omega), if_pos (by omega)]
    have hpart₂ : ∀ j, flen' Cat ws x + flen' Cat ws z ≤ j →
        readoutPart Cat ws (d + 1) p j = some (2 * flen' Cat ws x + flen' Cat ws z - 1 - j) := by
      intro j hj
      simp only [readoutPart, readoutSplit_of_shape h1 h2, hbl, hrl]
      rw [if_neg (by omega), if_neg (by omega)]
    have hlenp : Cat.pLen ws (readoutPorts Cat ws s k (d + 1) p) = 2 * flen' Cat ws x + flen' Cat ws z := by
      rw [hlen, hbl]; omega
    -- the occurrences of the node and of its first part
    have hbig : p = q ∨ a = q → ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true),
        (p = q ∧ kd = (0, true)) ∨ (a = q ∧ kd = (flen' Cat ws x, true)) := by
      intro hpa kd hkd
      have hzq : z < q := by omega
      have hlq : l < q := by omega
      have hxq : portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true) = [] := by
        rcases hpa with rfl | rfl
        · exact hnone x true hxp
        · rcases h3 with h3 | h3
          · exact hnone x true (by have := backward_dual_getD hB hl h3; omega)
          · rw [portOccs_true_map]
            have : portOccs (Cat.plusProgram ws) (Cat.flatAddr ws a) (Cat.flatAddr ws x, false) = [] := by
              rw [(hFC ws hB x hx a ha).2.1 l h3, if_neg (fun hxa => by rw [hxa, h2] at h3; cases h3),
                hnone l true hla]
              rfl
            rw [this]; rfl
      rcases hC kd hkd with h | h | h | ⟨kz, hkz, -⟩ | ⟨kl, hkl, -⟩
      · exact .inl h
      · exact .inr h
      · rw [hxq] at h; simp at h
      · rw [hnone z true hzq] at hkz; simp at hkz
      · rw [hnone l true hlq] at hkl; simp at hkl
    -- the first letters in the three parts of the dual port of the node
    have hpos : ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, true), p ≠ q → a ≠ q →
        (kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true) ∧
          Cat.occPos ws (Cat.flatAddr ws q) kd 0 < flen' Cat ws x) ∨
        (∃ kz ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws z, true),
          kd = (flen' Cat ws x + kz.1, kz.2) ∧
          Cat.occPos ws (Cat.flatAddr ws q) kd 0 = flen' Cat ws x + Cat.occPos ws (Cat.flatAddr ws q) kz 0 ∧
          Cat.occPos ws (Cat.flatAddr ws q) kz 0 < flen' Cat ws z) ∨
        (∃ kl ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws l, true),
          kd = (flen' Cat ws x + flen' Cat ws z + kl.1, kl.2) ∧
          flen' Cat ws x + flen' Cat ws z ≤ Cat.occPos ws (Cat.flatAddr ws q) kd 0) := by
      intro kd hkd hpq haq
      rcases hC kd hkd with h | h | h | ⟨kz, hkz, rfl⟩ | ⟨kl, hkl, rfl⟩
      · exact absurd h.1 hpq
      · exact absurd h.1 haq
      · have := hlt h hQ; rw [hpx] at this; exact .inl ⟨h, this⟩
      · have := hlt hkz hQ; rw [hpzl] at this
        exact .inr (.inl ⟨kz, hkz, rfl, hsh _ _ 0 hQ, this⟩)
      · refine .inr (.inr ⟨kl, hkl, rfl, ?_⟩)
        rw [hsh _ _ 0 hQ]; omega
    have hcovC : ∀ {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)} {kd : ℕ × Bool} {j : ℕ},
        [(Cat.flatAddr ws p, true)] = L ++ w :: R → Covers Cat ws (Cat.flatAddr ws q) L kd j →
        L = [] ∧ w = (Cat.flatAddr ws p, true) ∧ Covers Cat ws (Cat.flatAddr ws q) [] kd j := by
      intro L w R kd j hC' hc
      obtain ⟨rfl, rfl⟩ := single_split hC'
      exact ⟨rfl, rfl, hc⟩
    -- the dual of the last crossing
    have hXok : ∀ j, j < flen' Cat ws x → p ≠ q → a ≠ q →
        LiftCrossOK Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k (d + 1) p) [(Cat.flatAddr ws p, true)] j := by
      intro j hj hpq haq
      refine ⟨fun L w R kd hF hkd hc => ?_, fun L w R kd hC' hkd hc => ?_⟩
      · have hr := covers_range hkd hc
        rw [hports] at hF
        rcases ports_three hF with ⟨rfl, rfl⟩ | ⟨L₁, R₁, rfl, -⟩ | ⟨rfl, rfl⟩
        · rw [hp0]; exact portsAt_one (hFm kd hkd)
        · rw [pLen_cons, hpx] at hr; omega
        · rw [pLen_cons, hpx] at hr; omega
      · obtain ⟨rfl, rfl, hc⟩ := hcovC hC' hc
        obtain ⟨i, hi, hie⟩ := hc
        rcases hpos kd hkd hpq haq with ⟨h3x, -⟩ | ⟨kz, -, rfl, -⟩ | ⟨kl, -, rfl, -⟩
        · exact ⟨[], _, _, kd, hports, h3x, fun _ _ => rfl⟩
        · rw [hp0, hsh _ _ i hi] at hie; omega
        · rw [hp0, hsh _ _ i hi] at hie; omega
    -- the last crossing
    have hLok : ∀ j, flen' Cat ws x + flen' Cat ws z ≤ j → p ≠ q → a ≠ q →
        (∃ kx, kx ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, true)) →
        (∃ kl, kl ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws l, true)) →
        LiftCrossOK Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k (d + 1) p) [(Cat.flatAddr ws p, true)] j := by
      intro j hj hpq haq ⟨kx, hkx⟩ ⟨kl₀, hkl₀⟩
      refine ⟨fun L w R kd hF hkd hc => ?_, fun L w R kd hC' hkd hc => ?_⟩
      · have hr := covers_range hkd hc
        rw [hports] at hF
        rcases ports_three hF with ⟨rfl, rfl⟩ | ⟨L₁, R₁, rfl, hA₁⟩ | ⟨rfl, rfl⟩
        · rw [hp0, hpx] at hr; omega
        · have e : Cat.pLen ws L₁ + Cat.plen ws w ≤ flen' Cat ws z := by
            rw [← hpz, hA₁, pLen_append, pLen_cons]; omega
          rw [pLen_cons, hpx] at hr; omega
        · have hpre : Cat.pLen ws ((Cat.flatAddr ws x, true) :: readoutPorts Cat ws s k d z) =
              flen' Cat ws x + flen' Cat ws z := by rw [pLen_cons, hpx, hpz]
          rw [hpre]
          rcases h3 with h3 | h3
          · exact portsAt_one (hLm kd (.inl ⟨hkd, h3⟩))
          · have hkx' := hkd
            rw [(hFC ws hB x hx q hq).2.1 l h3] at hkx'
            rcases List.mem_append.mp hkx' with hself | hkl
            · split at hself
              · next hxq =>
                exfalso
                subst hxq
                rw [hnone l true (backward_dual_getD hB hx h3)] at hkl₀
                simp at hkl₀
              · simp at hself
            · exact portsAt_one (hLm kd (.inr hkl))
      · obtain ⟨rfl, rfl, hc⟩ := hcovC hC' hc
        obtain ⟨i, hi, hie⟩ := hc
        rcases hpos kd hkd hpq haq with ⟨h3x, -⟩ | ⟨kz, hkz, rfl, -⟩ | ⟨kl, hkl, rfl, -⟩
        · have := hlt h3x hi; rw [hpx] at this; rw [hp0] at hie; omega
        · have := hlt hkz hi; rw [hpzl] at this; rw [hp0, hsh _ _ i hi] at hie; omega
        · have hpre : ([(Cat.flatAddr ws p, true)] : List (ℕ × Bool)) = [] ++ (Cat.flatAddr ws p, true) :: [] := rfl
          have hFpre : readoutPorts Cat ws s k (d + 1) p =
              ((Cat.flatAddr ws x, true) :: readoutPorts Cat ws s k d z) ++ (Cat.flatAddr ws x, false) :: [] := by
            rw [hports]; simp
          have hpl : Cat.pLen ws ((Cat.flatAddr ws x, true) :: readoutPorts Cat ws s k d z) =
              flen' Cat ws x + flen' Cat ws z := by rw [pLen_cons, hpx, hpz]
          have hk1 : kl ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, false) := by
            rcases h3 with h3 | h3
            · obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hkl
              have hk₀' := hk₀
              rw [(hFC ws hB l hl q hq).2.1 x h3] at hk₀'
              rcases List.mem_append.mp hk₀' with hself | hkx0
              · split at hself
                · next hlq =>
                  exfalso
                  subst hlq
                  rw [hnone x true (backward_dual_getD hB hl h3)] at hkx
                  simp at hkx
                · simp at hself
              · obtain ⟨k₁, hk₁, rfl⟩ := portOccs_unflip hkx0
                have hb1 := hQx hk₁
                convert hk₁ using 1
                simp only [hlenw] at el hb1 ⊢
                ext
                · simp only; omega
                · simp
            · rw [(hFC ws hB x hx q hq).2.1 l h3]
              simp [hkl]
          refine ⟨_, _, _, kl, hFpre, hk1, fun i' hi' => ?_⟩
          rw [hpl]
          simp only [hp0, Nat.zero_add]
          rw [hsh _ _ i' hi']
    -- the readout with the other crossings
    have hZok : ∀ j, flen' Cat ws x ≤ j → j < flen' Cat ws x + flen' Cat ws z → p ≠ q → a ≠ q →
        LiftCrossOK Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k d z) [(Cat.flatAddr ws z, true)]
          (j - flen' Cat ws x) →
        LiftCrossOK Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k (d + 1) p) [(Cat.flatAddr ws p, true)] j := by
      intro j hj1 hj2 hpq haq hin
      refine ⟨fun L w R kd hF hkd hc => ?_, fun L w R kd hC' hkd hc => ?_⟩
      · have hr := covers_range hkd hc
        rw [hports] at hF
        rcases ports_three hF with ⟨rfl, rfl⟩ | ⟨L₁, R₁, rfl, hA₁⟩ | ⟨rfl, rfl⟩
        · rw [hp0, hpx] at hr; omega
        · obtain ⟨i, hi, hie⟩ := hc
          rw [pLen_cons, hpx] at hie
          obtain ⟨kd', hk', hpos'⟩ := portsAt_single
            (hin.1 L₁ w R₁ kd hA₁ hkd ⟨i, hi, by omega⟩)
          obtain ⟨L', w', R', kd'', hC'', hk'', hpos''⟩ := portsAt_one (hMm kd' hk')
          refine ⟨L', w', R', kd'', hC'', hk'', fun i' hi' => ?_⟩
          have e1 := hpos'' i' hi'
          have e2 := hpos' i' hi'
          simp only at e1 e2 ⊢
          rw [pLen_cons, hpx]; omega
        · rw [pLen_cons, hpx, hpz] at hr; omega
      · obtain ⟨rfl, rfl, hc⟩ := hcovC hC' hc
        obtain ⟨i, hi, hie⟩ := hc
        rcases hpos kd hkd hpq haq with ⟨h3x, -⟩ | ⟨kz, hkz, rfl, -⟩ | ⟨kl, hkl, rfl, -⟩
        · have := hlt h3x hi; rw [hpx] at this; rw [hp0] at hie; omega
        · rw [hp0, hsh _ _ i hi] at hie
          have hz' := hin.2 [] _ [] kz rfl hkz ⟨i, hi, by rw [hp0]; omega⟩
          have hF' := (hz'.append_left [(Cat.flatAddr ws x, false)]).append_right [(Cat.flatAddr ws x, true)]
          rw [hp1] at hF'
          obtain ⟨L', w', R', kd'', hC'', hk'', hpos''⟩ := hF'
          refine ⟨L', w', R', kd'', by rw [hports]; exact hC'', hk'', fun i' hi' => ?_⟩
          have e := hpos'' i' hi'
          simp only [hp0, Nat.zero_add] at e ⊢
          rw [hsh _ _ i' hi']
          omega
        · rw [hp0, hsh _ _ i hi] at hie; omega
    -- the paired first letters
    intro j j' hj hpart hf hf'
    obtain ⟨kh, hkh, hjh⟩ := hasFirst_single hf
    obtain ⟨kg, hkg, hjg⟩ := hasFirst_single hf'
    rw [hlenp] at hj
    by_cases hpa : p = q ∨ a = q
    · exfalso
      have hjj : j' = j := by
        rw [← hjh, ← hjg]
        rcases hbig hpa kh hkh with ⟨hpq, rfl⟩ | ⟨haq, rfl⟩ <;>
          rcases hbig hpa kg hkg with ⟨hpq', rfl⟩ | ⟨haq', rfl⟩
        · rfl
        · subst hpq; omega
        · subst haq; omega
        · rfl
      have hjr : j < readoutLen Cat ws (d + 1) p := by
        simp only [readoutLen, readoutSplit_of_shape h1 h2, hbl, hrl]; omega
      exact readoutPart_ne (d + 1) p j j' hjr hpart hjj
    simp only [not_or] at hpa
    obtain ⟨hpq, haq⟩ := hpa
    rcases hpos kh hkh hpq haq with ⟨hxh, hlth⟩ | ⟨kz, hkz, rfl, hoz, hzlt⟩ | ⟨kl, hkl, rfl, hgel⟩
    · -- the first letter in the dual of the last crossing
      rw [← hjh] at hpart
      rw [hpart₀ _ hlth] at hpart
      simp only [Option.some.injEq] at hpart
      rcases hpos kg hkg hpq haq with ⟨-, hltg⟩ | ⟨kz, -, rfl, hoz, hzlt⟩ | ⟨kl, hkl, rfl, -⟩
      · omega
      · omega
      · refine ⟨hXok _ (by omega) hpq haq, hLok _ (by omega) hpq haq ⟨kh, hxh⟩ ⟨kl, hkl⟩⟩
    · -- the first letter in the readout with the other crossings
      rw [← hjh, hoz] at hpart
      rw [hpart₁ _ (by omega) (by omega), Nat.add_sub_cancel_left] at hpart
      obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hpart
      have hk''lt := readoutPart_lt d z _ k'' (by rw [hrl]; exact hzlt) hk''
      rw [hrl] at hk''lt
      rcases hpos kg hkg hpq haq with ⟨-, hltg⟩ | ⟨kz', hkz', rfl, hoz', -⟩ | ⟨kl, -, rfl, hgel⟩
      · omega
      · rw [hoz'] at hjg
        have hf1 : HasFirst Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws z, true)]
            (Cat.occPos ws (Cat.flatAddr ws q) kz 0) := ⟨[], _, [], kz, rfl, hkz, by rw [hp0]; omega⟩
        have hf2 : HasFirst Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws z, true)] k'' :=
          ⟨[], _, [], kz', rfl, hkz', by rw [hp0]; omega⟩
        obtain ⟨c1, c2⟩ := ihP _ k'' (by rw [hpz]; exact hzlt) hk'' hf1 hf2
        refine ⟨hZok _ (by omega) (by omega) hpq haq (by rw [← hjh, hoz, Nat.add_sub_cancel_left]; exact c1), ?_⟩
        rw [← hjg]
        exact hZok _ (by omega) (by omega) hpq haq (by
          rw [show flen' Cat ws x + Cat.occPos ws (Cat.flatAddr ws q) kz' 0 - flen' Cat ws x = k'' by omega]
          exact c2)
      · omega
    · -- the first letter in the last crossing
      have hgel' : flen' Cat ws x + flen' Cat ws z ≤ j := by rw [← hjh]; exact hgel
      rw [hpart₂ _ hgel'] at hpart
      simp only [Option.some.injEq] at hpart
      rcases hpos kg hkg hpq haq with ⟨hxg, hltg⟩ | ⟨kz, -, rfl, hoz, hzlt⟩ | ⟨kl₂, -, rfl, hgel₂⟩
      · exact ⟨hLok _ hgel' hpq haq ⟨kg, hxg⟩ ⟨kl, hkl⟩, hXok _ (by omega) hpq haq⟩
      · have e := hjg; rw [hoz] at e; omega
      · have e := hjg; omega


mutual
/-- **The ports of the target of the map of a tree and the ports of the duals of its items cross at paired first
letters** (see the head of the file). -/
theorem pairLift_mapTree (hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q)) (s : Bool) :
    ∀ (t : RTree) (l : List Item), t.items = some l → TreeOK Cat ws s t → TreeCatShape ws t →
      PairLift Cat ws (Cat.flatAddr ws q) (mapTreePorts Cat ws s t) (Cat.ports ws (dualItems l)) (mapTreePart Cat ws t)
  | .equality cs, l, h, hok, hsh => pairLift_mapForest hQ s cs l h hok hsh
  | .crossing _ p inv c, l, h, hok, hsh => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨lc, hlc, rfl⟩ := h
    have ih := pairLift_mapTree hQ s c lc hlc hok.2 hsh
    have ihL := (portMap_mapTree hFC hB hq s c lc hlc hok.2 hsh).2
    have hcl := pLen_mapTreePorts s c hok.2
    have hbp : ∀ b, Cat.pLen ws [(Cat.flatAddr ws p, b)] = Cat.bLam ws p := fun b => by
      rw [pLen_cons, plen_flat_bLam]; simp [PlusCatalogue.pLen]
    have key : ∀ b : Bool, PairLift Cat ws (Cat.flatAddr ws q)
        ([(Cat.flatAddr ws p, b)] ++ (mapTreePorts Cat ws s c ++ [(Cat.flatAddr ws p, !b)]))
        ([(Cat.flatAddr ws p, b)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, !b)]))
        (crossPart (Cat.bLam ws p) (mapTreeLen Cat ws c) (mapTreePart Cat ws c)) := fun b =>
      PairLift.sandwich hQ ih ihL
        (fun k hk => by
          rw [hcl] at hk
          rw [hbp, crossPart, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
          cases mapTreePart Cat ws c k <;> simp [Nat.add_comm])
        (fun k k' hk h' => by rw [hcl] at hk ⊢; exact mapTreePart_lt c k k' hk h')
        (fun k k' hk hk' h' => by
          rw [pLen_append, pLen_append, hcl, hbp, hbp] at hk
          rw [hcl, hbp] at hk' ⊢
          simp only [crossPart] at h'
          split at h'
          · cases h'; omega
          split at h'
          · omega
          · cases h'; omega)
    cases inv
    · have e : Cat.ports ws (dualItems (Item.node p true :: lc ++ [Item.node p false])) =
          [(Cat.flatAddr ws p, true)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, false)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [Bool.false_eq_true, ↓reduceIte, mapTreePorts, mapTreePart, e]
      exact key true
    · have e : Cat.ports ws (dualItems (Item.node p false :: lc ++ [Item.node p true])) =
          [(Cat.flatAddr ws p, false)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, true)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [↓reduceIte, mapTreePorts, mapTreePart, e]
      exact key false
  | .readout _ k p d, l, h, hok, hsh => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    have e : Cat.ports ws (dualItems [Item.node p false]) = [(Cat.flatAddr ws p, true)] := by
      simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    simp only [mapTreePorts, mapTreePart, e]
    exact pairLift_readout hFC hB hq hQ s k d p hsh hok
  | .corner _, l, h, _, _ => by simp [RTree.items] at h

theorem pairLift_mapForest (hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q)) (s : Bool) :
    ∀ (cs : RForest) (l : List Item), cs.items = some l → ForestOK Cat ws s cs → ForestCatShape ws cs →
      PairLift Cat ws (Cat.flatAddr ws q) (mapForestPorts Cat ws s cs) (Cat.ports ws (dualItems l))
        (mapForestPart Cat ws cs)
  | .nil, l, h, _, _ => fun k _ hk => by simp [mapForestPorts, PlusCatalogue.pLen] at hk
  | .cons t .nil, l, h, hok, hsh => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h
    obtain ⟨lt, hlt, rfl⟩ := h
    rw [List.append_nil]
    exact (pairLift_mapTree hQ s t lt hlt hok.1 hsh.1).congr_part fun k _ => by simp [mapForestPart, mapForestLen]
  | .cons t (.cons t' r'), l, h, hok, hsh => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨lt, hlt, lr, hlr, rfl⟩ := h
    have hlr' : (RForest.cons t' r').items = some lr := by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr
    have hR := pairLift_mapForest hQ s (.cons t' r') lr hlr' hok.2 hsh.2
    have hT := pairLift_mapTree hQ s t lt hlt hok.1 hsh.1
    have hRl := (portMap_mapForest hFC hB hq s (.cons t' r') lr hlr' hok.2 hsh.2).2
    have hrl := pLen_mapForestPorts s (.cons t' r') hok.2
    have e : Cat.ports ws (dualItems (lt ++ lr)) = Cat.ports ws (dualItems lr) ++ Cat.ports ws (dualItems lt) := by
      simp [dualItems, PlusCatalogue.ports, List.flatMap_append]
    simp only [mapForestPorts, e]
    refine PairLift.append hQ hR hT hRl (fun k hk => ?_) (fun k k' hk h' => ?_) (fun k hk => ?_)
    · rw [hrl] at hk
      simp only [mapForestPart]
      rw [if_pos hk]
    · rw [hrl] at hk ⊢; exact mapForestPart_lt _ k k' hk h'
    · simp only [mapForestPart]
      rw [hrl, if_neg (by omega), Nat.add_sub_cancel_left]
      cases mapTreePart Cat ws t k <;> simp [Nat.add_comm]
end

end SymPlGH.Paper.Section14Record
