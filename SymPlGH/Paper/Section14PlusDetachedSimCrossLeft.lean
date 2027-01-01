module

public import SymPlGH.Paper.Section14PlusDetachedSimStrand
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain

/-!
# The letters of a string through the crossing of a colour letter from the right (Section 14.10, Lemma 14.47)

In `PlusCatalogue.crossLeftRev` of a list of ports (the colour letter crossing their string from the right, the last
port first) every letter off the colour letter carries a letter of the string (`crossLeftIdx`): the letter `k` of the
source carries the letter `k` of the string (`crossLeftIdx_src`), and the bands keep it (`crossLeftIdx_band`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws

theorem portLens_sum_reverse_cons (q : ℕ × Bool) (rest : List (ℕ × Bool)) :
    (portLens 𝐖 (q :: rest).reverse).sum = (portLens 𝐖 rest.reverse).sum + (portWordAt 𝐖 q).length := by
  simp [portLens, List.reverse_cons]

/-- The letters of the identities of ports lie in their leaves, with their letter numbers. -/
theorem idPorts_src_idx (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runSrc 𝐖 (Cat.idPorts ws ps) o)[k]? = some x) :
    o ≤ x.1.1 ∧ x.1.1 < o + leafCount (Cat.idPorts ws ps) ∧
      identsLetter (portLens 𝐖 ps) (x.1.1 - o) x.1.2 = some k := by
  obtain ⟨hlo, hid⟩ := identsLetter_src Cat ws ps o k x hx
  have h1 := identsLetter_lt hid
  have h2 := length_le_leafCount_idPorts Cat ws ps
  simp only [portLens, List.length_map] at h1
  exact ⟨hlo, by omega, hid⟩

theorem idPorts_tgt_idx (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runTgt 𝐖 (Cat.idPorts ws ps) o)[k]? = some x) :
    o ≤ x.1.1 ∧ x.1.1 < o + leafCount (Cat.idPorts ws ps) ∧
      identsLetter (portLens 𝐖 ps) (x.1.1 - o) x.1.2 = some k := by
  rw [← runSrc_idPortsR] at hx
  exact idPorts_src_idx ps o k x hx

theorem crossLeftRev_leafCount_pos (s c0 : Bool) : ∀ ps : List (ℕ × Bool),
    1 ≤ leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 ps)
  | [] => by simp [PlusCatalogue.crossLeftRev, leafCount]
  | q :: rest => by simp [PlusCatalogue.crossLeftRev, leafCount]; omega

/-- The branch of `crossLeftIdx` inside the recursive crossing of the rest of the ports. -/
theorem crossLeftIdx_rec {s c0 : Bool} (q : ℕ × Bool) (rest : List (ℕ × Bool)) (o : ℕ) (x : ℕ × ℕ)
    (hlo : o + leafCount (Cat.idPorts ws rest.reverse) + 1 ≤ x.1)
    (hhi : x.1 < o + leafCount (Cat.idPorts ws rest.reverse) + 1 +
      leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 rest)) :
    crossLeftIdx Cat ws s c0 (q :: rest) o x =
      crossLeftIdx Cat ws s c0 rest (o + leafCount (Cat.idPorts ws rest.reverse) + 1) x := by
  rw [crossLeftIdx]
  simp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hhi]

set_option maxHeartbeats 4000000 in
/-- **The source of the crossing from the right**: its letter `k` carries the letter `k` of the string, the last
letter being the colour letter; its letters lie in its leaves. -/
theorem crossLeftIdx_src {s c0 : Bool} (hcol : Cat.colourLetter s c0 ∈ Cat.letters) :
    ∀ (ps : List (ℕ × Bool)), (∀ q ∈ ps, q.1 < Cat.n1 ws) → ∀ (o k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runSrc 𝐖 (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o)[k]? = some x →
      o ≤ x.1.1 ∧ x.1.1 < o + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 ps) ∧
      crossLeftIdx Cat ws s c0 ps o x.1 = if k < (portLens 𝐖 ps.reverse).sum then some k else none
  | [], _, o, k, x, hx => by
      simp only [PlusCatalogue.crossLeftRev, runSrc, lettersAt, colourPort_length hcol, List.range_one,
        List.map_cons, List.map_nil] at hx
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp [crossLeftIdx, leafCount, PlusCatalogue.crossLeftRev, portLens]
      · simp at hx
  | q :: rest, hps, o, k, x, hx => by
      have hq : q.1 < Cat.n1 ws := hps q (by simp)
      have hsl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 true
      rw [portLens_sum_reverse_cons]
      change (runSrc 𝐖 (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o)[k]? = some x at hx
      simp only [runSrc, PlusCatalogue.crossProgram, lettersAt, hsl] at hx
      have hL : (runSrc 𝐖 (Cat.idPorts ws rest.reverse) o).length = (portLens 𝐖 rest.reverse).sum := by
        rw [wireIdents_length]
      have hlc : leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 (q :: rest)) =
          leafCount (Cat.idPorts ws rest.reverse) + 1 + leafCount (PlusCatalogue.crossLeftRev Cat ws s c0 rest) + 1 := by
        simp [PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, leafCount]; omega
      rw [hlc]
      by_cases hk : k < (portLens 𝐖 rest.reverse).sum
      · rw [List.getElem?_append_left (by rw [hL]; exact hk)] at hx
        obtain ⟨hlo, hhi, hid⟩ := idPorts_src_idx rest.reverse o k x hx
        refine ⟨hlo, by omega, ?_⟩
        rw [crossLeftIdx]
        simp only
        rw [if_neg (by omega), if_pos hhi, hid, if_pos (by omega)]
      · rw [List.getElem?_append_right (by rw [hL]; omega), hL] at hx
        rw [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        have ht' := (List.getElem?_eq_some_iff.mp ht)
        obtain ⟨htl, htv⟩ := ht'
        simp only [List.length_range] at htl
        simp only [List.getElem_range] at htv
        subst htv
        refine ⟨by simp, by simp; omega, ?_⟩
        rw [crossLeftIdx]
        dsimp only
        split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem crossLeftRev_src_length {s c0 : Bool} (hcol : Cat.colourLetter s c0 ∈ Cat.letters) :
    ∀ (ps : List (ℕ × Bool)), (∀ q ∈ ps, q.1 < Cat.n1 ws) → ∀ (o : ℕ),
      (runSrc 𝐖 (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o).length = (portLens 𝐖 ps.reverse).sum + 1
  | [], _, o => by simp [PlusCatalogue.crossLeftRev, runSrc, lettersAt, colourPort_length hcol, portLens]
  | q :: rest, hps, o => by
      have hq : q.1 < Cat.n1 ws := hps q (by simp)
      have hsl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 true
      rw [portLens_sum_reverse_cons]
      change (runSrc 𝐖 (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o).length = _
      simp only [runSrc, List.length_append, PlusCatalogue.crossProgram, lettersAt, List.length_map,
        List.length_range, hsl, wireIdents_length]
      omega

theorem crossLeftRev_tgt_length {s c0 : Bool} (hcol : Cat.colourLetter s c0 ∈ Cat.letters) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ),
      (runTgt 𝐖 (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o).length = 1 + (portLens 𝐖 ps.reverse).sum
  | [], o => by simp [PlusCatalogue.crossLeftRev, runTgt, lettersAt, colourPort_length hcol, portLens]
  | q :: rest, o => by
      rw [portLens_sum_reverse_cons]
      change (runTgt 𝐖 (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o).length = _
      simp only [runTgt, List.length_append, crossLeftRev_tgt_length hcol rest, lettersAt, List.length_map,
        List.length_range]
      omega

set_option maxHeartbeats 4000000 in
/-- **The bands of the crossing from the right keep the letter of the string.** -/
theorem crossLeftIdx_band {s c0 : Bool} (hcol : Cat.colourLetter s c0 ∈ Cat.letters) :
    ∀ (ps : List (ℕ × Bool)), (∀ q ∈ ps, q.1 < Cat.n1 ws) → ∀ (o j k : ℕ) (A B : List (ℕ × ℕ)) (a b : ℕ × ℕ),
      (compPairs 𝐖 (PlusCatalogue.crossLeftRev Cat ws s c0 ps) o)[j]? = some (A, B) → A[k]? = some a →
      B[k]? = some b → crossLeftIdx Cat ws s c0 ps o a = crossLeftIdx Cat ws s c0 ps o b
  | [], _, o, j, k, A, B, a, b, hj, _, _ => by simp [PlusCatalogue.crossLeftRev, compPairs] at hj
  | q :: rest, hps, o, j, k, A, B, a, b, hj, ha, hb => by
      have hq : q.1 < Cat.n1 ws := hps q (by simp)
      have hrest : ∀ q' ∈ rest, q'.1 < Cat.n1 ws := fun q' h => hps q' (List.mem_cons_of_mem _ h)
      have hsl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 true
      have htl := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c0 false
      change (compPairs 𝐖 (.comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c0 q))
        (.tensor (PlusCatalogue.crossLeftRev Cat ws s c0 rest) (.identity q))) o)[j]? = some (A, B) at hj
      simp only [compPairs, compPairs_idPorts_nil, List.nil_append, List.append_nil, leafCount,
        PlusCatalogue.crossProgram] at hj
      simp only [← Nat.add_assoc] at hj
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [List.getElem?_map, Option.map_eq_some_iff] at ha hb
        obtain ⟨xa, ha, rfl⟩ := ha
        obtain ⟨xb, hb, rfl⟩ := hb
        simp only [runTgt, runSrc] at ha hb
        have hL : (runTgt 𝐖 (Cat.idPorts ws rest.reverse) o).length = (portLens 𝐖 rest.reverse).sum := by
          rw [← runSrc_idPortsR, wireIdents_length]
        have hLs := crossLeftRev_src_length (ws := ws) hcol rest hrest
          (o + leafCount (Cat.idPorts ws rest.reverse) + 1)
        by_cases hk : k < (portLens 𝐖 rest.reverse).sum
        · rw [List.getElem?_append_left (by rw [hL]; exact hk)] at ha
          rw [List.getElem?_append_left (by rw [hLs]; omega)] at hb
          obtain ⟨hlo, hhi, hid⟩ := idPorts_tgt_idx rest.reverse o k xa ha
          obtain ⟨hlo', hhi', hid'⟩ := crossLeftIdx_src hcol rest hrest _ k xb hb
          rw [crossLeftIdx_rec q rest o xb.1 hlo' hhi', hid', if_pos hk, crossLeftIdx]
          dsimp only
          rw [if_neg (by omega), if_pos hhi, hid]
        · rw [List.getElem?_append_right (by rw [hL]; omega), hL] at ha
          simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
          obtain ⟨t, ht, rfl⟩ := ha
          obtain ⟨htl', htv⟩ := List.getElem?_eq_some_iff.mp ht
          simp only [List.length_range, htl] at htl'
          simp only [List.getElem_range] at htv
          subst htv
          by_cases hk2 : k < (portLens 𝐖 rest.reverse).sum + 1
          · rw [List.getElem?_append_left (by rw [hLs]; exact hk2)] at hb
            obtain ⟨hlo', hhi', hid'⟩ := crossLeftIdx_src hcol rest hrest _ k xb hb
            rw [crossLeftIdx_rec q rest o xb.1 hlo' hhi', hid', if_neg hk, crossLeftIdx]
            dsimp only
            rw [hsl]
            split_ifs <;> first | rfl | (exfalso; omega)
          · rw [List.getElem?_append_right (by rw [hLs]; omega), hLs] at hb
            simp only [lettersAt, List.getElem?_map, Option.map_eq_some_iff] at hb
            obtain ⟨t', ht', rfl⟩ := hb
            obtain ⟨htl'', htv'⟩ := List.getElem?_eq_some_iff.mp ht'
            simp only [List.length_range] at htl''
            simp only [List.getElem_range] at htv'
            subst htv'
            rw [crossLeftIdx, crossLeftIdx]
            dsimp only
            rw [hsl]
            split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
      · simp only [List.getElem?_cons_succ] at hj
        obtain ⟨hA, hB⟩ := compPairs_bound 𝐖 _ _ (List.mem_of_getElem? hj)
        have ha' := hA a (List.mem_of_getElem? ha)
        have hb' := hB b (List.mem_of_getElem? hb)
        have lo : ∀ x ∈ A ++ B, o + leafCount (Cat.idPorts ws rest.reverse) + 1 ≤ x.1 := by
          intro x hx
          rw [compPairs_offset, List.getElem?_map, Option.map_eq_some_iff] at hj
          obtain ⟨⟨A₀, B₀⟩, -, hAB⟩ := hj
          simp only [Prod.mk.injEq] at hAB
          obtain ⟨rfl, rfl⟩ := hAB
          rcases List.mem_append.mp hx with hx | hx <;>
          · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
            simp [shiftL]
        rw [crossLeftIdx_rec q rest o a (lo a (List.mem_append_left _ (List.mem_of_getElem? ha))) ha',
          crossLeftIdx_rec q rest o b (lo b (List.mem_append_right _ (List.mem_of_getElem? hb))) hb']
        exact crossLeftIdx_band hcol rest hrest _ j k A B a b hj ha hb

end SymPlGH.Paper.Section14Record
