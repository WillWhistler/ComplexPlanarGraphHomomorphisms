module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTree

/-!
# Identities on ports and the crossing of a colour letter from the right are tangles (Lemma 14.40, Lemma 14.22)

The identity on a list of ports pairs each place of its source with the same place of its target
(`tangle_idPorts`). The crossing of a colour letter from the right with one port, `Y A → A Y`
(`PlusCatalogue.crossProgram`), takes the colour letter to the first place of the target and the letter `i` of `Y` to the
place `i + 1` (`tangle_crossP`); and so does the crossing with a list of ports, one port after the other
(`tangle_crossLeftRev`, `tangle_crossLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Box

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The number of letters of a list of ports. -/
def portsLenT (W : WordProgram) (ps : List (ℕ × Bool)) : ℕ := (ps.map fun p => (portWordAt W p).length).sum

/-- **The identity on a list of ports is a tangle**, pairing each place of its source with the same place of its
target. -/
theorem tangle_idPorts (o : ℕ) : ∀ ps : List (ℕ × Bool), ∃ π, Tangle (Cat.plusProgram ws) (Cat.idPorts ws ps) o π ∧
    (runSrc (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = portsLenT (Cat.plusProgram ws) ps ∧
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = portsLenT (Cat.plusProgram ws) ps ∧
    endsAt (Cat.idPorts ws ps) o = [] ∧
    ∀ i, i < portsLenT (Cat.plusProgram ws) ps → π (.s i) = .t i
  | [] => ⟨idTPi, tangle_identity _ o, by
      simp [PlusCatalogue.idPorts, portsLenT, src_identity_length, portWordAt_emptyAddr_length_t],
      by simp [PlusCatalogue.idPorts, portsLenT, tgt_identity_length, portWordAt_emptyAddr_length_t], rfl,
      fun i hi => by simp [portsLenT] at hi⟩
  | [p] => ⟨idTPi, tangle_identity _ o, by simp [PlusCatalogue.idPorts, portsLenT, src_identity_length],
      by simp [PlusCatalogue.idPorts, portsLenT, tgt_identity_length], rfl, fun i _ => rfl⟩
  | p :: q :: ps => by
    obtain ⟨π', h', hs', ht', he', hπ'⟩ := tangle_idPorts (o + 1) (q :: ps)
    have h := (tangle_identity (S := P.R.signature) (ws := Cat.plusProgram ws) p o).tensor h'
    have hl : portsLenT (Cat.plusProgram ws) (p :: q :: ps) =
        (portWordAt (Cat.plusProgram ws) p).length + portsLenT (Cat.plusProgram ws) (q :: ps) := by
      simp [portsLenT]
    refine ⟨_, h, ?_, ?_, ?_, fun i hi => ?_⟩
    · show (runSrc _ (CExpr.identity (S := P.R.signature) p) o ++ runSrc _ (Cat.idPorts ws (q :: ps)) (o + 1)).length = _
      rw [List.length_append, src_identity_length, hs', hl]
    · show (runTgt _ (CExpr.identity (S := P.R.signature) p) o ++ runTgt _ (Cat.idPorts ws (q :: ps)) (o + 1)).length = _
      rw [List.length_append, tgt_identity_length, ht', hl]
    · show endsAt (CExpr.tensor (.identity p) (Cat.idPorts ws (q :: ps))) o = []
      rw [endsAt_tensor]; exact he'
    · rw [hl] at hi
      simp only [tensorTPi, src_identity_length, tgt_identity_length]
      split
      · rfl
      · next hh =>
        rw [hπ' _ (by omega)]
        simp only [TPt.shift]; congr 1; omega

theorem catAddr_port_length'' {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) (s c after : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c after, false)).length =
      (portWordAt (Cat.plusProgram ws) q).length + 1 := by
  have h := catAddr_port_length (Cat := Cat) (ws := ws) (Y := (q.1, !q.2)) hq s c after
  simp only [Bool.not_not] at h
  rw [h]
  obtain ⟨a, b⟩ := q
  cases b <;> simp [portWordAt, WordNode.dualWord]

/-- **The crossing of a colour letter from the right with one port**: the colour letter goes to the first place of the
target, the letter `i` of the port to the place `i + 1`. -/
theorem tangle_crossP {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) {s c : Bool} (hcol : Cat.colourLetter s c ∈ Cat.letters)
    (o : ℕ) : ∃ π, Tangle (Cat.plusProgram ws) (Cat.crossProgram ws s c q) o π ∧
      (runSrc (Cat.plusProgram ws) (Cat.crossProgram ws s c q) o).length = (portWordAt (Cat.plusProgram ws) q).length + 1 ∧
      (runTgt (Cat.plusProgram ws) (Cat.crossProgram ws s c q) o).length = (portWordAt (Cat.plusProgram ws) q).length + 1 ∧
      endsAt (Cat.crossProgram ws s c q) o = [] ∧
      π (.s (portWordAt (Cat.plusProgram ws) q).length) = .t 0 ∧
      ∀ i, i < (portWordAt (Cat.plusProgram ws) q).length → π (.s i) = .t (i + 1) := by
  set L := (portWordAt (Cat.plusProgram ws) q).length with hL
  have hs := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c true
  have ht := catAddr_port_length'' (Cat := Cat) (ws := ws) hq s c false
  have hne : ((Cat.catAddr ws q.1 q.2 s c true, false).2 && (Cat.catAddr ws q.1 q.2 s c false, false).2 &&
      (Cat.catAddr ws q.1 q.2 s c true, false) == (Cat.catAddr ws q.1 q.2 s c false, false)) = false := rfl
  obtain ⟨inv, h⟩ := tangle_table (S := P.R.signature) (ws := Cat.plusProgram ws) Cat.crossLabel _ _ o hne
    (by rw [hs, ht])
  have htc : ∀ j, tableCont (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false) (L + 1) j =
      (j + L) % (L + 1) := by
    intro j
    have := catAddr_tableCont (Cat := Cat) (ws := ws) (Y := (q.1, !q.2)) hq hcol j
    simp only [Bool.not_not] at this
    have e : (portWordAt (Cat.plusProgram ws) (q.1, !q.2)).length = L := by
      obtain ⟨a, b⟩ := q; cases b <;> simp [hL, portWordAt, WordNode.dualWord]
    rw [e] at this; exact this
  have hsrc : (runSrc (Cat.plusProgram ws) (Cat.crossProgram ws s c q) o).length = L + 1 := by
    show (lettersAt o _ false).length = _; rw [lettersAt_length_z, hs]
  have htgt : (runTgt (Cat.plusProgram ws) (Cat.crossProgram ws s c q) o).length = L + 1 := by
    show ((List.range _).map _).length = _; rw [List.length_map, List.length_range, ht]
  have hends : endsAt (Cat.crossProgram ws s c q) o = [] := by
    simp only [PlusCatalogue.crossProgram, endsAt, leavesFrom, List.filterMap_cons, List.filterMap_nil, hne]; rfl
  have hpt : ∀ j, tableTPi (tableCont (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws q.1 q.2 s c true, false)).length) inv (.t j) =
      .s ((j + L) % (L + 1)) := fun j => by simp only [tableTPi, hs]; rw [← hL, htc]
  refine ⟨_, h, hsrc, htgt, hends, ?_, fun i hi => ?_⟩
  · have e := h.invol (.t 0) (show 0 < (runTgt _ (Cat.crossProgram ws s c q) o).length by rw [htgt]; omega)
    rw [hpt 0, show (0 + L) % (L + 1) = L by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)] at e
    exact e
  · have e := h.invol (.t (i + 1)) (show i + 1 < (runTgt _ (Cat.crossProgram ws s c q) o).length by rw [htgt]; omega)
    rw [hpt (i + 1), show (i + 1 + L) % (L + 1) = i by
      rw [show i + 1 + L = i + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at e
    exact e

theorem portsLenT_reverse (W : WordProgram) (l : List (ℕ × Bool)) : portsLenT W l.reverse = portsLenT W l := by
  simp [portsLenT, List.sum_reverse]

theorem portsLenT_cons (W : WordProgram) (q : ℕ × Bool) (l : List (ℕ × Bool)) :
    portsLenT W (q :: l) = (portWordAt W q).length + portsLenT W l := by simp [portsLenT]

/-- **The crossing of a colour letter from the right with a list of ports given in reverse order** is a tangle: the
colour letter goes to the first place of the target, the letter `i` of the string to the place `i + 1`. -/
theorem tangle_crossLeftRev {s c : Bool} (hcol : Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (l : List (ℕ × Bool)) (o : ℕ), (∀ q ∈ l, q.1 < Cat.n1 ws) →
      ∃ π, Tangle (Cat.plusProgram ws) (Cat.crossLeftRev ws s c l) o π ∧
        (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c l) o).length = portsLenT (Cat.plusProgram ws) l + 1 ∧
        (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c l) o).length = portsLenT (Cat.plusProgram ws) l + 1 ∧
        endsAt (Cat.crossLeftRev ws s c l) o = [] ∧
        π (.s (portsLenT (Cat.plusProgram ws) l)) = .t 0 ∧
        ∀ i, i < portsLenT (Cat.plusProgram ws) l → π (.s i) = .t (i + 1)
  | [], o, _ => ⟨idTPi, tangle_identity _ o,
      by simp [PlusCatalogue.crossLeftRev, src_identity_length, colourPort_length hcol, portsLenT],
      by simp [PlusCatalogue.crossLeftRev, tgt_identity_length, colourPort_length hcol, portsLenT], rfl,
      by simp [portsLenT, idTPi], fun i hi => by simp [portsLenT] at hi⟩
  | q :: rest, o, hl => by
    rw [show Cat.crossLeftRev ws s c (q :: rest) = .comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c q))
      (.tensor (Cat.crossLeftRev ws s c rest) (.identity q)) from rfl]
    obtain ⟨π1, h1, h1s, h1t, h1e, h1p⟩ := tangle_idPorts (Cat := Cat) (ws := ws) o rest.reverse
    rw [portsLenT_reverse] at h1s h1t h1p
    obtain ⟨π2, h2, h2s, h2t, h2e, h2c, h2p⟩ := tangle_crossP (Cat := Cat) (ws := ws) (q := q)
      (hl q (List.mem_cons_self ..)) hcol (o + leafCount (Cat.idPorts ws rest.reverse))
    have hF := h1.tensor h2
    rw [h1s, h1t] at hF
    set F := CExpr.tensor (Cat.idPorts ws rest.reverse) (Cat.crossProgram ws s c q)
    obtain ⟨π3, h3, h3s, h3t, h3e, h3c, h3p⟩ := tangle_crossLeftRev hcol rest (o + leafCount F)
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    have hG := h3.tensor (tangle_identity (ws := (Cat.plusProgram ws)) q (o + leafCount F + leafCount (Cat.crossLeftRev ws s c rest)))
    rw [h3s, h3t] at hG
    set G := CExpr.tensor (Cat.crossLeftRev ws s c rest) (CExpr.identity (S := P.R.signature) q)
    set πF := tensorTPi (portsLenT (Cat.plusProgram ws) rest) (portsLenT (Cat.plusProgram ws) rest) (o + leafCount (Cat.idPorts ws rest.reverse)) π1 π2 with hπF
    set πG := tensorTPi ((portsLenT (Cat.plusProgram ws) rest) + 1) ((portsLenT (Cat.plusProgram ws) rest) + 1) (o + leafCount F + leafCount (Cat.crossLeftRev ws s c rest)) π3 idTPi
      with hπG
    have hFt : (runTgt (Cat.plusProgram ws) F o).length = (portsLenT (Cat.plusProgram ws) rest) + ((portWordAt (Cat.plusProgram ws) q).length + 1) := by
      show (runTgt (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o ++ runTgt (Cat.plusProgram ws) (Cat.crossProgram ws s c q) _).length = _
      rw [List.length_append, h1t, h2t]
    have hGs : (runSrc (Cat.plusProgram ws) G (o + leafCount F)).length = (portsLenT (Cat.plusProgram ws) rest) + 1 + (portWordAt (Cat.plusProgram ws) q).length := by
      show (runSrc (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) _ ++ runSrc (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) q) _).length = _
      rw [List.length_append, h3s, src_identity_length]
    -- inverse values on the targets
    have i1 : ∀ k, k < (portsLenT (Cat.plusProgram ws) rest) → π1 (.t k) = .s k := fun k hk => by
      rw [← h1p k hk, h1.invol (.s k) (show k < (runSrc (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o).length by rw [h1s]; exact hk)]
    have i2a : π2 (.t 0) = .s (portWordAt (Cat.plusProgram ws) q).length := by
      rw [← h2c, h2.invol (.s (portWordAt (Cat.plusProgram ws) q).length) (show (portWordAt (Cat.plusProgram ws) q).length < (runSrc (Cat.plusProgram ws) (Cat.crossProgram ws s c q) (o + leafCount (Cat.idPorts ws rest.reverse))).length by rw [h2s]; omega)]
    have i2b : ∀ i, i < (portWordAt (Cat.plusProgram ws) q).length → π2 (.t (i + 1)) = .s i := fun i hi => by
      rw [← h2p i hi, h2.invol (.s i) (show i < (runSrc (Cat.plusProgram ws) (Cat.crossProgram ws s c q) (o + leafCount (Cat.idPorts ws rest.reverse))).length by rw [h2s]; omega)]
    have hC : (∀ k, k < (runTgt (Cat.plusProgram ws) F o).length → (πF (.t k)).NotT) ∨
        (∀ k, k < (runSrc (Cat.plusProgram ws) G (o + leafCount F)).length → (πG (.s k)).NotS) := by
      left
      intro k hk
      rw [hFt] at hk
      simp only [hπF, tensorTPi]
      split
      · next h => rw [i1 k h]; trivial
      · next h =>
        rcases Nat.eq_zero_or_pos (k - (portsLenT (Cat.plusProgram ws) rest)) with h0 | h0
        · rw [h0, i2a]; trivial
        · rw [show k - (portsLenT (Cat.plusProgram ws) rest) = (k - (portsLenT (Cat.plusProgram ws) rest) - 1) + 1 by omega, i2b _ (by omega)]; trivial
    have hE := Tangle.comp hF hG (by rw [hFt, hGs]; omega) hC
    have hN : portsLenT (Cat.plusProgram ws) (q :: rest) = (portWordAt (Cat.plusProgram ws) q).length + (portsLenT (Cat.plusProgram ws) rest) := portsLenT_cons (Cat.plusProgram ws) q rest
    refine ⟨_, hE, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · show (runSrc (Cat.plusProgram ws) (Cat.idPorts ws rest.reverse) o ++ runSrc (Cat.plusProgram ws) (Cat.crossProgram ws s c q) _).length = _
      rw [List.length_append, h1s, h2s, hN]; omega
    · show (runTgt (Cat.plusProgram ws) (Cat.crossLeftRev ws s c rest) _ ++ runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) q) _).length = _
      rw [List.length_append, h3t, tgt_identity_length, hN]; omega
    · show endsAt (CExpr.comp F G) o = []
      rw [endsAt_comp, endsAt_tensor, endsAt_tensor, h1e, h2e, h3e]; rfl
    · rw [hN]
      show tangleCompF πF πG (.s ((portWordAt (Cat.plusProgram ws) q).length + (portsLenT (Cat.plusProgram ws) rest))) = _
      have e1 : πF (.s ((portWordAt (Cat.plusProgram ws) q).length + (portsLenT (Cat.plusProgram ws) rest))) = .t (portsLenT (Cat.plusProgram ws) rest) := by
        simp only [hπF, tensorTPi, show ¬ (portWordAt (Cat.plusProgram ws) q).length + (portsLenT (Cat.plusProgram ws) rest) < (portsLenT (Cat.plusProgram ws) rest) by omega, ↓reduceIte, show (portWordAt (Cat.plusProgram ws) q).length + (portsLenT (Cat.plusProgram ws) rest) - (portsLenT (Cat.plusProgram ws) rest) = (portWordAt (Cat.plusProgram ws) q).length by omega, h2c,
          TPt.shift]; congr 1; omega
      have e2 : πG (.s (portsLenT (Cat.plusProgram ws) rest)) = .t 0 := by simp only [hπG, tensorTPi, show (portsLenT (Cat.plusProgram ws) rest) < (portsLenT (Cat.plusProgram ws) rest) + 1 by omega, ↓reduceIte, h3c]
      rw [tangleCompF_of_t e1 (by rw [e2]; trivial), e2]
    · rw [hN] at hi
      show tangleCompF πF πG (.s i) = _
      by_cases h : i < (portsLenT (Cat.plusProgram ws) rest)
      · have e1 : πF (.s i) = .t i := by simp only [hπF, tensorTPi, h, ↓reduceIte, h1p i h]
        have e2 : πG (.s i) = .t (i + 1) := by
          simp only [hπG, tensorTPi, show i < (portsLenT (Cat.plusProgram ws) rest) + 1 by omega, ↓reduceIte, h3p i h]
        rw [tangleCompF_of_t e1 (by rw [e2]; trivial), e2]
      · have e1 : πF (.s i) = .t (i + 1) := by
          simp only [hπF, tensorTPi, h, ↓reduceIte, h2p (i - (portsLenT (Cat.plusProgram ws) rest)) (by omega), TPt.shift]; congr 1; omega
        have e2 : πG (.s (i + 1)) = .t (i + 1) := by
          simp only [hπG, tensorTPi, show ¬ i + 1 < (portsLenT (Cat.plusProgram ws) rest) + 1 by omega, ↓reduceIte, idTPi, TPt.shift]; congr 1; omega
        rw [tangleCompF_of_t e1 (by rw [e2]; trivial), e2]

/-- **The crossing of a colour letter from the right with a list of ports.** -/
theorem tangle_crossLeft {s c : Bool} (hcol : Cat.colourLetter s c ∈ Cat.letters) (l : List (ℕ × Bool)) (o : ℕ)
    (hl : ∀ q ∈ l, q.1 < Cat.n1 ws) :
    ∃ π, Tangle (Cat.plusProgram ws) (Cat.crossLeft ws s c l) o π ∧
      (runSrc (Cat.plusProgram ws) (Cat.crossLeft ws s c l) o).length = portsLenT (Cat.plusProgram ws) l + 1 ∧
      (runTgt (Cat.plusProgram ws) (Cat.crossLeft ws s c l) o).length = portsLenT (Cat.plusProgram ws) l + 1 ∧
      endsAt (Cat.crossLeft ws s c l) o = [] ∧
      π (.s (portsLenT (Cat.plusProgram ws) l)) = .t 0 ∧
      ∀ i, i < portsLenT (Cat.plusProgram ws) l → π (.s i) = .t (i + 1) := by
  have := tangle_crossLeftRev (Cat := Cat) (ws := ws) hcol l.reverse o (fun q hq => hl q (List.mem_reverse.mp hq))
  rw [portsLenT_reverse] at this
  exact this

end Box

end SymPlGH.Paper.Section14Record
