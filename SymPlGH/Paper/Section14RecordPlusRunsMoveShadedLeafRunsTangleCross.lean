module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleZigzag
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleOcc
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance
public import SymPlGH.Paper.Section14RecordPlusClose

/-!
# The crossing of a colour letter with one port, and partners found from runs (Lemma 14.40, Lemma 14.22)

In a tangle the partner of a boundary point is the other boundary point on its run (`Tangle.pi_eq`), so a pairing
need not be computed: a run that joins two boundary points names them partners. The crossing of the colour letter of
the side `s` with a port `Y` from the left, `A Y → Y A` (`PlusCatalogue.crossRight` on one port), is a tangle whose
pairing takes the colour letter to the last place of the target and the letter `i` of `Y` to the place `i`
(`tangle_crossRight_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pi

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- **The partner of a boundary point of a tangle is the other boundary point on its run.** -/
theorem Tangle.pi_eq {c : CExpr S} {o : ℕ} {π : TPt → TPt} (h : Tangle ws c o π) {b b' : TPt}
    (hb : b.Valid ws c o) (hb' : b'.Valid ws c o) (hne : b' ≠ b)
    (hl : LinkedAt ws c o (b.letter ws c o) (b'.letter ws c o)) : π b = b' := by
  rcases h.exact hb hb' hl with h1 | h1
  · exact absurd h1 hne
  · exact h1.symm

end Pi

section Cross

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The crossing of a colour letter with one port is the zigzag**, with its ports. -/
theorem crossRight_one_eq (s c : Bool) (Y : ℕ × Bool) :
    Cat.crossRight ws s c [Y] = .comp (.tensor (zigzagE Y (Cat.colourPort ws s c)
        (Cat.catAddr ws Y.1 (!Y.2) s c true, false) (Cat.catAddr ws Y.1 (!Y.2) s c false, false) Cat.crossLabel)
      (.identity (Cat.emptyAddr ws, false))) (.tensor (.identity Y) (.identity (Cat.colourPort ws s c))) := rfl

variable {Cat ws}

theorem colourPort_length {s c : Bool} (hcol : Cat.colourLetter s c ∈ Cat.letters) :
    (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).length = 1 := by
  simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ hcol]

theorem catAddr_port_length {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) (s c after : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws Y.1 (!Y.2) s c after, false)).length =
      (portWordAt (Cat.plusProgram ws) Y).length + 1 := by
  have hd : (portWordAt (Cat.plusProgram ws) (Y.1, !Y.2)).length = (portWordAt (Cat.plusProgram ws) Y).length := by
    obtain ⟨q, b⟩ := Y
    cases b <;> simp [portWordAt, WordNode.dualWord]
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws Y.1 hY,
    PlusCatalogue.word_portNode Cat ws Y.1 hY]
  split <;> simp [portWordAt] at hd ⊢ <;> omega

theorem catAddr_tableCont {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) {s c : Bool}
    (hcol : Cat.colourLetter s c ∈ Cat.letters) (j : ℕ) :
    tableCont (Cat.plusProgram ws) (Cat.catAddr ws Y.1 (!Y.2) s c true, false)
        (portWordAt (Cat.plusProgram ws) Y).length.succ j =
      (j + (portWordAt (Cat.plusProgram ws) Y).length) % ((portWordAt (Cat.plusProgram ws) Y).length + 1) := by
  unfold tableCont
  simp only [Bool.false_eq_true, ↓reduceIte, PlusCatalogue.node_catAddr ws Y.1 hY, Cat.word_leafAddr ws _ hcol,
    List.length_singleton]
  congr 1

/-- **The crossing of a colour letter with one port from the left is a tangle**: the colour letter goes to the last
place of the target, the letter `i` of the port to the place `i`. -/
theorem tangle_crossRight_one {Y : ℕ × Bool} (hY : Y.1 < Cat.n1 ws) {s c : Bool}
    (hcol : Cat.colourLetter s c ∈ Cat.letters) (o : ℕ) :
    ∃ π, Tangle (Cat.plusProgram ws) (Cat.crossRight ws s c [Y]) o π ∧
      (runSrc (Cat.plusProgram ws) (Cat.crossRight ws s c [Y]) o).length =
        (portWordAt (Cat.plusProgram ws) Y).length + 1 ∧
      (runTgt (Cat.plusProgram ws) (Cat.crossRight ws s c [Y]) o).length =
        (portWordAt (Cat.plusProgram ws) Y).length + 1 ∧
      endsAt (Cat.crossRight ws s c [Y]) o = [] ∧
      π (.s 0) = .t (portWordAt (Cat.plusProgram ws) Y).length ∧
      ∀ i, i < (portWordAt (Cat.plusProgram ws) Y).length → π (.s (i + 1)) = .t i := by
  set W := Cat.plusProgram ws
  set L := (portWordAt W Y).length with hL
  set cp := Cat.colourPort ws s c
  set ts : ℕ × Bool := (Cat.catAddr ws Y.1 (!Y.2) s c true, false)
  set tt : ℕ × Bool := (Cat.catAddr ws Y.1 (!Y.2) s c false, false)
  have hcp : (portWordAt W cp).length = 1 := colourPort_length hcol
  have hts : (portWordAt W ts).length = L + 1 := catAddr_port_length hY s c true
  have htt : (portWordAt W tt).length = L + 1 := catAddr_port_length hY s c false
  have htc : ∀ j, j < L + 1 → tableCont W ts (portWordAt W ts).length j = (j + L) % (L + 1) := by
    intro j _; rw [hts]; exact catAddr_tableCont hY hcol j
  have hne : (ts.2 && tt.2 && ts == tt) = false := rfl
  have hZ := tangle_zigzag (S := P.R.signature) (ws := W) Y cp ts tt Cat.crossLabel o hcp hts htt htc hne
  have hE0 : (portWordAt W (Cat.emptyAddr ws, false)).length = 0 := portWordAt_emptyAddr_length_t Cat ws
  have hF := hZ.tensor (tangle_identity (ws := W) (Cat.emptyAddr ws, false) (o + leafCount (zigzagE (S := P.R.signature) Y cp ts tt Cat.crossLabel)))
  set Z := zigzagE (S := P.R.signature) Y cp ts tt Cat.crossLabel
  set F : CExpr P.R.signature := .tensor Z (.identity (Cat.emptyAddr ws, false))
  set oG := o + leafCount F
  have hG := (tangle_identity (S := P.R.signature) (ws := W) Y oG).tensor
    (tangle_identity (ws := W) cp (oG + leafCount (CExpr.identity (S := P.R.signature) Y)))
  have hZs : (runSrc W Z o).length = L + 1 := by
    show (runSrc W (CExpr.tensor (S := P.R.signature) (.cup Y) (.tensor (.identity cp) (.identity Y))) o).length = _
    rw [zz_src1, hcp]; simp [lettersAt_length_z, ← hL]; omega
  have hZt : (runTgt W Z o).length = L + 1 := by
    show (runTgt W (CExpr.tensor (S := P.R.signature) (.identity Y) (.tensor (.identity cp) (.cap Y))) (o + 6)).length = _
    rw [zz_tgt3, hcp]; simp [lettersAt_length_z, ← hL]
  have hFt : (runTgt W F o).length = L + 1 := by
    show (runTgt W Z o ++ runTgt W (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) _).length = _
    rw [List.length_append, hZt]
    show L + 1 + (lettersAt _ (portWordAt W (Cat.emptyAddr ws, false)).length false).length = _
    rw [hE0]; rfl
  have hGs : (runSrc W (CExpr.tensor (S := P.R.signature) (.identity Y) (.identity cp)) oG).length = L + 1 := by
    show (lettersAt _ (portWordAt W Y).length false ++ lettersAt _ (portWordAt W cp).length false).length = _
    rw [List.length_append, lettersAt_length_z, lettersAt_length_z, hcp]
  have hm : (runTgt W F o).length = (runSrc W (CExpr.tensor (S := P.R.signature) (.identity Y) (.identity cp)) oG).length := by
    rw [hFt, hGs]
  have hC : (∀ k, k < (runTgt W F o).length →
      (tensorTPi (runSrc W Z o).length (runTgt W Z o).length (o + leafCount Z) (zigzagTPi L) idTPi (.t k)).NotT) ∨
      (∀ k, k < (runSrc W (CExpr.tensor (S := P.R.signature) (.identity Y) (.identity cp)) oG).length →
        (tensorTPi (runSrc W (CExpr.identity (S := P.R.signature) Y) oG).length
          (runTgt W (CExpr.identity (S := P.R.signature) Y) oG).length
          (oG + leafCount (CExpr.identity (S := P.R.signature) Y)) idTPi idTPi (.s k)).NotS) := by
    left
    intro k hk
    rw [hFt] at hk
    simp only [tensorTPi, hZt, show k < L + 1 from hk, ↓reduceIte, zigzagTPi]
    split <;> trivial
  refine ⟨_, Tangle.comp hF hG hm hC, ?_, ?_, ?_, ?_, ?_⟩
  · show (runSrc W Z o ++ runSrc W (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) _).length = _
    rw [List.length_append, hZs]
    show L + 1 + (lettersAt _ (portWordAt W (Cat.emptyAddr ws, false)).length false).length = _
    rw [hE0]; rfl
  · show (runTgt W (CExpr.tensor (S := P.R.signature) (.identity Y) (.identity cp)) oG).length = _
    show (lettersAt _ (portWordAt W Y).length false ++ lettersAt _ (portWordAt W cp).length false).length = _
    rw [List.length_append, lettersAt_length_z, lettersAt_length_z, hcp]
  · have e1 : endsAt Z o = [] := by
      simp only [Z, zigzagE, endsAt, leavesFrom, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hne]
      rfl
    show endsAt (CExpr.comp F _) o = []
    rw [endsAt_comp, endsAt_tensor, e1]; rfl
  · simp only [tangleCompPi]
    rw [tangleCompF_of_t (k := L) (by simp [tensorTPi, hZs, zigzagTPi, ← hL])
      (by simp [tensorTPi, lettersAt_length_z, runSrc, runTgt, idTPi, TPt.shift, TPt.NotS, ← hL])]
    simp [tensorTPi, runSrc, runTgt, lettersAt_length_z, idTPi, TPt.shift, ← hL]
  · intro i hi
    simp only [tangleCompPi]
    rw [tangleCompF_of_t (k := i) (by simp [tensorTPi, hZs, zigzagTPi]; omega)
      (by simp [tensorTPi, lettersAt_length_z, runSrc, runTgt, idTPi, TPt.shift, TPt.NotS, hi, ← hL])]
    simp [tensorTPi, runSrc, runTgt, lettersAt_length_z, idTPi, TPt.shift, hi, ← hL]

end Cross

end SymPlGH.Paper.Section14Record
