module

public import SymPlGH.Paper.Section14DiscStageA
public import SymPlGH.Paper.Section14DiscLinkedShapes

/-!
# The local tensors of the discs: their turns and their sides (Section 14.10, Lemma 14.55)

A local tensor of the discs (`LocalShape`) has its cups and caps on colour letters, and its crossings are crossings of
colour letters: its turn letters lie on the colour wires (`localPiece_turnColour`). For the bit of a
letter `x₀`, when no leg of a block of a local tensor carries the bit, no letter of its sides does
(`localPiece_clear`): the sides of a block are its legs; the sides of the last local tensor of a detached tree are the
source of its inclusion and colour letters; the sides of a listed readout with the loop passing its string are colour
letters, the source of the readout, and the letters passed by the crossing of the loop from the outputs of the
readout (`readPiece_clear`), which the cap of the dual colour with the loop passes on to its front (`readCapPiece`);
the sides of an equality tensor with the cup of the colour are its source and colour letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## The leaves of the local tensors -/

/-- **The leaves of an expression carry their turns on the colour wires**: only caps and cups of colour letters. -/
def ColourBends (c : CExpr P.R.signature) (o : ℕ) : Prop :=
  ∀ e ∈ leavesFrom c o, (∀ q, e.2 = .cap q → ∃ s cc, q = Cat.colourPort ws s cc) ∧
    ∀ q, e.2 = .cup q → ∃ s cc, q = Cat.colourPort ws s cc

theorem colourBends_comp {f g : CExpr P.R.signature} {o : ℕ} (hf : ColourBends Cat ws f o)
    (hg : ColourBends Cat ws g (o + leafCount f)) : ColourBends Cat ws (.comp f g) o := fun e he => by
  simp only [leavesFrom, List.mem_append] at he
  exact he.elim (hf e) (hg e)

theorem colourBends_tensor {f g : CExpr P.R.signature} {o : ℕ} (hf : ColourBends Cat ws f o)
    (hg : ColourBends Cat ws g (o + leafCount f)) : ColourBends Cat ws (.tensor f g) o := fun e he => by
  simp only [leavesFrom, List.mem_append] at he
  exact he.elim (hf e) (hg e)

theorem colourBends_leaf {c : CExpr P.R.signature} (h1 : ∀ q, c ≠ .cap q) (h2 : ∀ q, c ≠ .cup q)
    (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g) (o : ℕ) : ColourBends Cat ws c o := by
  intro e he
  cases c <;> simp_all [leavesFrom]

theorem colourBends_colourCup (s cc : Bool) (o : ℕ) : ColourBends Cat ws (.cup (Cat.colourPort ws s cc)) o := by
  intro e he
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  refine ⟨fun q h => ?_, fun q h => ?_⟩
  · simp at h
  · simp at h; exact ⟨s, cc, h.symm⟩

theorem colourBends_colourCap (s cc : Bool) (o : ℕ) : ColourBends Cat ws (.cap (Cat.colourPort ws s cc)) o := by
  intro e he
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  refine ⟨fun q h => ?_, fun q h => ?_⟩
  · simp at h; exact ⟨s, cc, h.symm⟩
  · simp at h

theorem colourBends_readsAt {lg : ℕ → Letter → CExpr P.R.signature} (hf : LegForm Cat ws lg) :
    ∀ (w : Word) (off o : ℕ), ColourBends Cat ws (Cat.readsAt ws lg off w) o
  | [], off, o => colourBends_leaf Cat ws (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) o
  | a :: w, off, o => colourBends_tensor Cat ws (by
      rcases hf off a with h | h | h <;> rw [h] <;>
        exact colourBends_leaf Cat ws (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) o) (colourBends_readsAt hf w (off + 1) _)

theorem colourBends_wrapOcc {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (hf : LegForm Cat ws lg) (o : ℕ) : ColourBends Cat ws (Cat.wrapOcc ws lg k u v) o :=
  colourBends_comp Cat ws (colourBends_readsAt Cat ws hf u 0 o)
    (colourBends_comp Cat ws (colourBends_leaf Cat ws (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) _) (colourBends_readsAt Cat ws hf v _ _))

theorem colourBends_identity (p : ℕ × Bool) (o : ℕ) : ColourBends Cat ws (.identity p) o :=
  colourBends_leaf Cat ws (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) o

theorem colourBends_table (l : ℕ) (s t : ℕ × Bool) (o : ℕ) : ColourBends Cat ws (.table l s t) o :=
  colourBends_leaf Cat ws (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) o

/-- **A local tensor of the discs has no cap, and its cups are cups of colour letters.** -/
theorem colourBends_local {a : Piece P} (ha : LocalShape Cat ws a) (o : ℕ) : ColourBends Cat ws a.expr o := by
  cases ha with
  | block lg k u v h => exact colourBends_wrapOcc Cat ws h.2.1 o
  | top s U lg₀ lg₁ lg₂ k₀ k₁ k₂ h₀ h₁ h₂ =>
      simp only [topPiece]
      exact colourBends_comp Cat ws (colourBends_wrapOcc Cat ws h₀.2.1 o)
        (colourBends_comp Cat ws (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _)
            (colourBends_tensor Cat ws (colourBends_wrapOcc Cat ws h₁.2.1 _) (colourBends_identity Cat ws _ _)))
          (colourBends_tensor Cat ws (colourBends_comp Cat ws (colourBends_tensor Cat ws
              (colourBends_identity Cat ws _ _) (colourBends_colourCup Cat ws _ _ _))
              (colourBends_tensor Cat ws (colourBends_wrapOcc Cat ws h₂.2.1 _) (colourBends_identity Cat ws _ _)))
            (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _) (colourBends_identity Cat ws _ _))))
  | readCap s k p lg kk h hp hw =>
      simp only [readCapPiece, readPiece, PlusCatalogue.crossLeft, List.reverse_singleton, PlusCatalogue.crossLeftRev,
        PlusCatalogue.idPorts, List.reverse_nil, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram]
      exact colourBends_comp Cat ws (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _)
          (colourBends_comp Cat ws (colourBends_tensor Cat ws (colourBends_wrapOcc Cat ws h.2.1 _)
              (colourBends_identity Cat ws _ _))
            (colourBends_comp Cat ws (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _)
                (colourBends_table Cat ws _ _ _ _))
              (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _) (colourBends_identity Cat ws _ _)))))
        (colourBends_tensor Cat ws (colourBends_colourCap Cat ws _ _ _) (colourBends_identity Cat ws _ _))
  | dupCup s lg kk h =>
      simp only [dupCupPiece]
      exact colourBends_comp Cat ws (colourBends_wrapOcc Cat ws h.2.1 o)
        (colourBends_tensor Cat ws (colourBends_identity Cat ws _ _)
          (colourBends_tensor Cat ws (colourBends_colourCup Cat ws _ _ _) (colourBends_identity Cat ws _ _)))

/-! ## The turn letters of the local tensors -/

section Turns

variable {Cat} {r : Record}

/-- A letter of a leaf of `D` whose letter of the datum is a colour letter is on a colour wire. -/
theorem colourTurnC_of_leaf (hinj : Cat.LettersApart) {D c : CExpr P.R.signature} {o' j : ℕ} {s cc : Bool}
    (hD : (o', c) ∈ leavesFrom D 0)
    (hl : leafLetterF Cat r.program c j = some (P.X.letterOf (Cat.colourLetter s cc))) :
    ColourTurnC Cat r.program D (o', j) := by
  unfold ColourTurnC
  have := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup D 0) hD j
  simp only at this
  rw [this, hl]
  simp [colF, colourW_letter hinj (Cat.colourLetter_mem s cc), isColour_colourLetter]

/-- **The turn letters of a local tensor of the discs are on the colour wires**, in an expression `D` whose crossings
are crossings of colour letters. -/
theorem localPiece_turnColour (hinj : Cat.LettersApart) {D : CExpr P.R.signature} (hX : ColTables Cat r.program D)
    {a : Piece P} {o : ℕ} (ha : LocalShape Cat r.program a) (hs : SitsAt Cat r.program D a.expr o) :
    ∀ e ∈ leavesFrom a.expr o, ∀ y, TurnLetterOf (Cat.plusProgram r.program) e.2 e.1 y →
      ColourTurnC Cat r.program D y := by
  rintro ⟨o', c⟩ he y hy
  have hD : (o', c) ∈ leavesFrom D 0 := hs.2.1 _ he
  have hb := colourBends_local Cat r.program ha o _ he
  rcases hy with ⟨q, hq, hy⟩ | ⟨q, hq, hy⟩ | ⟨l, s, t, hq, rfl⟩
  · simp only at hq hy
    subst hq
    obtain ⟨sc, cc, rfl⟩ := hb.2 q rfl
    have hy' : y = (o', 0) := by
      simp [runTgt, lettersAt, word_colourPort] at hy
      first | exact hy | (rcases hy with h | h <;> exact h)
    subst hy'
    exact colourTurnC_of_leaf hinj hD (s := sc) (cc := cc) (by simp [leafLetterF, word_colourPort])
  · simp only at hq hy
    subst hq
    obtain ⟨sc, cc, rfl⟩ := hb.1 q rfl
    have hy' : y = (o', 0) := by
      simp [runSrc, lettersAt, word_colourPort] at hy
      exact hy
    subst hy'
    exact colourTurnC_of_leaf hinj hD (s := sc) (cc := cc) (by simp [leafLetterF, word_colourPort])
  · simp only at hq
    subst hq
    obtain ⟨Y, A, hsw, htw, ⟨sc, cc, rfl⟩, -⟩ := (hX o' l s t hD).words
    exact colourTurnC_of_leaf hinj hD (s := sc) (cc := cc) (by simp [leafLetterF, htw])

end Turns

/-! ## The sides of the local tensors -/

section Clear

variable {Cat} {r : Record}

theorem readsAt_ne_comp (lg : ℕ → Letter → CExpr P.R.signature) (off : ℕ) (w : Word) (f g : CExpr P.R.signature) :
    Cat.readsAt ws lg off w ≠ .comp f g := by
  cases w <;> simp [PlusCatalogue.readsAt]

/-- A composite whose second arm is a composite with a first arm other than a local tensor is no block. -/
theorem not_startBlock_comp {f g h : CExpr P.R.signature} (hg : ∀ k, g ≠ .occ k) :
    ¬ StartBlock Cat ws (.comp f (.comp g h)) := by
  rintro ⟨lg, k, u, v, -, he⟩
  simp only [PlusCatalogue.wrapOcc, CExpr.comp.injEq] at he
  exact hg k he.2.1

theorem not_startBlock_tensor {f g : CExpr P.R.signature} : ¬ StartBlock Cat ws (.tensor f g) := by
  rintro ⟨lg, k, u, v, -, he⟩
  simp [PlusCatalogue.wrapOcc] at he

theorem not_startBlock_occ {k : Fin P.R.signature.coupons} : ¬ StartBlock Cat ws (.occ k) := by
  rintro ⟨lg, k', u, v, -, he⟩
  simp [PlusCatalogue.wrapOcc] at he

theorem bga_comp {Good : CExpr P.R.signature → ℕ → Prop} {f g : CExpr P.R.signature} {o : ℕ}
    (h : BlocksGoodAt (StartBlock Cat ws) Good (.comp f g) o) (hn : ¬ StartBlock Cat ws (.comp f g)) :
    BlocksGoodAt (StartBlock Cat ws) Good f o ∧ BlocksGoodAt (StartBlock Cat ws) Good g (o + leafCount f) := by
  cases h with
  | block hb _ => exact absurd hb hn
  | comp h1 h2 => exact ⟨h1, h2⟩

theorem bga_tensor {Good : CExpr P.R.signature → ℕ → Prop} {f g : CExpr P.R.signature} {o : ℕ}
    (h : BlocksGoodAt (StartBlock Cat ws) Good (.tensor f g) o) :
    BlocksGoodAt (StartBlock Cat ws) Good f o ∧ BlocksGoodAt (StartBlock Cat ws) Good g (o + leafCount f) := by
  cases h with
  | block hb _ => exact absurd hb (not_startBlock_tensor (Cat := Cat) ws)
  | tensor h1 h2 => exact ⟨h1, h2⟩

/-- **A block of an expression of blocks is good.** -/
theorem bga_wrapOcc {Good : CExpr P.R.signature → ℕ → Prop} {lg : ℕ → Letter → CExpr P.R.signature}
    {k : Fin P.R.signature.coupons} {u v : Word} {o : ℕ}
    (h : BlocksGoodAt (StartBlock Cat ws) Good (Cat.wrapOcc ws lg k u v) o) : Good (Cat.wrapOcc ws lg k u v) o := by
  unfold PlusCatalogue.wrapOcc at h ⊢
  cases h with
  | block _ hg => exact hg
  | comp _ h2 =>
      cases h2 with
      | block hb _ =>
          obtain ⟨lg', k', u', v', -, he⟩ := hb
          simp only [PlusCatalogue.wrapOcc, CExpr.comp.injEq] at he
          cases u' <;> simp [PlusCatalogue.readsAt] at he
      | comp h3 _ =>
          cases h3 with
          | block hb _ => exact absurd hb (not_startBlock_occ (Cat := Cat) ws)

/-- **The letters of the sides of a leaf of colour letters carry no bit.** -/
theorem notBit_colourLeaf (hinj : Cat.LettersApart) {D c : CExpr P.R.signature} {x₀ : ℕ × ℕ} {o' : ℕ} {s cc : Bool}
    (hD : (o', c) ∈ leavesFrom D 0)
    (hc : c = .identity (Cat.colourPort r.program s cc) ∨ c = .cup (Cat.colourPort r.program s cc))
    {y : (ℕ × ℕ) × Bool} (hy : y ∈ runSrc (Cat.plusProgram r.program) c o' ∨ y ∈ runTgt (Cat.plusProgram r.program) c o') :
    ¬ Bit Cat r.program D x₀ y.1 := by
  have hy' : y.1 = (o', 0) := by
    rcases hc with rfl | rfl <;> rcases hy with hy | hy <;>
      simp [runSrc, runTgt, lettersAt, word_colourPort] at hy <;>
      (first | (subst hy; rfl) | (rcases hy with rfl | rfl <;> rfl))
  intro hb
  have hl : leafLetterF Cat r.program c y.1.2 = some (P.X.letterOf (Cat.colourLetter s cc)) := by
    rw [hy']; rcases hc with rfl | rfl <;> simp [leafLetterF, word_colourPort]
  have := bit_not_colour hinj (Cat.colourLetter_mem s cc) (by rw [hy']; exact hD) hl hb
  rw [isColour_colourLetter] at this
  cases this

theorem runTgt_comp' (W : WordProgram) (f g : CExpr P.R.signature) (o : ℕ) :
    runTgt W (.comp f g) o = runTgt W g (o + leafCount f) := rfl

theorem mem_runTgt_tensor (W : WordProgram) (f g : CExpr P.R.signature) (o : ℕ) (y : (ℕ × ℕ) × Bool) :
    y ∈ runTgt W (.tensor f g) o ↔ y ∈ runTgt W f o ∨ y ∈ runTgt W g (o + leafCount f) := List.mem_append

theorem runSrc_comp' (W : WordProgram) (f g : CExpr P.R.signature) (o : ℕ) :
    runSrc W (.comp f g) o = runSrc W f o := rfl

theorem mem_runSrc_tensor (W : WordProgram) (f g : CExpr P.R.signature) (o : ℕ) (y : (ℕ × ℕ) × Bool) :
    y ∈ runSrc W (.tensor f g) o ↔ y ∈ runSrc W f o ∨ y ∈ runSrc W g (o + leafCount f) := List.mem_append

theorem not_startBlock_comp_tensor {f g h : CExpr P.R.signature} : ¬ StartBlock Cat ws (.comp f (.tensor g h)) := by
  rintro ⟨lg, k, u, v, -, he⟩
  simp [PlusCatalogue.wrapOcc] at he

/-- **No letter of the sides of a listed readout with the loop passing its string carries the bit** when no leg of its
block does. -/
theorem readPiece_clear (hinj : Cat.LettersApart) {D : CExpr P.R.signature} (x₀ : ℕ × ℕ)
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram r.program) D 0 x y φ →
      (ColourTurnC Cat r.program D x ↔ ColourTurnC Cat r.program D y))
    {s : Bool} {k p : ℕ} {lg : ℕ → Letter → CExpr P.R.signature} {kk : Fin P.R.signature.coupons}
    (h : BlockLegsOK Cat r.program lg [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
    (hp : p < r.program.length) (hw : (Cat.wl (Cat.readoutWire s k)).length = (Cat.flatW (r.program.word p)).length)
    {o : ℕ}
    (hs : SitsAt Cat r.program D (readPiece Cat r.program s k p
      (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr o)
    (hg : BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) D x₀)
      (readPiece Cat r.program s k p
        (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr o) :
    (∀ y ∈ runSrc (Cat.plusProgram r.program) (readPiece Cat r.program s k p
        (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr o,
        ¬ Bit Cat r.program D x₀ y.1) ∧
      ∀ y ∈ runTgt (Cat.plusProgram r.program) (readPiece Cat r.program s k p
        (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr o,
        ¬ Bit Cat r.program D x₀ y.1 := by
  have hleaf : ∀ e ∈ leavesFrom (readPiece Cat r.program s k p
      (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr o,
      e ∈ leavesFrom D 0 := hs.2.1
  simp only [readPiece, PlusCatalogue.crossLeft, List.reverse_singleton, PlusCatalogue.crossLeftRev,
    PlusCatalogue.idPorts, List.reverse_nil, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram] at hg hleaf hs ⊢
  set W := Cat.plusProgram r.program with hW
  set e := Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) with he
  set q : ℕ × Bool := (Cat.flatAddr r.program p, true) with hqdef
  set sA : ℕ × Bool := (Cat.catAddr r.program q.1 q.2 s false true, false) with hsA
  set tA : ℕ × Bool := (Cat.catAddr r.program q.1 q.2 s false false, false) with htA
  have hq : q.1 < Cat.n1 r.program := flatAddr_lt_n1_of Cat r.program hp
  obtain ⟨h1, -⟩ := bga_comp r.program hg (not_startBlock_comp r.program (fun k e => by cases e))
  have hc := bga_wrapOcc r.program (bga_tensor r.program h1).1
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [runSrc_comp', mem_runSrc_tensor] at hy
    rcases hy with hy | hy
    · exact hc.1 y hy
    · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inl hy)
  · rw [runTgt_comp', runTgt_comp', mem_runTgt_tensor] at hy
    rcases hy with hy | hy
    · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
    · set L := e.tensor (CExpr.identity (Cat.colourPort r.program s false)) with hL
      set oR := o + leafCount L with hoR
      have hTab : (oR + 1, CExpr.table Cat.crossLabel sA tA) ∈ leavesFrom D 0 :=
        hleaf _ (by simp [leavesFrom, hoR, leafCount])
      have hcc : ColCross Cat r.program sA tA := colCross_crossProgram (Cat := Cat) (wsr := r.program) s false hq
      obtain ⟨Y, A, hsY, htY, -, hcont⟩ := hcc.words
      have hsl : (portWordAt W sA).length = (portWordAt W q).length + 1 := by
        simp [hsA, hW, portWordAt, Cat.word_catAddr r.program q.1 hq, word_portNode (Cat := Cat) (ws := r.program) hq]
      have hYm : Y.length = (portWordAt W q).length := by
        have := congrArg List.length hsY
        rw [List.length_append, List.length_singleton, hsl] at this; omega
      have hqm : (portWordAt W q).length = (Cat.wl (Cat.readoutWire s k)).length := by
        rw [hw, hqdef, hW, port_flat hp]; simp [WordNode.dualWord]
      have hte : (runTgt W e o).length = (Cat.wl (Cat.readoutWire s k)).length := wrapOcc_tgt_length Cat r.program h o
      have hemp : (portWordAt W (Cat.emptyAddr r.program, false)).length = 0 := by
        simp [hW, portWordAt, PlusCatalogue.word_emptyAddr]
      have hcp : (portWordAt W (Cat.colourPort r.program s false)).length = 1 := by
        rw [hW, word_colourPort]; rfl
      simp only [runTgt, lettersAt, List.mem_map, List.mem_range] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      have hlc2 : leafCount ((CExpr.identity (Cat.emptyAddr r.program, false)).tensor
          (CExpr.table (S := P.R.signature) Cat.crossLabel sA tA)) = 2 := rfl
      have hlc1 : leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort r.program s false)) = 1 := rfl
      rw [hlc2, hlc1]
      have hband := bit_bandsConst (Cat := Cat) (wsr := r.program) x₀ hcol
      -- the band between the crossing and the identity of the port
      have hP2 := hs.1 _ (show ((runTgt W ((CExpr.identity (Cat.emptyAddr r.program, false)).tensor
          (CExpr.table Cat.crossLabel sA tA)) oR).map Prod.fst,
          (runSrc W ((CExpr.identity (Cat.colourPort r.program s false)).tensor (CExpr.identity q)) (oR + 2)).map
            Prod.fst) ∈ compPairs W _ o from
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      have hA := hband _ hP2 (j + 1) (oR + 1, (portWordAt W sA).length + (j + 1)) (oR + 2 + 1, j)
        (by
          simp only [runTgt, List.map_append, lettersAt, hemp, List.range_zero, List.map_nil, List.nil_append,
            List.map_map]
          rw [List.getElem?_map, List.getElem?_range (by rw [htY]; simp; omega)]
          rfl)
        (by
          simp only [runSrc, lettersAt, List.map_append, List.map_map, hcp]
          rw [List.getElem?_append_right (by simp), List.getElem?_map]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
          rw [List.getElem?_range hj]
          rfl)
      -- the crossing passes the letter
      have hB := bit_colCross hinj x₀ hcol hTab hcc (oR + 1, (portWordAt W sA).length + (j + 1))
        (oR + 1, tableCont W sA (portWordAt W sA).length (j + 1)) false
        ⟨j + 1, by rw [htY]; simp; omega, rfl, rfl, rfl⟩
      have hct : tableCont W sA (portWordAt W sA).length (j + 1) = j := by
        rw [hsY, List.length_append, List.length_singleton, hcont]
        rw [show j + 1 + Y.length = j + (Y.length + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hct] at hB
      -- the band between the readout and the crossing
      have hP1 := hs.1 _ (show ((runTgt W L o).map Prod.fst,
          (runSrc W (((CExpr.identity (Cat.emptyAddr r.program, false)).tensor
            (CExpr.table Cat.crossLabel sA tA)).comp
            ((CExpr.identity (Cat.colourPort r.program s false)).tensor (CExpr.identity q))) oR).map Prod.fst)
          ∈ compPairs W _ o from List.mem_cons_self)
      have hjl : j < (runTgt W e o).length := by omega
      have hC := hband _ hP1 j ((runTgt W e o)[j]).1 (oR + 1, j)
        (by
          simp only [hL, runTgt, List.map_append]
          rw [List.getElem?_append_left (by simpa using hjl), List.getElem?_map, List.getElem?_eq_getElem hjl]
          rfl)
        (by
          simp only [runSrc, lettersAt, List.map_append, hemp, List.range_zero, List.map_nil, List.nil_append,
            List.map_map]
          rw [List.getElem?_map, List.getElem?_range (by omega)]
          rfl)
      intro hb
      exact hc.2 _ (List.getElem_mem hjl) (hC.mpr (hB.mp (hA.mpr hb)))

/-- **No letter of the sides of a local tensor of the discs carries the bit** when no leg of its blocks does. -/
theorem localPiece_clear (hinj : Cat.LettersApart) {D : CExpr P.R.signature} (x₀ : ℕ × ℕ)
    (hcol : ∀ x y φ, RunJoins (Cat.plusProgram r.program) D 0 x y φ →
      (ColourTurnC Cat r.program D x ↔ ColourTurnC Cat r.program D y))
    {a : Piece P} {o : ℕ} (ha : LocalShape Cat r.program a) (hs : SitsAt Cat r.program D a.expr o)
    (hg : BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) D x₀) a.expr o) :
    (∀ y ∈ runSrc (Cat.plusProgram r.program) a.expr o, ¬ Bit Cat r.program D x₀ y.1) ∧
      ∀ y ∈ runTgt (Cat.plusProgram r.program) a.expr o, ¬ Bit Cat r.program D x₀ y.1 := by
  have hleaf : ∀ e ∈ leavesFrom a.expr o, e ∈ leavesFrom D 0 := hs.2.1
  cases ha with
  | block lg k u v h => exact bga_wrapOcc r.program hg
  | dupCup s lg kk h =>
      simp only [dupCupPiece] at hg hleaf ⊢
      obtain ⟨h1, -⟩ := bga_comp r.program hg (not_startBlock_comp_tensor r.program)
      have hc := bga_wrapOcc r.program h1
      refine ⟨fun y hy => hc.1 y (by rw [runSrc_comp'] at hy; exact hy), fun y hy => ?_⟩
      rw [runTgt_comp', mem_runTgt_tensor, mem_runTgt_tensor] at hy
      rcases hy with hy | hy | hy
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inr rfl) (Or.inr hy)
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
  | top s U lg₀ lg₁ lg₂ k₀ k₁ k₂ h₀ h₁ h₂ =>
      simp only [topPiece] at hg hleaf ⊢
      obtain ⟨h1, -⟩ := bga_comp r.program hg (not_startBlock_comp r.program (fun k e => by cases e))
      have hc := bga_wrapOcc r.program h1
      refine ⟨fun y hy => hc.1 y (by rw [runSrc_comp'] at hy; exact hy), fun y hy => ?_⟩
      have h2t : runTgt (Cat.plusProgram r.program) (Cat.wrapOcc r.program lg₂ k₂
          [Cat.colourLetter s true, Cat.colourLetter s false] []) = fun _ => [] := by
        funext o'
        exact List.length_eq_zero_iff.mp (wrapOcc_tgt_length Cat r.program h₂ o')
      rw [runTgt_comp', runTgt_comp', mem_runTgt_tensor, runTgt_comp', mem_runTgt_tensor, h2t,
        mem_runTgt_tensor] at hy
      simp only [List.not_mem_nil, false_or] at hy
      rcases hy with hy | hy | hy
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
      · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inr hy)
  | readCap s k p lg kk h hp hw =>
      simp only [readCapPiece] at hg hleaf hs ⊢
      set W := Cat.plusProgram r.program with hW
      set R := (readPiece Cat r.program s k p
        (Cat.wrapOcc r.program lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))).expr with hR
      set q : ℕ × Bool := (Cat.flatAddr r.program p, true) with hqdef
      obtain ⟨h1, -⟩ := bga_comp r.program hg (not_startBlock_comp_tensor r.program)
      have hRg := (bga_tensor r.program h1).2
      have hRs := hs.comp_left.tensor_right
      obtain ⟨cS, cT⟩ := readPiece_clear hinj x₀ hcol h hp hw hRs hRg
      have hlc0 : leafCount (CExpr.identity (S := P.R.signature) (Cat.colourPort r.program s true)) = 1 := rfl
      rw [hlc0] at cT
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [runSrc_comp', mem_runSrc_tensor] at hy
        rcases hy with hy | hy
        · exact notBit_colourLeaf hinj (hleaf _ (by simp [leavesFrom])) (Or.inl rfl) (Or.inl hy)
        · exact cS y hy
      · rw [runTgt_comp', mem_runTgt_tensor] at hy
        rcases hy with hy | hy
        · simp [runTgt] at hy
        · set X := (CExpr.identity (Cat.colourPort r.program s true)).tensor R with hX
          set oY := o + leafCount X with hoY
          have hlc1 : leafCount (CExpr.cap (S := P.R.signature) (Cat.colourPort r.program s false)) = 1 := rfl
          rw [hlc1] at hy
          simp only [runTgt, lettersAt, List.mem_map, List.mem_range] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have hRl : (runTgt W R (o + 1)).length = (portWordAt W q).length + 1 := by
            simp only [hR, readPiece, PlusCatalogue.crossLeft, List.reverse_singleton, PlusCatalogue.crossLeftRev,
              runTgt, List.length_append, PlusCatalogue.idPorts, List.reverse_nil]
            simp [lettersAt, hqdef]
            have hc1 := word_colourPort (Cat := Cat) (ws := r.program) s false
            rw [← hW] at hc1
            rw [hc1, List.length_singleton]
            omega
          have hjl : j + 1 < (runTgt W R (o + 1)).length := by omega
          have hband := bit_bandsConst (Cat := Cat) (wsr := r.program) x₀ hcol
          have hP := hs.1 _ (show ((runTgt W X o).map Prod.fst,
              (runSrc W ((CExpr.cap (Cat.colourPort r.program s false)).tensor (CExpr.identity q)) oY).map Prod.fst)
              ∈ compPairs W _ o from List.mem_cons_self)
          have hcp : (portWordAt W (Cat.colourPort r.program s true)).length = 1 := by
            rw [hW, word_colourPort]; rfl
          have hcp' : (portWordAt W (Cat.colourPort r.program s false)).length = 1 := by
            rw [hW, word_colourPort]; rfl
          have hB := hband _ hP (j + 2) ((runTgt W R (o + 1))[j + 1]).1 (oY + 1, j)
            (by
              simp only [hX, runTgt, List.map_append, lettersAt, hcp, List.map_map, hlc0]
              rw [List.getElem?_append_right (by simp), List.getElem?_map]
              simp only [List.length_map, List.length_range]
              rw [show j + 2 - 1 = j + 1 by omega, List.getElem?_eq_getElem hjl]
              rfl)
            (by
              simp only [runSrc, lettersAt, List.map_append, hcp', List.map_map, List.map_reverse]
              rw [List.getElem?_append_right (by simp), List.getElem?_map]
              simp only [List.length_append, List.length_map, List.length_reverse, List.length_range]
              rw [show j + 2 - (1 + 1) = j by omega, List.getElem?_range hj]
              simp [hlc1])
          intro hb
          exact cT _ (List.getElem_mem hjl) (hB.mpr hb)
end Clear

end SymPlGH.Paper.Section14Composite
