module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesTog
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCupGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The grades and index tuples of type Q of a coherent matrix-unit gauge of type Q

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q a coordinate carries the index tuple of the cut with matrix indices
(`cutTupM`) and its bit on every strand. On `A` the tuple holds its tag, row and column indices, and the bit is its
multiplicity number. On the typed `X` and its dual it holds its row and column indices and, on the multiplicity strand,
its labels, its blocks and a code of its multiplicity number (`multQ`): the sector part `rest` on a live coordinate, the
number itself in a disjoint range on a dead one; the bit is the bit of the multiplicity number. A line has the zero
tuple, any other letter its index. Partners of live coordinates have the same tuple (`qTup_togY`), and the tuple with
the bit determines a coordinate at its labels (`qTup_inj`), so with a grade kept by the partners these are grades and
index tuples of type Q on the bit coordinates of the gauge (`CutGaugeQ.qTuples`). The cup of every letter is the
matching of the coordinates of inverse grades and reversed tuples with the sign of the cup at the coordinate of the
letter leg (`qTup_hcupF`; `cupSgnQ`: on `A` the sign `(-1)^{ε c}` of the sector `ε` of the tag and the bit `c`, one
elsewhere), so the signed pure cups have their form in the graded frames of the whole fibre (`qTuples_pureCupForm`);
every coordinate has a cup partner (`qTuples_dualF`), and the tuples carry one bit on all their strands
(`qTuples_bits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

section Codes

variable {nL : ℕ} (σ'' : Fin nL → ι) (P' : PlainPalette R line neutral evenSort reader)
  (G'' Blk' : Type) [Fintype G''] [Fintype Blk'] (B' K' : ℕ)

/-- The number of coordinates of a letter of the fibre. -/
abbrev qIdxN (y : Option ι) : ℕ := Fintype.card (TotW P'.fibre (.letter y))

/-- **The domain of the codes of type Q**: the coordinates of the other letters, the strands of `A`, the row and
column strands of the typed `X` and the keys of its multiplicity strand, with the code of the multiplicity number. -/
abbrev qCodeDom : Type :=
  (Σ x : Fin nL, J₀ × J₀ × G'' × Fin (qIdxN P' (someL σ'' x))) ⊕
    ((Σ _ : Fin nL, J₀ × G'' × Fin B') ⊕ ((CutXSlot J₀ Blk' B') ⊕ (J₀ × J₀ × (Blk' × Blk') × Fin (K' + K'))))

/-- The number of codes of type Q, the code zero kept free. -/
def qCodeN : ℕ := Fintype.card (qCodeDom σ'' P' G'' Blk' B' K') + 1

/-- `qCodeN σ'' P' G'' Blk' B' K'` is nonzero. -/
instance qCodeN_neZero : NeZero (qCodeN σ'' P' G'' Blk' B' K') := ⟨Nat.succ_ne_zero _⟩

/-- The encoding of the codes of type Q, avoiding the code zero. -/
def qCodeE : qCodeDom σ'' P' G'' Blk' B' K' ↪ Fin (qCodeN σ'' P' G'' Blk' B' K') :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.succEmb _)

/-- The encoding of the coordinates of the other letters. -/
def qEncO (x : Fin nL) : J₀ × J₀ × G'' × Fin (qIdxN P' (someL σ'' x)) ↪ Fin (qCodeN σ'' P' G'' Blk' B' K') :=
  ⟨fun a => qCodeE σ'' P' G'' Blk' B' K' (.inl ⟨x, a⟩), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj ((qCodeE σ'' P' G'' Blk' B' K').injective h))).2⟩

/-- The encoding of the strands of `A`. -/
def qEncA (x : Fin nL) : J₀ × G'' × Fin B' ↪ Fin (qCodeN σ'' P' G'' Blk' B' K') :=
  ⟨fun a => qCodeE σ'' P' G'' Blk' B' K' (.inr (.inl ⟨x, a⟩)), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj ((qCodeE σ'' P' G'' Blk' B' K').injective h)))).2⟩

/-- The encoding of the row and column strands of the typed `X`: a label, the block of the index and the index. -/
def qEncE : CutXSlot J₀ Blk' B' ↪ Fin (qCodeN σ'' P' G'' Blk' B' K') :=
  ⟨fun a => qCodeE σ'' P' G'' Blk' B' K' (.inr (.inr (.inl a))), fun _ _ h =>
    Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ((qCodeE σ'' P' G'' Blk' B' K').injective h)))⟩

/-- The encoding of the keys of the multiplicity strand of the typed `X`. -/
def qEncX : J₀ × J₀ × (Blk' × Blk') × Fin (K' + K') ↪ Fin (qCodeN σ'' P' G'' Blk' B' K') :=
  ⟨fun a => qCodeE σ'' P' G'' Blk' B' K' (.inr (.inr (.inr a))), fun _ _ h =>
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ((qCodeE σ'' P' G'' Blk' B' K').injective h)))⟩

/-- The index of a coordinate of a letter among the coordinates of the fibre of the letter. -/
def qIdxOf (y : Option ι) (l l' : J₀) (i : R.Idx (.letter y) l l') : Fin (qIdxN P' y) :=
  Fintype.equivFin (TotW P'.fibre (.letter y)) ⟨(l, l'), i⟩

/-- The type Q index map is injective. -/
theorem qIdxOf_injective (y : Option ι) (l l' : J₀) : Function.Injective (qIdxOf P' y l l') := by
  intro i j h
  have e := (Fintype.equivFin (TotW P'.fibre (.letter y))).injective h
  exact eq_of_heq (Sigma.mk.inj e).2

end Codes

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

open scoped Notation.GG_strands

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K)

/-- The code of the multiplicity number of a coordinate: the sector part of its number on a live coordinate of the
typed `X` or its dual, the number itself above on a dead one. -/
def multQ : ∀ y (l m : J₀), R.Idx (.letter y) l m → Fin (K + K) :=
  mergeAX ρ σ' (fun _ _ _ => Fin.castAdd K m₀)
    (fun b l m c => if liveX b l m c = true then Fin.castAdd K (rest (multX b l m c)) else Fin.natAdd K (multX b l m c))
    (Fin.castAdd K m₀)

open scoped Notation.QTup Notation.BitY Notation.PG

/-- The multiplicity at an odd letter. -/
theorem multQ_X (hσ : Function.Injective σ') (b : Bool) (l m : J₀) (c : R.Idx (.letter (letterX ρ σ' b)) l m) :
    multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest (letterX ρ σ' b) l m c =
      if liveX b l m c = true then Fin.castAdd K (rest (multX b l m c)) else Fin.natAdd K (multX b l m c) := by
  unfold multQ
  rw [mergeAX_X ρ σ' _ _ _ hσ]

/-- **The code of a multiplicity number and its bit determine it**, when the sector part and the bit do. -/
theorem multCode_inj (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k') {c c' : Bool} {k k' : Fin K}
    (h : (if c = true then Fin.castAdd K (rest k) else Fin.natAdd K k) =
      (if c' = true then Fin.castAdd K (rest k') else Fin.natAdd K k'))
    (hb : Mq.bit k = Mq.bit k') : k = k' := by
  have hv := congrArg Fin.val h
  have h1 := (rest k).isLt
  have h2 := (rest k').isLt
  by_cases e1 : c = true <;> by_cases e2 : c' = true
  · rw [ite_eq_left e1, ite_eq_left e2] at hv
    simp only [Fin.val_castAdd] at hv
    exact hrest k k' (Fin.ext hv) hb
  · rw [ite_eq_left e1, ite_eq_right e2] at hv
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · rw [ite_eq_right e1, ite_eq_left e2] at hv
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  · rw [ite_eq_right e1, ite_eq_right e2] at hv
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)

/-- The bit at the strand letter is its multiplicity bit. -/
theorem bitY_A (l m : J₀) (c : R.Idx (.letter LA) l m) : BitY LA l m c = multA l m c := by
  simp only [bitY, mergeAX_A]

/-- The bit at an odd letter. -/
theorem bitY_X (hσ : Function.Injective σ') (b : Bool) (l m : J₀) (c : R.Idx (.letter (letterX ρ σ' b)) l m) :
    BitY (letterX ρ σ' b) l m c = Mq.bit (multX b l m c) := by
  simp only [bitY, mergeAX_X ρ σ' _ _ _ hσ]

/-- The bit at other letters is zero. -/
theorem bitY_other {y : Option ι} (hA : y ≠ LA) (hT : y ≠ letterX ρ σ' true) (hF : y ≠ letterX ρ σ' false) (l m : J₀)
    (c : R.Idx (.letter y) l m) : BitY y l m c = 0 := by
  simp only [bitY, mergeAX, dite_eq_right hA, dite_eq_right hT, dite_eq_right hF]

/-- Line letters are not the strand letter. -/
alias line_ne := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.letterLine_ne

/-- **Two tuples with one bit on all strands are reversed exactly when the codes are and the bits agree.** -/
theorem fpe_tup_iff {s s' k : ℕ} (a : Fin s → Fin k) (c : Fin s' → Fin k) (r : Fin s → Fin s') (b d : Fin 2)
    (hs : 0 < s) :
    ((fun i => finProdFinEquiv (a i, b)) = (fun i => finProdFinEquiv (c i, d)) ∘ r) ↔ a = c ∘ r ∧ b = d := by
  constructor
  · intro h
    have e : ∀ i, (a i, b) = (c (r i), d) := fun i => by
      have e1 := congrArg finProdFinEquiv.symm (congrFun h i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using e1
    exact ⟨funext fun i => (Prod.mk.inj (e i)).1, (Prod.mk.inj (e ⟨0, hs⟩)).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

include hQ in
/-- **The matching of the cups of a typed `X` and its dual pairs the coordinates with reversed data** in a coherent
matrix-unit gauge of type Q. -/
theorem match_iff (l m : J₀) (j' : R.Idx (.letter (letterX ρ σ' true)) l m)
    (j : R.Idx (.letter (letterX ρ σ' false)) m l) :
    j' = (πX l m).symm j ↔ rowX true l m j' = colX false m l j ∧ colX true l m j' = rowX false m l j ∧
      blkX true l m j' = (blkX false m l j).swap ∧ multX true l m j' = multX false m l j := by
  have hdata : ∀ c : R.Idx (.letter (letterX ρ σ' true)) l m, πX l m c = j →
      rowX true l m c = colX false m l j ∧ colX true l m c = rowX false m l j ∧
        blkX true l m c = (blkX false m l j).swap ∧ multX true l m c = multX false m l j := fun c hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hQ.partnerX l m c
    rw [hc] at h1 h2 h3 h4
    exact ⟨h3.symm, h2.symm, by rw [h1, Prod.swap_swap], h4.symm⟩
  constructor
  · rintro rfl
    exact hdata _ (Equiv.apply_symm_apply _ _)
  · rintro ⟨hr, hc, hb, hm⟩
    obtain ⟨hr', hc', hb', hm'⟩ := hdata ((πX l m).symm j) (Equiv.apply_symm_apply _ _)
    exact hQ.injX true l m j' _ (hb.trans hb'.symm) (hr.trans hr'.symm) (hc.trans hc'.symm) (hm.trans hm'.symm)

variable {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)

/-- **The cup condition of type Q on `A`**: inverse grades, reversed tuples and equal bits exactly at the cup
partners. -/
theorem cond_A_iff (hιg : Function.Involutive ιg)
    (hgrCupA : ∀ l m (c' : R.Idx (.letter LA) l m) (c : R.Idx (.letter LA) m l), famA l m c' = ιg (famA m l c) →
      gr (ρ.letter .even) l m c' = (gr (ρ.letter .even) m l c)⁻¹)
    (l m : J₀) (j' : R.Idx (.letter LA) l m) (j : R.Idx (.letter LA) m l) :
    (famA l m j' = ιg (famA m l j) ∧ multA l m j' = multA m l j ∧ rowA l m j' = colA m l j ∧
      colA l m j' = rowA m l j) ↔
    (gr (ρ.letter .even) l m j' = (gr (ρ.letter .even) m l j)⁻¹ ∧
      (QTup (ρ.letter .even) l m j' = QTup (ρ.letter .even) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even ∧
        BitY LA l m j' = BitY LA m l j)) := by
  have hιA : ∀ v : G', cutIota ρ σ' (Gy := fun _ => G') ιg (someL σ' (ρ.letter .even))
      (cutIota ρ σ' (Gy := fun _ => G') ιg _ v) = v := fun v => by
    rw [cutIota_A]
    exact hιg v
  have htup := cutTupM_even_rev ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
    (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
    (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
    (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
    (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) hιA l m j' j
  simp only [cutFam_A, cutIota_A, mergeAX_A] at htup
  rw [bitY_A, bitY_A, htup]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hgrCupA l m j' j h1, ⟨h1, h3, h4⟩, h2⟩
  · rintro ⟨-, ⟨h1, h3, h4⟩, h2⟩
    exact ⟨h1, h2, h3, h4⟩

/-- `Fin.castAdd` and `Fin.natAdd` have disjoint images. -/
theorem castAdd_ne_natAdd {M : ℕ} (u v : Fin M) : Fin.castAdd M u ≠ Fin.natAdd M v := fun h => by
  have e := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at e
  have := u.isLt
  omega

/-- **The tuples of type Q of coordinates of the typed `X` and its dual at reversed labels are reversed with equal
bits** exactly when their rows and columns are exchanged, their blocks reversed and their multiplicity numbers and
liveness equal. -/
theorem cond_X_rel (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (b : Bool) (l m : J₀) (j' : R.Idx (.letter (letterX ρ σ' (!b))) l m)
    (j : R.Idx (.letter (letterX ρ σ' b)) m l) :
    (QTup (ρ.letter (.odd (!b))) l m j' = QTup (ρ.letter (.odd b)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ∧
      BitY (letterX ρ σ' (!b)) l m j' = BitY (letterX ρ σ' b) m l j) ↔
    (rowX (!b) l m j' = colX b m l j ∧ colX (!b) l m j' = rowX b m l j ∧ blkX (!b) l m j' = (blkX b m l j).swap ∧
      multX (!b) l m j' = multX b m l j ∧ liveX (!b) l m j' = liveX b m l j) := by
  have htup := cutTupM_odd_rev ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
    (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
    (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
    (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
    (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l m j' j
  rw [mergeAX_X ρ σ' _ _ _ hσ (!b), mergeAX_X ρ σ' _ _ _ hσ (!b), mergeAX_X ρ σ' _ _ _ hσ (!b),
    mergeAX_X ρ σ' _ _ _ hσ b, mergeAX_X ρ σ' _ _ _ hσ b, mergeAX_X ρ σ' _ _ _ hσ b,
    multQ_X ρ σ' m₀ rest hσ (!b), multQ_X ρ σ' m₀ rest hσ b] at htup
  rw [htup, bitY_X ρ σ' hσ (!b), bitY_X ρ σ' hσ b]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hb⟩
    have hm := multCode_inj rest hrest h4 hb
    refine ⟨h1, h2, h3, hm, ?_⟩
    rw [hm] at h4
    by_cases e1 : liveX (!b) l m j' = true <;> by_cases e2 : liveX b m l j = true
    · rw [e1, e2]
    · rw [ite_eq_left e1, ite_eq_right e2] at h4
      exact absurd h4 (castAdd_ne_natAdd _ _)
    · rw [ite_eq_right e1, ite_eq_left e2] at h4
      exact absurd h4.symm (castAdd_ne_natAdd _ _)
    · simp only [Bool.not_eq_true] at e1 e2
      rw [e1, e2]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3, by rw [h4, h5]⟩, by rw [h4]⟩

/-- **The cup condition of type Q on the typed `X`**: inverse grades, reversed tuples and equal bits exactly at the
matched coordinates. -/
theorem cond_X_iff (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hgrCupX : ∀ b l m (c' : R.Idx (.letter (letterX ρ σ' (!b))) l m) (c : R.Idx (.letter (letterX ρ σ' b)) m l),
      gr (ρ.letter (.odd (!b))) l m c' = (gr (ρ.letter (.odd b)) m l c)⁻¹)
    (l m : J₀) (j' : R.Idx (.letter (letterX ρ σ' (!false))) l m) (j : R.Idx (.letter (letterX ρ σ' false)) m l) :
    j' = (πX l m).symm j ↔
    (gr (ρ.letter (.odd (!false))) l m j' = (gr (ρ.letter (.odd false)) m l j)⁻¹ ∧
      (QTup (ρ.letter (.odd (!false))) l m j' =
          QTup (ρ.letter (.odd false)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd false) ∧
        BitY (letterX ρ σ' (!false)) l m j' = BitY (letterX ρ σ' false) m l j)) := by
  rw [hQ.match_iff ρ σ' l m j' j]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hj : j = πX l m j' := by
      have e := (hQ.match_iff ρ σ' l m j' j).mpr ⟨h1, h2, h3, h4⟩
      rw [e, Equiv.apply_symm_apply]
    have hl : liveX true l m j' = liveX false m l j := by
      rw [hj, hQ.livePartnerX l m j']
    exact ⟨hgrCupX false l m j' j, (hQ.cond_X_rel ρ σ' g₀ m₀ rest hσ hrest false l m j' j).mpr ⟨h1, h2, h3, h4, hl⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := (hQ.cond_X_rel ρ σ' g₀ m₀ rest hσ hrest false l m j' j).mp h
    exact ⟨h1, h2, h3, h4⟩

/-- **The cup condition of type Q on the dual of the typed `X`.** -/
theorem cond_X1_iff (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hgrCupX : ∀ b l m (c' : R.Idx (.letter (letterX ρ σ' (!b))) l m) (c : R.Idx (.letter (letterX ρ σ' b)) m l),
      gr (ρ.letter (.odd (!b))) l m c' = (gr (ρ.letter (.odd b)) m l c)⁻¹)
    (l m : J₀) (j' : R.Idx (.letter (letterX ρ σ' (!true))) l m) (j : R.Idx (.letter (letterX ρ σ' true)) m l) :
    j = (πX m l).symm j' ↔
    (gr (ρ.letter (.odd (!true))) l m j' = (gr (ρ.letter (.odd true)) m l j)⁻¹ ∧
      (QTup (ρ.letter (.odd (!true))) l m j' =
          QTup (ρ.letter (.odd true)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd true) ∧
        BitY (letterX ρ σ' (!true)) l m j' = BitY (letterX ρ σ' true) m l j)) := by
  rw [hQ.match_iff ρ σ' m l j j']
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hj : j' = πX m l j := by
      have e := (hQ.match_iff ρ σ' m l j j').mpr ⟨h1, h2, h3, h4⟩
      rw [e, Equiv.apply_symm_apply]
    have hl : liveX false l m j' = liveX true m l j := by
      rw [hj, hQ.livePartnerX m l j]
    exact ⟨hgrCupX true l m j' j, (hQ.cond_X_rel ρ σ' g₀ m₀ rest hσ hrest true l m j' j).mpr
      ⟨h2.symm, h1.symm, by rw [h3, Prod.swap_swap]; try rfl, h4.symm, hl⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := (hQ.cond_X_rel ρ σ' g₀ m₀ rest hσ hrest true l m j' j).mp h
    exact ⟨h2.symm, h1.symm, by rw [← Prod.swap_swap (blkX true m l j), ← h3]; try rfl, h4.symm⟩

/-- **The cup condition of type Q on a line** holds at every pair of coordinates. -/
theorem cond_L (hσ : Function.Injective σ')
    (hgrCupL : ∀ (r : Fin N) (o : Bool) l m (c' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m)
      (c : R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l),
      gr (ρ.letter (.line (-r) (!o))) l m c' = (gr (ρ.letter (.line r o)) m l c)⁻¹)
    (r : Fin N) (o : Bool) (l m : J₀) (j' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m)
    (j : R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l) :
    gr (ρ.letter (.line (-r) (!o))) l m j' = (gr (ρ.letter (.line r o)) m l j)⁻¹ ∧
      (QTup (ρ.letter (.line (-r) (!o))) l m j' =
          QTup (ρ.letter (.line r o)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.line r o) ∧
        BitY (someL σ' (ρ.letter (.line (-r) (!o)))) l m j' = BitY (someL σ' (ρ.letter (.line r o))) m l j) := by
  obtain ⟨hA, hT, hF⟩ := line_ne ρ σ' hσ (-r) (!o)
  obtain ⟨hA', hT', hF'⟩ := line_ne ρ σ' hσ r o
  refine ⟨hgrCupL r o l m j' j, ?_, by rw [bitY_other ρ σ' hA hT hF, bitY_other ρ σ' hA' hT' hF']⟩
  funext k
  show QTup (ρ.letter (.line (-r) (!o))) l m j' k =
    QTup (ρ.letter (.line r o)) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.line r o) k)
  simp only [cutTupM, letterOf_letter]

/-- The bit of the total coordinate of a fibre index. -/
theorem bitK_totG (x : Fin T.letters) (l m : J₀) (j : R.Idx (.letter (someL σ' x)) l m) :
    bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x (totEquiv PG (someL σ') x ⟨(l, m), j⟩) =
      BitY (someL σ' x) l m j := by
  unfold bitK decK
  exact congrArg (fun s : TotW P.fibre (.letter (someL σ' x)) => BitY (someL σ' x) s.1.1 s.1.2 s.2)
    ((totEquiv P.fibre (someL σ') x).symm_apply_apply ⟨(l, m), j⟩)

/-- **The sign of the cup of type Q at a coordinate of the letter leg** (Lemma 17.27; the cup of `A` is the coproduct
of a unit): on `A` the sign `(-1)^{ε c}` of the sector `ε` of the tag of the coordinate at its
labels (`gaugeSgA`) and its bit `c` (the multiplicity number), one on the other letters. -/
def cupSgnQ {K' : Type} [Ring K'] : ∀ x : CompiledLetter N, Fin (pdim PG (someL σ') (ρ.letter x)) → K'
  | .even, t => (-1 : K') ^ ((gaugeSgA ρ P σ' LB V famA ((totEquiv P.fibre (someL σ') _).symm t).1.1
      ((totEquiv P.fibre (someL σ') _).symm t).1.2 (famA _ _ ((totEquiv P.fibre (someL σ') _).symm t).2)).val *
      (multA _ _ ((totEquiv P.fibre (someL σ') _).symm t).2).val)
  | .odd _, _ => 1
  | .line _ _, _ => 1

/-- The sign of the cup at a coordinate of `A`. -/
theorem cupSgnQ_even {K' : Type} [Ring K'] (l m : J₀) (j : R.Idx (.letter LA) l m) :
    hQ.cupSgnQ ρ σ' (K' := K') .even (totEquiv PG (someL σ') _ ⟨(l, m), j⟩) =
      (-1 : K') ^ ((gaugeSgA ρ P σ' LB V famA l m (famA l m j)).val * (multA l m j).val) :=
  congrArg (fun s : TotW P.fibre (.letter LA) =>
      (-1 : K') ^ ((gaugeSgA ρ P σ' LB V famA s.1.1 s.1.2 (famA s.1.1 s.1.2 s.2)).val * (multA s.1.1 s.1.2 s.2).val))
    ((totEquiv P.fibre (someL σ') (ρ.letter .even)).symm_apply_apply ⟨(l, m), j⟩)

/-- The sign of the cup is kept by a ring homomorphism. -/
theorem map_cupSgnQ {K₁ K₂ : Type} [Ring K₁] [Ring K₂] (f : K₁ →+* K₂) (x : CompiledLetter N)
    (t : Fin (pdim PG (someL σ') (ρ.letter x))) : f (hQ.cupSgnQ ρ σ' x t) = hQ.cupSgnQ ρ σ' x t := by
  cases x <;> simp [cupSgnQ]

/-- **The cups of type Q are the signed matchings of the coordinates of inverse grades and reversed tuples of type Q**
(Lemma 17.27; the dual basis on a reversed wire, the cup of `A` the coproduct of a unit): the entry of the
cup of a letter, in Kronecker coordinates of the gauged fibre, between coordinates of `x*` at `(l, m)` and of `x` at
`(m, l)` is the sign `cupSgnQ` of the coordinate of `x` exactly when their grades are inverse and their tuples with the
bits are reversed, and zero otherwise. -/
theorem qTup_hcupF (hσ : Function.Injective σ') (hιg : Function.Involutive ιg)
    (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hgrCupA : ∀ l m (c' : R.Idx (.letter LA) l m) (c : R.Idx (.letter LA) m l), famA l m c' = ιg (famA m l c) →
      gr (ρ.letter .even) l m c' = (gr (ρ.letter .even) m l c)⁻¹)
    (hgrCupX : ∀ b l m (c' : R.Idx (.letter (letterX ρ σ' (!b))) l m) (c : R.Idx (.letter (letterX ρ σ' b)) m l),
      gr (ρ.letter (.odd (!b))) l m c' = (gr (ρ.letter (.odd b)) m l c)⁻¹)
    (hgrCupL : ∀ (r : Fin N) (o : Bool) l m (c' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m)
      (c : R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l),
      gr (ρ.letter (.line (-r) (!o))) l m c' = (gr (ρ.letter (.line r o)) m l c)⁻¹)
    (x : CompiledLetter N) (l m : J₀) (s' : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.dualL x))))
    (t : Fin (pdim PG (someL σ') (ρ.letter x))) (hs' : coordLabels PG (someL σ') _ s' = (l, m))
    (ht : coordLabels PG (someL σ') _ t = (m, l)) :
    (kronAt PG (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l * cupFamily ρ PG σ' LB x l l *
        (kronAt PG (someL σ') [] l l)ᴴ) (s', (t, ())) () =
      if grT PG (someL σ') gr _ s' = (grT PG (someL σ') gr _ t)⁻¹ ∧
          (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ s' i,
            bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ s')) =
          (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ t i,
            bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ t)) ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x
      then hQ.cupSgnQ ρ σ' x t else 0 := by
  obtain ⟨j', rfl⟩ := exists_tot_of_labels σ' PG _ s' l m hs'
  obtain ⟨j, rfl⟩ := exists_tot_of_labels σ' PG _ t m l ht
  show cupK ρ PG σ' LB x l (totEquiv P.fibre (someL σ') _ ⟨(l, m), j'⟩)
    (totEquiv P.fibre (someL σ') _ ⟨(m, l), j⟩) = _
  rw [cupK_ofLetters_block ρ P V hQ.unitary σ' LB x l m j' j, grT_tot, grT_tot, tupT_tot, tupT_tot,
    bitK_totG ρ σ' hQ, bitK_totG ρ σ' hQ]
  clear hs' ht
  cases x with
  | even =>
    revert j'
    refine fun (j' : R.Idx (.letter LA) l m) => ?_
    refine (hQ.cupA l m j' j).trans ?_
    rw [cupSgnQ_even]
    exact if_congr ((hQ.cond_A_iff ρ σ' g₀ m₀ rest gr hιg hgrCupA l m j' j).trans
      (and_congr Iff.rfl (fpe_tup_iff _ _ _ _ _ (sOf_pos ρ _)).symm)) rfl rfl
  | odd b =>
    cases b with
    | false =>
      revert j'
      refine fun (j' : R.Idx (.letter (letterX ρ σ' true)) l m) => ?_
      refine (congrFun (congrFun (hQ.cupX0 l m) j') j).trans ?_
      exact if_congr ((hQ.cond_X_iff ρ σ' g₀ m₀ rest gr hσ hrest hgrCupX l m j' j).trans
        (and_congr Iff.rfl (fpe_tup_iff _ _ _ _ _ (sOf_pos ρ _)).symm)) rfl rfl
    | true =>
      revert j'
      refine fun (j' : R.Idx (.letter (letterX ρ σ' false)) l m) => ?_
      refine (congrFun (congrFun (hQ.cupX1 m l) j') j).trans ?_
      exact if_congr ((hQ.cond_X1_iff ρ σ' g₀ m₀ rest gr hσ hrest hgrCupX l m j' j).trans
        (and_congr Iff.rfl (fpe_tup_iff _ _ _ _ _ (sOf_pos ρ _)).symm)) rfl rfl
  | line r o =>
    revert j'
    refine fun (j' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m) => ?_
    refine (hQ.lines r o l m j' j).trans ?_
    have h := hQ.cond_L ρ σ' g₀ m₀ rest gr hσ hgrCupL r o l m j' j
    exact (ite_eq_left ⟨h.1, (fpe_tup_iff _ _ _ _ _ (sOf_pos ρ _)).mpr h.2⟩).symm

/-- **Every coordinate has a cup partner of type Q**: a coordinate of the dual letter at the exchanged labels with
the inverse grade and the reversed tuple with the same bit. -/
theorem qTup_dualF (hσ : Function.Injective σ') (hιg : Function.Involutive ιg)
    (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hgrCupA : ∀ l m (c' : R.Idx (.letter LA) l m) (c : R.Idx (.letter LA) m l), famA l m c' = ιg (famA m l c) →
      gr (ρ.letter .even) l m c' = (gr (ρ.letter .even) m l c)⁻¹)
    (hgrCupX : ∀ b l m (c' : R.Idx (.letter (letterX ρ σ' (!b))) l m) (c : R.Idx (.letter (letterX ρ σ' b)) m l),
      gr (ρ.letter (.odd (!b))) l m c' = (gr (ρ.letter (.odd b)) m l c)⁻¹)
    (hgrCupL : ∀ (r : Fin N) (o : Bool) l m (c' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m)
      (c : R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l),
      gr (ρ.letter (.line (-r) (!o))) l m c' = (gr (ρ.letter (.line r o)) m l c)⁻¹)
    (hlineDual : ∀ (r : Fin N) (o : Bool) (m l : J₀), R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l →
      Nonempty (R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m))
    (x : CompiledLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter x))) :
    ∃ t' : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.dualL x))),
      coordLabels PG (someL σ') _ t' = ((coordLabels PG (someL σ') _ t).2, (coordLabels PG (someL σ') _ t).1) ∧
        grT PG (someL σ') gr _ t' = (grT PG (someL σ') gr _ t)⁻¹ ∧
        (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ t' i,
          bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ t')) =
        (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ t i,
          bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ t)) ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x := by
  obtain ⟨⟨⟨m, l⟩, j⟩, rfl⟩ := (totEquiv PG (someL σ') (ρ.letter x)).surjective t
  have key : ∀ j' : R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) l m,
      (gr _ l m j' = (gr _ m l j)⁻¹ ∧ (QTup _ l m j' = QTup _ m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x ∧
        BitY (someL σ' (ρ.letter (CompiledLetter.dualL x))) l m j' = BitY (someL σ' (ρ.letter x)) m l j)) →
      ∃ t' : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.dualL x))),
        coordLabels PG (someL σ') _ t' = ((coordLabels PG (someL σ') _ (totEquiv PG (someL σ') _ ⟨(m, l), j⟩)).2,
          (coordLabels PG (someL σ') _ (totEquiv PG (someL σ') _ ⟨(m, l), j⟩)).1) ∧
        grT PG (someL σ') gr _ t' = (grT PG (someL σ') gr _ (totEquiv PG (someL σ') _ ⟨(m, l), j⟩))⁻¹ ∧
        (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ t' i,
          bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ t')) =
        (fun i => finProdFinEquiv (tupT PG (someL σ') (sOf ρ) QTup _ (totEquiv PG (someL σ') _ ⟨(m, l), j⟩) i,
          bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ (totEquiv PG (someL σ') _ ⟨(m, l), j⟩))) ∘
          cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x := fun j' h => by
    refine ⟨totEquiv PG (someL σ') _ ⟨(l, m), j'⟩, by simp only [coordLabels_totEquiv], ?_, ?_⟩
    · rw [grT_tot, grT_tot]
      exact h.1
    · rw [tupT_tot, tupT_tot, bitK_totG ρ σ' hQ, bitK_totG ρ σ' hQ, fpe_tup_iff _ _ _ _ _ (sOf_pos ρ _)]
      exact h.2
  cases x with
  | even =>
    obtain ⟨j', h1, h2, h3, h4⟩ := hQ.partnerA l m j
    exact key j' ((hQ.cond_A_iff ρ σ' g₀ m₀ rest gr hιg hgrCupA l m j' j).mp ⟨h1, h2, h3, h4⟩)
  | odd b =>
    cases b with
    | false =>
      exact key ((πX l m).symm j) ((hQ.cond_X_iff ρ σ' g₀ m₀ rest gr hσ hrest hgrCupX l m _ j).mp rfl)
    | true =>
      exact key (πX m l j)
        ((hQ.cond_X1_iff ρ σ' g₀ m₀ rest gr hσ hrest hgrCupX l m (πX m l j) j).mp (Equiv.symm_apply_apply _ _).symm)
  | line r o =>
    obtain ⟨j'⟩ := hlineDual r o m l j
    exact key j' (hQ.cond_L ρ σ' g₀ m₀ rest gr hσ hgrCupL r o l m j' j)

/-- **The tuple of type Q and the bit determine a coordinate at its labels**: on `A` through its tag, row, column
and multiplicity number, on the typed `X` and its dual through its row, column, blocks and multiplicity number (the
code `multQ` with the bit), on a line since its coordinate is unique, and on any other letter through its index. -/
theorem qTup_inj (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
      Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
    (x : Fin T.letters) (l l' : J₀) (i i' : R.Idx (.letter (someL σ' x)) l l')
    (hc : QTup x l l' i = QTup x l l' i') (hb : BitY (someL σ' x) l l' i = BitY (someL σ' x) l l' i') : i = i' := by
  rcases hx : letterOf ρ x with _ | z
  · have e := congrFun hc ⟨0, sOf_pos ρ x⟩
    simp only [cutTupM, hx] at e
    have e' := (qEncO σ' P G' Blk B K x).injective e
    simp only [Prod.mk.injEq, true_and] at e'
    exact qIdxOf_injective P _ l l' e'.2
  · obtain rfl := letterOf_eq_some ρ hx
    cases z with
    | line r o => exact @Subsingleton.elim _ (hline (r, o) l l') i i'
    | even =>
      have h0 := congrFun hc ⟨0, by rw [sOf_even]; omega⟩
      have h1 := congrFun hc ⟨1, by rw [sOf_even]; omega⟩
      simp only [cutTupM, letterOf_letter, one_ne_zero, ↓reduceIte, cutFam_A, cutIota_A,
        mergeAX_A] at h0 h1
      have e0 := (qEncA σ' P G' Blk B K _).injective h0
      have e1 := (qEncA σ' P G' Blk B K _).injective h1
      simp only [Prod.mk.injEq, true_and] at e0 e1
      rw [bitY_A, bitY_A] at hb
      exact hQ.injA l l' i i' e0.1 hb e0.2 e1.2
    | odd b =>
      have h4 : sOf ρ (ρ.letter (.odd b)) = 4 := sOf_odd ρ b
      have hmb : multIdx b < 4 := by cases b <;> simp [multIdx]
      have h0 := congrFun hc ⟨0, by omega⟩
      have h3 := congrFun hc ⟨3, by omega⟩
      have hm := congrFun hc ⟨multIdx b, by omega⟩
      rw [cutTupM_odd_row ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i ⟨0, by omega⟩ rfl,
        cutTupM_odd_row ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i' ⟨0, by omega⟩ rfl] at h0
      rw [cutTupM_odd_col ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i ⟨3, by omega⟩ rfl,
        cutTupM_odd_col ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i' ⟨3, by omega⟩ rfl] at h3
      rw [cutTupM_odd_mult ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i ⟨multIdx b, by omega⟩ rfl,
        cutTupM_odd_mult ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
          (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
          (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
          (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
          (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l l' i' ⟨multIdx b, by omega⟩ rfl] at hm
      have e0 := (qEncE σ' P G' Blk B K).injective h0
      have e3 := (qEncE σ' P G' Blk B K).injective h3
      have em := (qEncX σ' P G' Blk B K).injective hm
      simp only [Prod.mk.injEq, true_and] at e0 e3 em
      have e0r := e0.2
      have e3r := e3.2
      rw [mergeAX_X ρ σ' _ _ _ hσ b] at e0r
      rw [mergeAX_X ρ σ' _ _ _ hσ b] at e3r
      rw [mergeAX_X ρ σ' _ _ _ hσ b, multQ_X ρ σ' m₀ rest hσ b l l' i, multQ_X ρ σ' m₀ rest hσ b l l' i'] at em
      rw [bitY_X ρ σ' hσ b, bitY_X ρ σ' hσ b] at hb
      have hblk : blkX b l l' i = blkX b l l' i' := by
        cases b
        · simpa using em.1
        · simpa using em.1
      exact hQ.injX b l l' i i' hblk e0r e3r (multCode_inj rest hrest em.2 hb)

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

/-- **The partner of a coordinate of type Q keeps its grade**, when the grade on `A` depends on the tag only and on the
typed `X` on the labels only. -/
theorem gr_togY (hσ : Function.Injective σ')
    (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
      gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
    (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
      gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
    (x : Fin T.letters) (hx : qK (ρ := ρ) (σ' := σ') x) (l m : J₀) (c : R.Idx (.letter (someL σ' x)) l m) :
    gr x l m (hQ.togY σ' hlA2 hlX2 (someL σ' x) l m c) = gr x l m c := by
  unfold qK IsQY at hx
  rcases hx with h | h | h
  · obtain rfl : x = ρ.letter .even := hσ (Option.some.inj h)
    simp only [togY, mergeEnd_A]
    exact hgrA l m _ _ (hQ.togA_spec hlA2 l m c).1
  · obtain rfl : x = ρ.letter (.odd true) := hσ (Option.some.inj h)
    exact hgrX true l m _ _
  · obtain rfl : x = ρ.letter (.odd false) := hσ (Option.some.inj h)
    exact hgrX false l m _ _

/-- **The partner of a live coordinate of type Q keeps its tuple.** -/
theorem qTup_togY (hσ : Function.Injective σ') (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
    (x : Fin T.letters) (hx : qK (ρ := ρ) (σ' := σ') x) (l m : J₀) (c : R.Idx (.letter (someL σ' x)) l m)
    (hc : liveY σ' (liveX := liveX) (someL σ' x) l m c = true) :
    QTup x l m (hQ.togY σ' hlA2 hlX2 (someL σ' x) l m c) = QTup x l m c := by
  unfold qK IsQY at hx
  rcases hx with h | h | h
  · obtain rfl : x = ρ.letter .even := hσ (Option.some.inj h)
    obtain ⟨hf, -, hr, hcl⟩ := hQ.togA_spec hlA2 l m c
    simp only [togY, mergeEnd_A]
    funext k
    simp only [cutTupM, letterOf_letter, cutFam_A, cutIota_A, mergeAX_A, hf, hr, hcl]
  · obtain rfl : x = ρ.letter (.odd true) := hσ (Option.some.inj h)
    simp only [liveY, mergeAX_X ρ σ' _ _ _ hσ] at hc
    obtain ⟨hl, hbk, hr, hcl, hmu⟩ := hQ.togX_spec hlX2 true l m c hc
    simp only [togY, mergeEnd_X ρ σ' _ _ hσ]
    funext k
    simp only [cutTupM_odd_apply, mergeAX_X ρ σ' _ _ _ hσ, multQ_X ρ σ' m₀ rest hσ, hl, hc, hbk, hr, hcl, hmu,
      hrest_tog, ite_true]
  · obtain rfl : x = ρ.letter (.odd false) := hσ (Option.some.inj h)
    simp only [liveY, mergeAX_X ρ σ' _ _ _ hσ] at hc
    obtain ⟨hl, hbk, hr, hcl, hmu⟩ := hQ.togX_spec hlX2 false l m c hc
    simp only [togY, mergeEnd_X ρ σ' _ _ hσ]
    funext k
    simp only [cutTupM_odd_apply, mergeAX_X ρ σ' _ _ _ hσ, multQ_X ρ σ' m₀ rest hσ, hl, hc, hbk, hr, hcl, hmu,
      hrest_tog, ite_true]

/-- The live coordinates of the gauge read on the coordinates of the gauged fibre. -/
def LiveKG (x : Fin T.letters) (t : Fin (pdim PG (someL σ') x)) : Prop :=
  LiveK (ρ := ρ) (σ' := σ') (P := P) (liveX := liveX) x t

set_option hygiene false in
local notation "QC" =>
  (qCoordsOfTog (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ'))
    (hQ.togK hlA2 hlX2 hσ) (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t))

open Classical in
/-- **The bit coordinates of a coherent matrix-unit gauge of type Q** on the live coordinates of the gauged fibre. -/
abbrev qCoordsQ (hσ : Function.Injective σ') : QCoordsK (liveCoords (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ')) :=
  QC

open Classical in
/-- **The grades and index tuples of type Q of a coherent matrix-unit gauge of type Q** (Lemma 17.27 **Q**):
on the bit coordinates of the gauge, every coordinate with the grade `gr` and the tuple of `cutTupM` with the code
`multQ` and its bit on every strand. The grade is kept by the partners (`hgrA`, `hgrX`) and determines the right label
at a left label (`hdet`); the sector part `rest` of a multiplicity number is kept by the toggle and with the bit
determines it; the coordinates of a line are unique at their labels. -/
def qTuples (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
    (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
    (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
      Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
    (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
      gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
    (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
      gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
    (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
      gr x l l₁ i = gr x l l₂ j → l₁ = l₂) :
    QTuplesF (QC) Gq (qCodeN σ' P G' Blk B K) (sOf ρ) :=
  QTuplesF.ofTog (Φ := PG) (live := hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) (grT PG (someL σ') gr) (tupT PG (someL σ') (sOf ρ) QTup)
    (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t) (sOf_pos ρ)
    (fun x hx u => by
      show gr x _ _ ((totEquiv P.fibre (someL σ') x).symm (hQ.togK hlA2 hlX2 hσ x u).1).2 =
        gr x _ _ ((totEquiv P.fibre (someL σ') x).symm u.1).2
      rw [hQ.decK_togK hlA2 hlX2 hσ x u]
      exact hQ.gr_togY ρ σ' gr hlA2 hlX2 hσ hgrA hgrX x hx _ _ _)
    (fun x hx u => by
      show QTup x _ _ ((totEquiv P.fibre (someL σ') x).symm (hQ.togK hlA2 hlX2 hσ x u).1).2 =
        QTup x _ _ ((totEquiv P.fibre (someL σ') x).symm u.1).2
      rw [hQ.decK_togK hlA2 hlX2 hσ x u]
      exact hQ.qTup_togY ρ σ' g₀ m₀ rest hlA2 hlX2 hσ hrest_tog x hx _ _ _ u.2)
    (fun _ _ _ => rfl)
    (fun x hx t => bitY_other ρ σ' (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h)))
      (fun h => hx (Or.inr (Or.inr h))) _ _ _)
    (fun x t t' hl _ hc hb => by
      obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') x).surjective t
      obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') x).surjective t'
      simp only [coordLabels_totEquiv, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [tupT_tot, tupT_tot] at hc
      rw [bitK_totG ρ σ' hQ, bitK_totG ρ σ' hQ] at hb
      rw [hQ.qTup_inj ρ σ' g₀ m₀ rest hσ hrest hline x l l' i i' hc hb])
    (fun x t t' hl hg => by
      obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') x).surjective t
      obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') x).surjective t'
      simp only [coordLabels_totEquiv] at hl ⊢
      subst hl
      rw [grT_tot, grT_tot] at hg
      exact hdet x l l' a' i i' hg)

variable (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
  (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)
  (hιg : Function.Involutive ιg)
  (hgrCupA : ∀ l m (c' : R.Idx (.letter LA) l m) (c : R.Idx (.letter LA) m l), famA l m c' = ιg (famA m l c) →
    gr (ρ.letter .even) l m c' = (gr (ρ.letter .even) m l c)⁻¹)
  (hgrCupX : ∀ b l m (c' : R.Idx (.letter (letterX ρ σ' (!b))) l m) (c : R.Idx (.letter (letterX ρ σ' b)) m l),
    gr (ρ.letter (.odd (!b))) l m c' = (gr (ρ.letter (.odd b)) m l c)⁻¹)
  (hgrCupL : ∀ (r : Fin N) (o : Bool) l m (c' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m)
    (c : R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l),
    gr (ρ.letter (.line (-r) (!o))) l m c' = (gr (ρ.letter (.line r o)) m l c)⁻¹)

open scoped Notation.QT_strands

include hιg hgrCupA hgrCupX hgrCupL in
open Classical in
/-- **The signed pure cups of type Q have their form in the graded frames of the whole fibre** of a coherent
matrix-unit gauge of type Q (Lemma 17.27; the dual basis on a reversed wire, the cup of `A` the coproduct of a unit),
at the weight of the sign of the cup at the coordinate of the letter leg (`cupSgnQ`). -/
theorem qTuples_pureCupForm {Dq : ℕ} [NeZero Dq] {Pr : SymPlGH.Statement.Presentation Dq}
    (κ : Pr.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) :
    PureCupFormLW ρ PG σ' LB κ (sOf ρ) (sOf_dualL ρ) (qCrd crd) (QT).frames ((QT).tupWQ ρ crd (hQ.cupSgnQ ρ σ')) :=
  (QT).pureCupFormFW ρ LB κ (sOf_dualL ρ) crd (hQ.cupSgnQ ρ σ') fun x l m s' t hs' ht => by
    rw [hQ.qTup_hcupF ρ σ' g₀ m₀ rest gr hσ hιg hrest hgrCupA hgrCupX hgrCupL x l m s' t hs' ht, map_cupSgnQ]
    rfl

include hιg hgrCupA hgrCupX hgrCupL in
open Classical in
/-- **Every coordinate has a cup partner of type Q** on the dual letter (the field `hdualF` of the coordinates of type
Q at the cut). -/
theorem qTuples_dualF
    (hlineDual : ∀ (r : Fin N) (o : Bool) (m l : J₀), R.Idx (.letter (someL σ' (ρ.letter (.line r o)))) m l →
      Nonempty (R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) l m))
    (x : CompiledLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter x))) :
    ∃ t' : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.dualL x))),
      coordLabels PG (someL σ') _ t' = ((coordLabels PG (someL σ') _ t).2, (coordLabels PG (someL σ') _ t).1) ∧
        (QT).grF _ t' = ((QT).grF _ t)⁻¹ ∧
        (QT).tupF _ t' = (QT).tupF _ t ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x :=
  hQ.qTup_dualF ρ σ' g₀ m₀ rest gr hσ hιg hrest hgrCupA hgrCupX hgrCupL hlineDual x t

open Classical in
/-- **Every tuple of type Q of the gauge carries one bit on all its strands** (the field `hbits`). -/
theorem qTuples_bits (x : Fin T.letters) (t : Fin (pdim PG (someL σ') x)) :
    ∃ (ιm : Fin (sOf ρ x) → Fin (qCodeN σ' P G' Blk B K)) (b : Fin ((QC).μx x)),
      (QT).tupF x t = fun j => finProdFinEquiv (ιm j, qBit ((QT).hμ x) b) := by
  unfold qTuples
  exact QTuplesF.ofTog_bits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x t

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
