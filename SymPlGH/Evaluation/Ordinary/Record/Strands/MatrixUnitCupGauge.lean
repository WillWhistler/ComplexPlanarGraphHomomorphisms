module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutFramesM
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The cups at the cut with matrix indices are the matchings of the cup partners

Lemma 17.27 (a pure cup has entry
$[c\in S][J(a)=\operatorname{rev}c]$), Section 17.

On the tuples at the cut with matrix indices (`cutTupM`) the strands of a coordinate of `A` at `(l, m)` are those of a
coordinate of `A` at `(m, l)` reversed exactly when its tag is the partner tag of the other and the row and column
indices are exchanged (`cutTupM_even_rev`); those of a coordinate of the dual of a typed `X` are those of a coordinate
of `X` reversed exactly when its blocks are reversed, the row and column indices exchanged and the multiplicity numbers
equal (`cutTupM_odd_rev`). In a coherent matrix-unit gauge at the cut (`CutGaugeM`) every coordinate has such a cup
partner (`cutM_hAdual`, `cutM_hXdual`), and the cup of a letter, in Kronecker coordinates, is one exactly between the
coordinates whose grades are inverse and whose tuples are reversed (`cutM_hcupM`): the hypothesis of the pure-cup form
of the frames at the cut with matrix indices (`cutM_pureCupForm`).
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

section RevM

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) {n : ℕ} [NeZero n]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι) {Gy : Option ι → Type} {M : Option ι → ℕ}
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type}
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)

open scoped Notation.MTup

/-- The tuple at the cut with matrix indices of a coordinate of `A`. -/
theorem cutTupM_even_apply (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter .even))) l l')
    (k : Fin (sOf ρ (ρ.letter .even))) :
    MTup (ρ.letter .even) l l' i k =
      if k.val = 0 then encA _ (l, fam _ l l' i, rowI _ l l' i)
      else encA _ (l', ιA _ (fam _ l l' i), colI _ l l' i) := by
  simp only [cutTupM, letterOf_letter]

/-- The tuple at the cut with matrix indices of a coordinate of a typed `X`. -/
theorem cutTupM_odd_apply (b : Bool) (l l' : J₀)
    (i : (P.gauge gg).fibre.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l') (k : Fin (sOf ρ (ρ.letter (.odd b)))) :
    MTup (ρ.letter (.odd b)) l l' i k =
      if k.val = 0 then encE (l, (blkX _ l l' i).1, rowI _ l l' i)
      else if k.val = 3 then encE (l', (blkX _ l l' i).2, colI _ l l' i)
      else if k.val = multIdx b then
        encX ((if b then l' else l), (if b then l else l'), (if b then (blkX _ l l' i).swap else blkX _ l l' i),
          multX _ l l' i)
      else 0 := by
  simp only [cutTupM, letterOf_letter]

/-- **The tuples at the cut with matrix indices of two coordinates of `A` at reversed labels are reversed exactly when
the tag of the first is the partner tag of the other and the row and column indices are exchanged**, the partner tags
an involution (`hιA`). -/
theorem cutTupM_even_rev (hιA : ∀ v : Gy (someL σ' (ρ.letter .even)), ιA _ (ιA _ v) = v) (l m : J₀)
    (j' : R.Idx (.letter (someL σ' (ρ.letter .even))) l m) (j : R.Idx (.letter (someL σ' (ρ.letter .even))) m l) :
    MTup (ρ.letter .even) l m j' = MTup (ρ.letter .even) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even ↔
      fam _ l m j' = ιA _ (fam _ m l j) ∧ rowI _ l m j' = colI _ m l j ∧ colI _ l m j' = rowI _ m l j := by
  have h2 : sOf ρ (ρ.letter .even) = 2 := sOf_even ρ
  have hr : ∀ k : Fin (sOf ρ (ρ.letter .even)), (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even k).val = 1 - k.val :=
    fun k => by
      have e : (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even k).val = sOf ρ (ρ.letter .even) - 1 - k.val := rfl
      omega
  have hL : ∀ k : Fin (sOf ρ (ρ.letter .even)), MTup (ρ.letter .even) l m j' k =
      if k.val = 0 then encA _ (l, fam _ l m j', rowI _ l m j') else encA _ (m, ιA _ (fam _ l m j'), colI _ l m j') :=
    fun k => cutTupM_even_apply ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA l m j' k
  have hR : ∀ k : Fin (sOf ρ (ρ.letter .even)),
      MTup (ρ.letter .even) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even k) =
        if 1 - k.val = 0 then encA _ (m, fam _ m l j, rowI _ m l j) else encA _ (l, ιA _ (fam _ m l j), colI _ m l j) :=
    fun k => by rw [cutTupM_even_apply ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA m l j, hr]
  constructor
  · intro h
    have h0 : 0 < sOf ρ (ρ.letter .even) := by omega
    have h1 : 1 < sOf ρ (ρ.letter .even) := by omega
    have e0 : encA _ (l, fam _ l m j', rowI _ l m j') = encA _ (l, ιA _ (fam _ m l j), colI _ m l j) :=
      calc encA _ (l, fam _ l m j', rowI _ l m j') = MTup (ρ.letter .even) l m j' ⟨0, h0⟩ :=
            ((hL _).trans (ite_eq_left rfl)).symm
        _ = MTup (ρ.letter .even) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even ⟨0, h0⟩) := congrFun h _
        _ = encA _ (l, ιA _ (fam _ m l j), colI _ m l j) := (hR _).trans (ite_eq_right (by simp))
    have e1 : encA _ (m, ιA _ (fam _ l m j'), colI _ l m j') = encA _ (m, fam _ m l j, rowI _ m l j) :=
      calc encA _ (m, ιA _ (fam _ l m j'), colI _ l m j') = MTup (ρ.letter .even) l m j' ⟨1, h1⟩ :=
            ((hL _).trans (ite_eq_right (by simp))).symm
        _ = MTup (ρ.letter .even) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even ⟨1, h1⟩) := congrFun h _
        _ = encA _ (m, fam _ m l j, rowI _ m l j) := (hR _).trans (ite_eq_left (by simp))
    have e0' := (encA _).injective e0
    have e1' := (encA _).injective e1
    simp only [Prod.mk.injEq, true_and] at e0' e1'
    exact ⟨e0'.1, e0'.2, e1'.2⟩
  · rintro ⟨hf, hrc, hcr⟩
    funext k
    have hk : k.val < 2 := lt_of_lt_of_eq k.isLt h2
    refine (hL k).trans (Eq.trans ?_ (hR k).symm)
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · rw [ite_eq_left h0, ite_eq_right (show ¬(1 - k.val = 0) by omega), hf, hrc]
    · rw [ite_eq_right (show ¬(k.val = 0) by omega), ite_eq_left (show 1 - k.val = 0 by omega), hf, hιA, hcr]

/-- **The tuples at the cut with matrix indices of coordinates of the dual of a typed `X` and of `X` at reversed labels
are reversed exactly when the row and column indices are exchanged, the blocks reversed and the multiplicity numbers
equal.** -/
theorem cutTupM_odd_rev (b : Bool) (l m : J₀)
    (j' : R.Idx (.letter (someL σ' (ρ.letter (.odd (!b))))) l m)
    (j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) m l) :
    MTup (ρ.letter (.odd (!b))) l m j' = MTup (ρ.letter (.odd b)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ↔
      rowI _ l m j' = colI _ m l j ∧ colI _ l m j' = rowI _ m l j ∧ blkX _ l m j' = (blkX _ m l j).swap ∧
        multX _ l m j' = multX _ m l j := by
  have h4 : sOf ρ (ρ.letter (.odd (!b))) = 4 := sOf_odd ρ (!b)
  have hr : ∀ k : Fin (sOf ρ (ρ.letter (.odd (!b)))),
      (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) k).val = 3 - k.val := fun k => by
    have e : (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) k).val = sOf ρ (ρ.letter (.odd b)) - 1 - k.val := rfl
    have h4' := sOf_odd ρ b
    omega
  have key : ∀ k : Fin (sOf ρ (ρ.letter (.odd (!b)))), k.val = multIdx (!b) ↔ 3 - k.val = multIdx b := fun k => by
    have hk : k.val < 4 := lt_of_lt_of_eq k.isLt h4
    cases b <;> simp only [multIdx, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hL : ∀ k : Fin (sOf ρ (ρ.letter (.odd (!b)))),
      MTup (ρ.letter (.odd (!b))) l m j' k =
        if k.val = 0 then encE (l, (blkX _ l m j').1, rowI _ l m j')
        else if k.val = 3 then encE (m, (blkX _ l m j').2, colI _ l m j')
        else if k.val = multIdx (!b) then
          encX ((if b then l else m), (if b then m else l), (if b then blkX _ l m j' else (blkX _ l m j').swap),
            multX _ l m j')
        else 0 := fun k => by
    rw [cutTupM_odd_apply ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) l m j' k]
    cases b <;> rfl
  have hR : ∀ k : Fin (sOf ρ (ρ.letter (.odd (!b)))),
      MTup (ρ.letter (.odd b)) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) k) =
        if 3 - k.val = 0 then encE (m, (blkX _ m l j).1, rowI _ m l j)
        else if 3 - k.val = 3 then encE (l, (blkX _ m l j).2, colI _ m l j)
        else if 3 - k.val = multIdx b then
          encX ((if b then l else m), (if b then m else l), (if b then (blkX _ m l j).swap else blkX _ m l j),
            multX _ m l j)
        else 0 := fun k => by
    rw [cutTupM_odd_apply ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b m l j, hr]
  have hb0 : multIdx (!b) ≠ 0 := multIdx_ne_zero (!b)
  have hb3 : multIdx (!b) ≠ 3 := multIdx_ne_three (!b)
  have hblk : ∀ u v : Blk × Blk, (if b then u else u.swap) = (if b then v.swap else v) ↔ u = v.swap := fun u v => by
    cases b
    · show u.swap = v ↔ u = v.swap
      exact ⟨fun h => by rw [← h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    · exact Iff.rfl
  have h30 : ¬(3 - multIdx (!b) = 0) := by cases b <;> simp [multIdx]
  have h33 : ¬(3 - multIdx (!b) = 3) := by cases b <;> simp [multIdx]
  have hk3 : 3 - multIdx (!b) = multIdx b := by cases b <;> simp [multIdx]
  have hm4 : multIdx (!b) < 4 := by cases b <;> simp [multIdx]
  constructor
  · intro h
    have h0 : 0 < sOf ρ (ρ.letter (.odd (!b))) := by omega
    have h3 : 3 < sOf ρ (ρ.letter (.odd (!b))) := by omega
    have hmb : multIdx (!b) < sOf ρ (ρ.letter (.odd (!b))) := by omega
    have e0 : encE (l, (blkX _ l m j').1, rowI _ l m j') = encE (l, (blkX _ m l j).2, colI _ m l j) :=
      calc encE (l, (blkX _ l m j').1, rowI _ l m j') = MTup (ρ.letter (.odd (!b))) l m j' ⟨0, h0⟩ :=
            ((hL _).trans (ite_eq_left rfl)).symm
        _ = MTup (ρ.letter (.odd b)) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ⟨0, h0⟩) := congrFun h _
        _ = encE (l, (blkX _ m l j).2, colI _ m l j) :=
            (hR _).trans ((ite_eq_right (by simp)).trans (ite_eq_left (by simp)))
    have e3 : encE (m, (blkX _ l m j').2, colI _ l m j') = encE (m, (blkX _ m l j).1, rowI _ m l j) :=
      calc encE (m, (blkX _ l m j').2, colI _ l m j') = MTup (ρ.letter (.odd (!b))) l m j' ⟨3, h3⟩ :=
            ((hL _).trans ((ite_eq_right (by simp)).trans (ite_eq_left rfl))).symm
        _ = MTup (ρ.letter (.odd b)) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ⟨3, h3⟩) := congrFun h _
        _ = encE (m, (blkX _ m l j).1, rowI _ m l j) := (hR _).trans (ite_eq_left (by simp))
    have em : encX ((if b then l else m), (if b then m else l), (if b then blkX _ l m j' else (blkX _ l m j').swap),
          multX _ l m j') =
        encX ((if b then l else m), (if b then m else l), (if b then (blkX _ m l j).swap else blkX _ m l j),
          multX _ m l j) :=
      calc _ = MTup (ρ.letter (.odd (!b))) l m j' ⟨multIdx (!b), hmb⟩ :=
            ((hL _).trans ((ite_eq_right hb0).trans ((ite_eq_right hb3).trans (ite_eq_left rfl)))).symm
        _ = MTup (ρ.letter (.odd b)) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ⟨multIdx (!b), hmb⟩) :=
            congrFun h _
        _ = _ := (hR _).trans ((ite_eq_right h30).trans ((ite_eq_right h33).trans (ite_eq_left hk3)))
    have e0' := encE.injective e0
    have e3' := encE.injective e3
    have em' := encX.injective em
    simp only [Prod.mk.injEq, true_and] at e0' e3' em'
    exact ⟨e0'.2, e3'.2, (hblk _ _).mp em'.1, em'.2⟩
  · rintro ⟨hrc, hcr, hbk, hmu⟩
    funext k
    have hk : k.val < 4 := lt_of_lt_of_eq k.isLt h4
    refine (hL k).trans (Eq.trans ?_ (hR k).symm)
    by_cases h0 : k.val = 0
    · rw [ite_eq_left h0, ite_eq_right (show ¬(3 - k.val = 0) by omega), ite_eq_left (show 3 - k.val = 3 by omega), hbk,
        Prod.fst_swap, hrc]
    by_cases h3 : k.val = 3
    · rw [ite_eq_right h0, ite_eq_left h3, ite_eq_left (show 3 - k.val = 0 by omega), hbk,
        Prod.snd_swap, hcr]
    rw [ite_eq_right h0, ite_eq_right h3, ite_eq_right (show ¬(3 - k.val = 0) by omega),
      ite_eq_right (show ¬(3 - k.val = 3) by omega)]
    by_cases hm : k.val = multIdx (!b)
    · rw [ite_eq_left hm, ite_eq_left ((key k).mp hm), (hblk _ _).mpr hbk, hmu]
    · rw [ite_eq_right hm, ite_eq_right fun h' => hm ((key k).mpr h')]

end RevM

section GaugeCupM

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ')
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B K : ℕ} [NeZero B]
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even)))
  (blkOf : Gy (someL σ' (ρ.letter .even)) → Blk × Blk)
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m) (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)
  (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
  (rowA colA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Fin B)
  (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
  (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
  (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
  (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
  (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l)
  (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) (m₀ : Fin K)
  {n : ℕ} [NeZero n] (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)

open scoped Notation.LA_strands Notation.FamM Notation.RowM_ColM_etc Notation.GM_2

variable [NeZero d]

/-- **Every coordinate of `A` has a cup partner at the cut with matrix indices**: a coordinate of the partner tag at the
reversed labels with the row and column indices exchanged. -/
theorem cutM_hAdual (hGM : GM) (m l : J₀) (i : R.Idx (.letter LA) m l) :
    ∃ i' : R.Idx (.letter LA) l m, FamM _ l m i' = cutIota ρ σ' ιg _ (FamM _ m l i) ∧
      RowM _ l m i' = ColM _ m l i ∧ ColM _ l m i' = RowM _ m l i := by
  obtain ⟨i', h1, h2, h3⟩ := hGM.partnerA l m i
  refine ⟨i', ?_, ?_, ?_⟩
  · rw [cutFam_A, cutIota_A, h1]
  · rw [mergeAX_A, mergeAX_A, h2]
  · rw [mergeAX_A, mergeAX_A, h3]

/-- **Every coordinate of a typed `X` has a cup partner at the cut with matrix indices**: a coordinate of the dual `X`
at the reversed labels with the blocks reversed, the row and column indices exchanged and the same multiplicity
number. -/
theorem cutM_hXdual (hσ : Function.Injective σ') (hGM : GM) (b : Bool) (m l : J₀)
    (i : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) m l) :
    ∃ i' : R.Idx (.letter (someL σ' (ρ.letter (.odd (!b))))) l m, BlkM _ l m i' = (BlkM _ m l i).swap ∧
      RowM _ l m i' = ColM _ m l i ∧ ColM _ l m i' = RowM _ m l i ∧ MultXM _ l m i' = MultXM _ m l i := by
  cases b with
  | true =>
    obtain ⟨h1, h2, h3, h4⟩ := hGM.partnerX m l i
    refine ⟨πX m l i, ?_, ?_, ?_, ?_⟩
    · show mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf (tagIx (ρ.letter .even) 0))
        (letterX ρ σ' false) l m (πX m l i) = (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX
          (blkOf (tagIx (ρ.letter .even) 0)) (letterX ρ σ' true) m l i).swap
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h1]
    · show mergeAX ρ σ' rowA rowX 0 (letterX ρ σ' false) l m (πX m l i) =
        mergeAX ρ σ' colA colX 0 (letterX ρ σ' true) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h2]
    · show mergeAX ρ σ' colA colX 0 (letterX ρ σ' false) l m (πX m l i) =
        mergeAX ρ σ' rowA rowX 0 (letterX ρ σ' true) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h3]
    · show mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' false) l m (πX m l i) =
        mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' true) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h4]
  | false =>
    obtain ⟨h1, h2, h3, h4⟩ := hGM.partnerX l m ((πX l m).symm i)
    rw [Equiv.apply_symm_apply] at h1 h2 h3 h4
    refine ⟨(πX l m).symm i, ?_, ?_, ?_, ?_⟩
    · show mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf (tagIx (ρ.letter .even) 0))
        (letterX ρ σ' true) l m ((πX l m).symm i) = (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX
          (blkOf (tagIx (ρ.letter .even) 0)) (letterX ρ σ' false) m l i).swap
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h1, Prod.swap_swap]
    · show mergeAX ρ σ' rowA rowX 0 (letterX ρ σ' true) l m ((πX l m).symm i) =
        mergeAX ρ σ' colA colX 0 (letterX ρ σ' false) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h3]
    · show mergeAX ρ σ' colA colX 0 (letterX ρ σ' true) l m ((πX l m).symm i) =
        mergeAX ρ σ' rowA rowX 0 (letterX ρ σ' false) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h2]
    · show mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' true) l m ((πX l m).symm i) =
        mergeAX ρ σ' (fun _ _ _ => m₀) multX m₀ (letterX ρ σ' false) m l i
      rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, h4]

/-- **The matching of the cups of a typed `X` and its dual pairs the coordinates with reversed data**: a coordinate of
the dual `X` at `(l, m)` is the partner of a coordinate of `X` at `(m, l)` exactly when its blocks are reversed, its row
and column indices exchanged and its multiplicity number the same. -/
theorem cutM_match_iff (hσ : Function.Injective σ') (hGM : GM) (l m : J₀) (j' : R.Idx (.letter (letterX ρ σ' true)) l m)
    (j : R.Idx (.letter (letterX ρ σ' false)) m l) :
    j' = (πX l m).symm j ↔ RowM _ l m j' = ColM _ m l j ∧ ColM _ l m j' = RowM _ m l j ∧
      BlkM _ l m j' = (BlkM _ m l j).swap ∧ MultXM _ l m j' = MultXM _ m l j := by
  have hdata : ∀ c : R.Idx (.letter (letterX ρ σ' true)) l m, πX l m c = j →
      RowM _ l m c = ColM _ m l j ∧ ColM _ l m c = RowM _ m l j ∧ BlkM _ l m c = (BlkM _ m l j).swap ∧
        MultXM _ l m c = MultXM _ m l j := fun c hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hGM.partnerX l m c
    rw [hc] at h1 h2 h3 h4
    rw [mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ,
      mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ, mergeAX_X ρ σ' _ _ _ hσ]
    exact ⟨h3.symm, h2.symm, by rw [h1, Prod.swap_swap], h4.symm⟩
  constructor
  · rintro rfl
    exact hdata _ (Equiv.apply_symm_apply _ _)
  · rintro ⟨hr, hc, hb, hm⟩
    obtain ⟨hr', hc', hb', hm'⟩ := hdata ((πX l m).symm j) (Equiv.apply_symm_apply _ _)
    rw [mergeAX_X ρ σ' _ _ _ hσ] at hr hc hb hm hr' hc' hb' hm'
    exact hGM.injX true l m j' _ (hb.trans hb'.symm) (hr.trans hr'.symm) (hc.trans hc'.symm) (hm.trans hm'.symm)

set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters R V hGM.unitary)

set_option hygiene false in
local notation "MTupG" =>
  (cutTupM ρ P (FibreGauge.ofLetters R V hGM.unitary) σ' FamM mult enc RowM ColM BlkM MultXM encA encE encX
    (cutIota ρ σ' ιg))

/-- **The cups at the cut with matrix indices are the matchings of the cup partners** (Lemma 17.27): in a coherent
matrix-unit gauge at the cut, with the partner tags an involution inverting the grades (`hιg`, `hιgr`) and the frames
of the two `X` reversing their transitions (`hXtr`), the entry of the cup of a letter between coordinates of `x*` at
`(l, m)` and of `x` at `(m, l)` is one exactly when their grades are inverse and their tuples at the cut with matrix
indices reversed. -/
theorem cutM_hcupM (hσ : Function.Injective σ') (hGM : GM) (hιg : Function.Involutive ιg)
    (hιgr : ∀ v : Gy LA, grOf _ (ιg v) = (grOf _ v)⁻¹)
    (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
    (hXtr : ∀ (b : Bool) (m l : J₀), trXL (!b) l m = (trXL b m l)⁻¹)
    (x : CompiledLetter N) (l m : J₀)
    (s' : Fin (pdim (P.gauge GG).fibre (someL σ') (ρ.letter (CompiledLetter.dualL x))))
    (t : Fin (pdim (P.gauge GG).fibre (someL σ') (ρ.letter x)))
    (hs' : coordLabels (P.gauge GG).fibre (someL σ') _ s' = (l, m))
    (ht : coordLabels (P.gauge GG).fibre (someL σ') _ t = (m, l)) :
    (kronAt (P.gauge GG).fibre (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l *
        cupFamily ρ (P.gauge GG).fibre σ' LB x l l * (kronAt (P.gauge GG).fibre (someL σ') [] l l)ᴴ) (s', (t, ())) () =
      if grT (P.gauge GG).fibre (someL σ') (gaugeGr ρ trXL P GG σ' grOf FamM) _ s' =
          (grT (P.gauge GG).fibre (someL σ') (gaugeGr ρ trXL P GG σ' grOf FamM) _ t)⁻¹ ∧
          tupT (P.gauge GG).fibre (someL σ') (sOf ρ) MTupG _ s' =
            tupT (P.gauge GG).fibre (someL σ') (sOf ρ) MTupG _ t ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x
      then 1 else 0 := by
  obtain ⟨j', rfl⟩ := exists_tot_of_labels σ' (P.gauge GG).fibre _ s' l m hs'
  obtain ⟨j, rfl⟩ := exists_tot_of_labels σ' (P.gauge GG).fibre _ t m l ht
  show cupK ρ (P.gauge GG).fibre σ' LB x l (totEquiv P.fibre (someL σ') _ ⟨(l, m), j'⟩)
    (totEquiv P.fibre (someL σ') _ ⟨(m, l), j⟩) = _
  rw [cupK_ofLetters_block ρ P V hGM.unitary σ' LB x l m j' j, grT_tot, grT_tot, tupT_tot, tupT_tot]
  clear hs' ht
  have hιA : ∀ v : Gy LA, cutIota ρ σ' ιg _ (cutIota ρ σ' ιg _ v) = v := fun v => by
    rw [cutIota_A]
    exact hιg v
  cases x with
  | even =>
    have hA := isSortT_even ρ
    have hX : ∀ b, ρ.letter (.odd b) ≠ ρ.letter .even := letter_odd_ne_even ρ
    revert j'
    refine fun (j' : R.Idx (.letter (someL σ' (ρ.letter .even))) l m) => ?_
    refine (hGM.cupA l m j' j).trans ?_
    have htup := cutTupM_even_rev ρ P GG σ' FamM mult enc RowM ColM BlkM MultXM encA encE encX (cutIota ρ σ' ιg) hιA
      l m j' j
    simp only [cutFam_A, cutIota_A, mergeAX_A] at htup
    have hiff : (famA l m j' = ιg (famA m l j) ∧ rowA l m j' = colA m l j ∧ colA l m j' = rowA m l j) ↔
        (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter .even) l m j' =
            (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter .even) m l j)⁻¹ ∧
          MTupG (ρ.letter .even) l m j' = MTupG (ρ.letter .even) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) .even) := by
      rw [gaugeGr_sort ρ trXL P GG σ' grOf FamM hA hX, gaugeGr_sort ρ trXL P GG σ' grOf FamM hA hX, cutFam_A]
      exact ⟨fun e => ⟨by rw [e.1, hιgr], htup.mpr e⟩, fun e => htup.mp e.2⟩
    exact if_congr hiff rfl rfl
  | odd b =>
    cases b with
    | false =>
      revert j'
      refine fun (j' : R.Idx (.letter (letterX ρ σ' true)) l m) => ?_
      refine (congrFun (congrFun (hGM.cupX0 l m) j') j).trans ?_
      have htup := cutTupM_odd_rev ρ P GG σ' FamM mult enc RowM ColM BlkM MultXM encA encE encX (cutIota ρ σ' ιg)
        false l m j' j
      have hiff : j' = (πX l m).symm j ↔
          (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (.odd true)) l m j' =
              (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (.odd false)) m l j)⁻¹ ∧
            MTupG (ρ.letter (.odd true)) l m j' =
              MTupG (ρ.letter (.odd false)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd false)) := by
        rw [gaugeGr_odd ρ trXL P GG σ' grOf FamM, gaugeGr_odd ρ trXL P GG σ' grOf FamM]
        exact ⟨fun e => ⟨hXtr false m l, htup.mpr ((cutM_match_iff ρ P σ' LB Tf tagIx ML MR ιg blkOf PX V famA rowA
            colA blkX rowX colX multX liveX πX m₀ hσ hGM l m j' j).mp e)⟩,
          fun e => (cutM_match_iff ρ P σ' LB Tf tagIx ML MR ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX
            m₀ hσ hGM l m j' j).mpr (htup.mp e.2)⟩
      exact if_congr hiff rfl rfl
    | true =>
      revert j'
      refine fun (j' : R.Idx (.letter (letterX ρ σ' false)) l m) => ?_
      refine (congrFun (congrFun (hGM.cupX1 m l) j') j).trans ?_
      have htup := cutTupM_odd_rev ρ P GG σ' FamM mult enc RowM ColM BlkM MultXM encA encE encX (cutIota ρ σ' ιg)
        true l m j' j
      have hm := cutM_match_iff ρ P σ' LB Tf tagIx ML MR ιg blkOf PX V famA rowA colA blkX rowX colX multX liveX πX m₀
        hσ hGM m l j j'
      have hsym : (RowM _ m l j = ColM _ l m j' ∧ ColM _ m l j = RowM _ l m j' ∧ BlkM _ m l j = (BlkM _ l m j').swap ∧
          MultXM _ m l j = MultXM _ l m j') ↔
          (RowM _ l m j' = ColM _ m l j ∧ ColM _ l m j' = RowM _ m l j ∧ BlkM _ l m j' = (BlkM _ m l j).swap ∧
            MultXM _ l m j' = MultXM _ m l j) := by
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h2.symm, h1.symm, by rw [h3, Prod.swap_swap], h4.symm⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h2.symm, h1.symm, by rw [h3, Prod.swap_swap], h4.symm⟩
      have hiff : j = (πX m l).symm j' ↔
          (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (.odd false)) l m j' =
              (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (.odd true)) m l j)⁻¹ ∧
            MTupG (ρ.letter (.odd false)) l m j' =
              MTupG (ρ.letter (.odd true)) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd true)) := by
        rw [gaugeGr_odd ρ trXL P GG σ' grOf FamM, gaugeGr_odd ρ trXL P GG σ' grOf FamM]
        exact ⟨fun e => ⟨hXtr true m l, htup.mpr (hsym.mp (hm.mp e))⟩, fun e => hm.mpr (hsym.mpr (htup.mp e.2))⟩
      exact if_congr hiff rfl rfl
  | line r b =>
    revert j'
    refine fun (j' : R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!b))))) l m) => ?_
    refine (hGM.lines r b l m j' j).trans ?_
    have hR : gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (CompiledLetter.ofLine (-r, !b))) l m j' =
          (gaugeGr ρ trXL P GG σ' grOf FamM (ρ.letter (CompiledLetter.ofLine (r, b))) m l j)⁻¹ ∧
          MTupG (ρ.letter (CompiledLetter.ofLine (-r, !b))) l m j' =
            MTupG (ρ.letter (CompiledLetter.ofLine (r, b))) m l j ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.line r b) := by
      rw [gaugeGr_line ρ trXL P GG σ' grOf FamM (-r, !b), gaugeGr_line ρ trXL P GG σ' grOf FamM (r, b), inv_one]
      refine ⟨rfl, ?_⟩
      funext k
      show MTupG (ρ.letter (CompiledLetter.ofLine (-r, !b))) l m j' k =
        MTupG (ρ.letter (CompiledLetter.ofLine (r, b))) m l j (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.line r b) k)
      simp only [cutTupM, letterOf_letter, CompiledLetter.ofLine]
    exact (ite_eq_left hR).symm

end GaugeCupM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
