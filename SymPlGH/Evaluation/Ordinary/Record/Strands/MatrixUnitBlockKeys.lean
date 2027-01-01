module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainBlockKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed block conditions of the collected blocks at the cut with matrix indices

See Lemmas 17.27 and 17.26.

A coordinate of a word of letters followed by one letter has a coordinate of the last letter (`lastIdx`); the slot of
the last letter at its position moves only that coordinate (`wordShift_lastIdx`) and is live where the slot of the last
letter is (`wordShift_lastIdx_live`), every coordinate of `A` being live at the cut (`hliveA`); and in frames which put
lines on index pairs that do not depend on the labels the strands of a word of lines followed by `A` are those of the
lines followed by those of the last coordinate (`tupStrands_lines_last`).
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

/-! ## The coordinate of the last letter -/

section LastLetter

variable {n : ℕ} {dim : Fin n → ℕ} {β : Type} (f : β → Fin n) (a : Fin n)

/-- **The coordinate of the last letter** of a coordinate of a word of letters followed by one letter. -/
def lastIdx : ∀ ls : List β, WordIdx dim (ls.map f ++ [a]) → Fin (dim a)
  | [], o => o.1
  | _ :: ls, o => lastIdx ls o.2

variable {Blk : Type} {B : ℕ} (Acts : Fin n → Prop) (S : ∀ x : Fin n, Acts x → IdxShift (Fin (dim x)) Blk B)

/-- **The slot at the position of the last letter of a word reads and moves the coordinate of the last letter.** -/
theorem wordShift_lastIdx (ha : Acts a) : ∀ (ls : List β) (hm : ls.length < (ls.map f ++ [a]).length)
    (h : Acts (ls.map f ++ [a])[ls.length]) (o : WordIdx dim (ls.map f ++ [a])),
    (wordShift Acts S (ls.map f ++ [a]) ls.length hm h).idx o = (S a ha).idx (lastIdx f a ls o) ∧
      (wordShift Acts S (ls.map f ++ [a]) ls.length hm h).blk o = (S a ha).blk (lastIdx f a ls o) ∧
      ∀ r, lastIdx f a ls ((wordShift Acts S (ls.map f ++ [a]) ls.length hm h).set o r) =
        (S a ha).set (lastIdx f a ls o) r
  | [], _, _, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | _ :: ls, _, h, o => wordShift_lastIdx ha ls _ h o.2

/-- **The slot at the position of the last letter of a word is live where the slot of the last letter is.** -/
theorem wordShift_lastIdx_live (ha : Acts a) : ∀ (ls : List β) (hm : ls.length < (ls.map f ++ [a]).length)
    (h : Acts (ls.map f ++ [a])[ls.length]) (o : WordIdx dim (ls.map f ++ [a])),
    (wordShift Acts S (ls.map f ++ [a]) ls.length hm h).live o = (S a ha).live (lastIdx f a ls o)
  | [], _, _, _ => rfl
  | _ :: ls, _, h, o => wordShift_lastIdx_live ha ls _ h o.2

/-- The last letter of a word of letters followed by one letter is that letter. -/
theorem getElem_map_append_length (ls : List β) (hm : ls.length < (ls.map f ++ [a]).length) :
    (ls.map f ++ [a])[ls.length] = a := by
  rw [List.getElem_append_right (by simp)]
  simp

end LastLetter

/-! ## The strands of a word of lines followed by `A` -/

section LinesLast

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  (σ' : Fin T.letters → ι)
  (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (trXL : Bool → J₀ → J₀ → G) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (lix : LineLetter N → Fin n × Fin n)

/-- The strands of a coordinate of a one-letter word are the strands of its letter. -/
theorem tupStrands_single (x : Fin T.letters) (i : WordIdx (pdim Φ (someL σ')) [x]) :
    tupStrands crd Fr tup i =
      List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x i.1, tupT Φ (someL σ') (sOf ρ) tup x i.1 j)) := by
  unfold tupStrands
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]

/-- **The strands of a coordinate of a word of lines followed by `A`** in frames which put the lines at the unit grade
on index pairs that do not depend on the labels: those of the lines, then those of the coordinate of `A`. -/
theorem tupStrands_lines_last (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2) :
    ∀ (ls : List (LineLetter N))
      (o : WordIdx (pdim Φ (someL σ')) (ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even])),
      tupStrands crd Fr tup o = ls.flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ (lastIdx _ _ ls o),
          tupT Φ (someL σ') (sOf ρ) tup _ (lastIdx _ _ ls o) j))
  | [], o => by
    show toListS (sOf ρ) [ρ.letter .even]
      (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup [ρ.letter .even] o) = _
    rw [toListS_tupCoords_cons, toListS_tupCoords_nil]
    simp [lastIdx]
  | ℓ :: ls, o => by
    have hst := tupStrands_lines_last TC hlineTup ls o.2
    unfold tupStrands at hst
    show toListS (sOf ρ)
      (ρ.letter (CompiledLetter.ofLine ℓ) :: (ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]))
      (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup
        (ρ.letter (CompiledLetter.ofLine ℓ) :: (ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++
          [ρ.letter .even])) o) = _
    rw [toListS_tupCoords_cons, hst, ofFn_of_eq_two (sOf_ofLine ρ ℓ), TC.lineGrade, hlineTup, hlineTup]
    simp [lastIdx]

end LinesLast

/-! ## The blocks of a coupon and letter operators -/

section CouponComm

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (hPt : ∀ x v s s', Pt x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPg : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')

set_option hygiene false in
local notation "WoC" => ((withReaders T.signature).output (Fin.castAdd T.letters c))

set_option hygiene false in
local notation "WiC" => ((withReaders T.signature).input (Fin.castAdd T.letters c))

include hPt hPg in
/-- **Letter operators commuting with the family of a coupon on the fibres commute with its block at a list of tags**,
when they keep the labels and commute with the projectors of the tags and the grade projectors. -/
theorem coupon_comm (c : Fin T.signature.coupons) (z : List (Fin d)) (l l' : J₀)
    (Lo Li : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hLo : ∀ x s s', Lo x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hLi : ∀ x s s', Li x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hcoT : ∀ x v, Lo x * Pt x v = Pt x v * Lo x) (hcoG : ∀ x v, Lo x * Pg x v = Pg x v * Lo x)
    (hciT : ∀ x v, Li x * Pt x v = Pt x v * Li x) (hciG : ∀ x v, Li x * Pg x v = Pg x v * Li x) (m m' : ℕ)
    (hΨ : shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Lo) WoC m l l' * Fam z (Fin.castAdd T.letters c, refs₀) l l' =
      Fam z (Fin.castAdd T.letters c, refs₀) l l' * shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Li) WiC m' l l') :
    posOp WoC (PosFam.single m Lo) * couponBlk ρ roleOf Φ σ' Pt Pg Fam c z l l' =
      couponBlk ρ roleOf Φ σ' Pt Pg Fam c z l l' * posOp WiC (PosFam.single m' Li) :=
  cfg_comm ρ roleOf _ _ (Fam z) (labels_ptAt Pt hPt z) (labels_ptAt Pg hPg z) (Fin.castAdd T.letters c, refs₀) l l' Lo
    Li hLo hLi (letterComm_outProj ρ roleOf Φ _ _ _ Lo (comm_ptAt Pt Lo hcoT _) (comm_ptAt Pg Lo hcoG _) _)
    (letterComm_inProj roleOf Φ _ _ _ Li (comm_ptAt Pt Li hciT _) (comm_ptAt Pg Li hciG _) _) m m' hΨ

end CouponComm

/-! ## The coordinates of `A` at the cut with matrix indices -/

section CutA

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  {M : Option ι → ℕ}
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)

open scoped Notation.PΦ_2_strands Notation.CoreT Notation.RowT_ColT Notation.MTup

set_option hygiene false in
local notation "TA" t:max j:max => tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j

/-- **The first strand of `A` at the cut fixes the left label, the tag and the row index.** -/
theorem cutA_strand0 (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val = 0) (h : TA t j = TA t' j) :
    (CoreT _ t).1.1 = (CoreT _ t').1.1 ∧ (CoreT _ t).2.1 = (CoreT _ t').2.1 ∧ RowT _ t = RowT _ t' := by
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t' j hj] at h
  obtain ⟨h1, h23⟩ := Prod.mk.inj ((encA _).injective h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  exact ⟨h1, h2, h3⟩

/-- **The second strand of `A` at the cut fixes the right label, the partner tag and the column index.** -/
theorem cutA_strand1 (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val ≠ 0) (h : TA t j = TA t' j) :
    (CoreT _ t).1.2 = (CoreT _ t').1.2 ∧ ιA _ (CoreT _ t).2.1 = ιA _ (CoreT _ t').2.1 ∧ ColT _ t = ColT _ t' := by
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t' j hj] at h
  obtain ⟨h1, h23⟩ := Prod.mk.inj ((encA _).injective h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  exact ⟨h1, h2, h3⟩

/-- Coordinates of `A` with one left label, tag and row index have one first strand at the cut. -/
theorem cutA_strand0_of (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val = 0) (h1 : (CoreT _ t).1.1 = (CoreT _ t').1.1) (h2 : (CoreT _ t).2.1 = (CoreT _ t').2.1)
    (h3 : RowT _ t = RowT _ t') : TA t j = TA t' j := by
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t' j hj, h1, h2, h3]

/-- Coordinates of `A` with one right label, tag and column index have one second strand at the cut. -/
theorem cutA_strand1_of (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val ≠ 0) (h1 : (CoreT _ t).1.2 = (CoreT _ t').1.2) (h2 : (CoreT _ t).2.1 = (CoreT _ t').2.1)
    (h3 : ColT _ t = ColT _ t') : TA t j = TA t' j := by
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t' j hj, h1, h2, h3]

variable (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)

include hinjA in
/-- **The labels, the tag and the matrix indices determine a coordinate of `A` at the cut.** -/
theorem cutA_eq (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (hl : (CoreT _ t).1 = (CoreT _ t').1)
    (hf : (CoreT _ t).2.1 = (CoreT _ t').2.1) (hr : RowT _ t = RowT _ t') (hc : ColT _ t = ColT _ t') : t = t' := by
  rcases h : (totEquiv PΦ (someL σ') (ρ.letter .even)).symm t with ⟨⟨a, b⟩, i⟩
  rcases h' : (totEquiv PΦ (someL σ') (ρ.letter .even)).symm t' with ⟨⟨a', b'⟩, i'⟩
  obtain rfl : t = totEquiv PΦ (someL σ') _ ⟨(a, b), i⟩ := (Equiv.symm_apply_eq _).mp h
  obtain rfl : t' = totEquiv PΦ (someL σ') _ ⟨(a', b'), i'⟩ := (Equiv.symm_apply_eq _).mp h'
  rw [coreT_totEquiv, coreT_totEquiv] at hl hf
  rw [rowT_totEquiv, rowT_totEquiv] at hr
  rw [colT_totEquiv, colT_totEquiv] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  rw [hinjA a b i i' hf hr hc]

include hinjA in
/-- **The index tuple of a coordinate of `A` at the cut determines it.** -/
theorem cutA_tup_inj (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even)))
    (h : tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t = tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t') :
    t = t' := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  obtain ⟨e1, e2, e3⟩ := cutA_strand0 ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t t' ⟨0, h0⟩ rfl
    (congrFun h _)
  obtain ⟨e4, -, e6⟩ := cutA_strand1 ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t t' ⟨1, h1⟩
    one_ne_zero (congrFun h _)
  exact cutA_eq ρ P gg σ' fam rowI colI blkX multX hinjA t t' (Prod.ext e1 e4) e2 e3 e6

end CutA

/-- **The index of the strand at a position after a prefix** is the index at the position in the list without the
prefix. -/
theorem crdAt_drop {G : Type} {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd) (ys : List (Fin sd))
    (L j : ℕ) : crdAt crd ys (L + j) = crdAt crd (ys.drop L) j := by
  unfold crdAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The positions of the row letter of a collected block. -/
theorem blockPos_zero {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)
    (L : ℕ) (ys xs : List (Fin sd)) : blockPos crd L 0 ys xs = (crdAt crd ys L, crdAt crd xs 0) :=
  rfl

/-- The positions of the column letter of a collected block. -/
theorem blockPos_one {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)
    (L : ℕ) (ys xs : List (Fin sd)) : blockPos crd L 1 ys xs = (crdAt crd ys (L + 1), crdAt crd xs 1) :=
  rfl

/-! ## The words of a collected block -/

section BlockWords

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- The output of a block coupon is longer than its line word. -/
theorem block_hmo (w : W) :
    (ρ.words w).length < ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))).length := by
  rw [block_output]
  simp

/-- The input of a block coupon is nonempty. -/
theorem block_hmi (w : W) :
    0 < ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))).length := by
  rw [block_input]
  simp

/-- The letter of a collected block after its lines carries matrix units. -/
theorem block_hao (w : W) :
    ActsT ρ (((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))[(ρ.words w).length]'
      (block_hmo ρ w)) := by
  rw [getElem_of_eq' (block_output ρ w), getElem_map_append_length]
  exact Or.inl rfl

/-- The input letter of a collected block carries matrix units. -/
theorem block_hai (w : W) :
    ActsT ρ (((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))[0]'(block_hmi ρ w)) := by
  rw [getElem_of_eq' (block_input ρ w)]
  exact Or.inl rfl

end BlockWords

/-! ## The collected blocks at the cut with matrix indices -/

section BlockCut

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)

open scoped Notation.PΦ_2_strands Notation.CoreT Notation.RowT_ColT Notation.MTup Notation.GPt

set_option hygiene false in
local notation "TA" t:max j:max => tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j

/-- **A coordinate of `A` is on the projector of a tag in the gauge exactly when it carries the tag index.** -/
theorem gaugePt_A_ne (v : Fin d) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))) :
    GPt (ρ.letter .even) v t t ≠ 0 ↔ (CoreT _ t).2.1 = tagIx _ v := by
  rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v, Matrix.diagonal_apply_eq]
  show (if famT P gg σ' fam _ t = tagIx _ v then (1 : ℂ) else 0) ≠ 0 ↔ famT P gg σ' fam _ t = tagIx _ v
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hliveA : ∀ s : Fin (pdim PΦ (someL σ') (ρ.letter .even)), liveT P gg σ' liveI (ρ.letter .even) s = true)
  (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).1)

open scoped Notation.CutRow Notation.CutCol Notation.MFr

include hexM hinjA hinjX hliveA H hptX in
/-- **The nonzero entries of a matrix between a word of lines followed by `A` and `A` are keyed at the column letter
on admitted strand lists** (Section 17): when the units of the row slots and of the column slots of `A` commute with
it (`hR`, `hC`), the output `A` of a nonzero entry carries the strands of its input (`hio`), the input of a nonzero
entry is a coordinate of `A` on the projector of a tag (`hent`), the partner tags of `A` are injective (`hιA`) and the
admitted strand lists carry the strands of a coordinate of `A` on the projector of a tag (`hadm`). -/
theorem block_keyedOn_core (ls : List (LineLetter N)) {wo wi : List (Fin T.letters)}
    (hwo : wo = ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even])
    (hwi : wi = [ρ.letter .even])
    (Km : Matrix (WordIdx (pdim PΦ (someL σ')) wo) (WordIdx (pdim PΦ (someL σ')) wi) ℂ)
    (hmo : ls.length < wo.length) (hao : ActsT ρ wo[ls.length]) (hmi : 0 < wi.length) (hai : ActsT ρ wi[0])
    (hR : OpCommute (wordShift (ActsT ρ) CutRow wo ls.length hmo hao) (wordShift (ActsT ρ) CutRow wi 0 hmi hai) Km)
    (hC : OpCommute (wordShift (ActsT ρ) CutCol wo ls.length hmo hao) (wordShift (ActsT ρ) CutCol wi 0 hmi hai) Km)
    (hio : ∀ o i, Km o i ≠ 0 → (tupStrands crd MFr MTup o).drop (2 * ls.length) = tupStrands crd MFr MTup i)
    (hent : ∀ o i, Km o i ≠ 0 → ∃ (v : Fin d) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))),
      GPt (ρ.letter .even) v t t ≠ 0 ∧
        tupStrands crd MFr MTup i = List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t, TA t j)))
    (hιA : ∀ f f' : Gy (someL σ' (ρ.letter .even)), ιA _ f = ιA _ f' → f = f')
    (adm : List (Fin sd) → List (Fin sd) → Prop)
    (hadm : ∀ ys xs, adm ys xs → ∃ (v : Fin d) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))),
      GPt (ρ.letter .even) v t t ≠ 0 ∧ crdAt crd xs 0 = TA t ⟨0, by rw [sOf_even]; omega⟩ ∧
        crdAt crd xs 1 = TA t ⟨1, by rw [sOf_even]; omega⟩) :
    KeyedOn (· = 1) (blockPos crd (2 * ls.length)) (fun o i => Km o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) adm := by
  subst hwo hwi
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have hloC : ∀ o, (wordShift (ActsT ρ) CutCol _ ls.length hmo hao).live o = true := fun o => by
    rw [wordShift_lastIdx_live (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even) (ActsT ρ) CutCol hA ls hmo
      hao o]
    exact hliveA _
  have hloR : ∀ o, (wordShift (ActsT ρ) CutRow _ ls.length hmo hao).live o = true := fun o => by
    rw [wordShift_lastIdx_live (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even) (ActsT ρ) CutRow hA ls hmo
      hao o]
    exact hliveA _
  have hliC : ∀ i, (wordShift (ActsT ρ) CutCol _ 0 hmi hai).live i = true := fun i => hliveA i.1
  have hliR : ∀ i, (wordShift (ActsT ρ) CutRow _ 0 hmi hai).live i = true := fun i => hliveA i.1
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  -- the strands of an input and their indices
  have hsI : ∀ (i : WordIdx (pdim PΦ (someL σ')) [ρ.letter .even]) (j : ℕ) (hj : j < sOf ρ (ρ.letter .even)),
      crdAt crd (tupStrands crd MFr MTup i) j = TA i.1 ⟨j, hj⟩ := fun i j hj => by
    rw [tupStrands_single ρ PΦ σ' crd]
    exact crdAt_A ρ crd _ _ j hj
  -- the output strands of a nonzero entry at the positions of `A`
  have hsO : ∀ o i, Km o i ≠ 0 → ∀ j, crdAt crd (tupStrands crd MFr MTup o) (2 * ls.length + j) =
      crdAt crd (tupStrands crd MFr MTup i) j := fun o i he j => by
    rw [crdAt_drop, hio o i he]
  -- the input of a nonzero entry is on the projector of a tag
  have hin : ∀ o i, Km o i ≠ 0 → ∃ v, GPt (ρ.letter .even) v i.1 i.1 ≠ 0 := fun o i he => by
    obtain ⟨v, t, hP, hst⟩ := hent o i he
    rw [tupStrands_single ρ PΦ σ' crd] at hst
    obtain rfl := cutA_tup_inj ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA hinjA _ _
      (ofFn_crd_inj ρ crd hst)
    exact ⟨v, hP⟩
  -- two coordinates of `A` with one left label and tag, one on a projector, have one right label
  have hright : ∀ (v : Fin d) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))), GPt _ v t t ≠ 0 →
      (CoreT _ t).1.1 = (CoreT _ t').1.1 → (CoreT _ t).2.1 = (CoreT _ t').2.1 → (CoreT _ t).1 = (CoreT _ t').1 :=
    fun v t t' hP hl hf => by
      have hP' : GPt _ v t' t' ≠ 0 := (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t').mpr
        (hf ▸ (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t).mp hP)
      have st := TC.shift _ v t (isSortT_even ρ) ⟨t, Or.inl hP⟩
      have st' := TC.shift _ v t' (isSortT_even ρ) ⟨t', Or.inl hP'⟩
      exact Prod.ext hl (by
        show (coordLabels PΦ (someL σ') _ t).2 = (coordLabels PΦ (someL σ') _ t').2
        rw [st, st', show (coordLabels PΦ (someL σ') _ t).1 = (coordLabels PΦ (someL σ') _ t').1 from hl])
  refine ⟨fun ys xs hadmx h => ?_, fun o i o' i' he he' hk => ?_⟩
  · obtain ⟨v₀, t₀, hP₀, hx0, hx1⟩ := hadm ys xs hadmx
    obtain ⟨o₁, i₁, he₁, hp₁⟩ := h 0
    obtain ⟨o₂, i₂, he₂, hp₂⟩ := h 1
    rw [blockPos_zero, blockPos_zero, Prod.mk.injEq] at hp₁
    rw [blockPos_one, blockPos_one, Prod.mk.injEq] at hp₂
    have hc := hC.support he₁ (hloC o₁)
    refine ⟨(wordShift (ActsT ρ) CutCol _ ls.length hmo hao).set o₁ (ColT _ t₀),
      (wordShift (ActsT ρ) CutCol _ 0 hmi hai).set i₁ (ColT _ t₀), ?_, fun j => ?_⟩
    · rw [hC.shift hc.1 hc.2 _ (hloC o₁) (hliC i₁)]
      exact he₁
    · have he : Km ((wordShift (ActsT ρ) CutCol _ ls.length hmo hao).set o₁ (ColT _ t₀))
          ((wordShift (ActsT ρ) CutCol _ 0 hmi hai).set i₁ (ColT _ t₀)) ≠ 0 := by
        rw [hC.shift hc.1 hc.2 _ (hloC o₁) (hliC i₁)]
        exact he₁
      -- the moved input is the coordinate of the admitted strands
      have hst0 : TA i₁.1 ⟨0, h0⟩ = TA t₀ ⟨0, h0⟩ := by
        rw [← hsI i₁ 0 h0, hp₁.2, hx0]
      obtain ⟨el, ef, er⟩ := cutA_strand0 ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ ⟨0, h0⟩ rfl
        hst0
      obtain ⟨v₁, hP₁⟩ := hin o₁ i₁ he₁
      have hmv : (wordShift (ActsT ρ) CutCol _ 0 hmi hai).set i₁ (ColT _ t₀) =
          ((CutCol _ hA).set i₁.1 (ColT _ t₀), i₁.2) := rfl
      have hcore := cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ hA i₁.1 (ColT _ t₀)
      have hrow := cutCol_row_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ hA i₁.1 (ColT _ t₀)
      have hcol : ColT _ ((CutCol _ hA).set i₁.1 (ColT _ t₀)) = ColT _ t₀ := (CutCol _ hA).idx_set _ _ (hliveA _)
      have heq : (CutCol _ hA).set i₁.1 (ColT _ t₀) = t₀ :=
        cutA_eq ρ P gg σ' fam rowI colI blkX multX hinjA _ _
          (by rw [hcore]; exact hright v₁ i₁.1 t₀ hP₁ el ef)
          (by rw [hcore]; exact ef) (by rw [hrow]; exact er) hcol
      have hxs : ∀ j hj, crdAt crd (tupStrands crd MFr MTup
          ((wordShift (ActsT ρ) CutCol _ 0 hmi hai).set i₁ (ColT _ t₀))) j = TA t₀ ⟨j, hj⟩ := fun j hj => by
        rw [hsI _ j hj, hmv]
        dsimp only
        rw [heq]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · rw [blockPos_zero, blockPos_zero]
        refine Prod.ext ?_ ?_
        · have e := hsO _ _ he 0
          rw [Nat.add_zero] at e
          rw [e, hxs 0 h0, ← hx0, ← hp₁.2, ← hp₁.1]
          have e₁ := hsO _ _ he₁ 0
          rw [Nat.add_zero] at e₁
          exact e₁.symm
        · rw [hxs 0 h0, ← hx0]
      · rw [blockPos_one, blockPos_one]
        refine Prod.ext ?_ ?_
        · rw [hsO _ _ he 1, hxs 1 h1, ← hx1, ← hp₂.2, ← hp₂.1, hsO _ _ he₂ 1]
        · rw [hxs 1 h1, ← hx1]
  · have hk1 := hk 1 rfl
    rw [blockPos_one, blockPos_one, Prod.mk.injEq] at hk1
    have hr := hR.support he (hloR o)
    refine ⟨(wordShift (ActsT ρ) CutRow _ ls.length hmo hao).set o (RowT _ i'.1),
      (wordShift (ActsT ρ) CutRow _ 0 hmi hai).set i (RowT _ i'.1), hR.shift hr.1 hr.2 _ (hloR o) (hliR i),
      fun j => ?_⟩
    have he'' : Km ((wordShift (ActsT ρ) CutRow _ ls.length hmo hao).set o (RowT _ i'.1))
        ((wordShift (ActsT ρ) CutRow _ 0 hmi hai).set i (RowT _ i'.1)) ≠ 0 := by
      rw [hR.shift hr.1 hr.2 _ (hloR o) (hliR i)]
      exact he
    have hst1 : TA i.1 ⟨1, h1⟩ = TA i'.1 ⟨1, h1⟩ := by
      rw [← hsI i 1 h1, ← hsI i' 1 h1, hk1.2]
    obtain ⟨el, ef, ec⟩ := cutA_strand1 ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ ⟨1, h1⟩
      one_ne_zero hst1
    have ef' := hιA _ _ ef
    obtain ⟨v, hP⟩ := hin o i he
    have hP' : GPt _ v i'.1 i'.1 ≠ 0 := (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v _).mpr
      (ef' ▸ (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v _).mp hP)
    have st := TC.shift _ v i.1 (isSortT_even ρ) ⟨i.1, Or.inl hP⟩
    have st' := TC.shift _ v i'.1 (isSortT_even ρ) ⟨i'.1, Or.inl hP'⟩
    have hl : (CoreT _ i.1).1.1 = (CoreT _ i'.1).1.1 := smul_left_cancel (tagTr v) (by
      show tagTr v • (coordLabels PΦ (someL σ') _ i.1).1 = tagTr v • (coordLabels PΦ (someL σ') _ i'.1).1
      rw [← st, ← st']
      exact el)
    have hcore := cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ hA i.1 (RowT _ i'.1)
    have hcol := cutRow_col_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX _ hA i.1 (RowT _ i'.1)
    have hrow : RowT _ ((CutRow _ hA).set i.1 (RowT _ i'.1)) = RowT _ i'.1 := (CutRow _ hA).idx_set _ _ (hliveA _)
    have heq : (CutRow _ hA).set i.1 (RowT _ i'.1) = i'.1 :=
      cutA_eq ρ P gg σ' fam rowI colI blkX multX hinjA _ _ (by rw [hcore]; exact Prod.ext hl el)
        (by rw [hcore]; exact ef') hrow (by rw [hcol]; exact ec)
    have hii : (wordShift (ActsT ρ) CutRow _ 0 hmi hai).set i (RowT _ i'.1) = i' := by
      show ((CutRow _ hA).set i.1 (RowT _ i'.1), i.2) = i'
      rw [heq]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [blockPos_zero, blockPos_zero]
      have e := hsO _ _ he'' 0
      have e' := hsO _ _ he' 0
      rw [Nat.add_zero] at e e'
      rw [e, e', hii]
    · rw [blockPos_one, blockPos_one, hsO _ _ he'' 1, hsO _ _ he' 1, hii]

include hexM hinjA hinjX hliveA H hptX in
/-- **The output `A` of a nonzero entry of a matrix between a word of lines followed by `A` and `A` carries the
strands of its input** when the units of the row slots and of the column slots of `A` commute with it (`hR`, `hC`) and
its input and the coordinate of `A` of its output are on the projector of one tag at the same labels (`hentio`). -/
theorem block_io_core (ls : List (LineLetter N)) {wo wi : List (Fin T.letters)}
    (hwo : wo = ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even])
    (hwi : wi = [ρ.letter .even])
    (Km : Matrix (WordIdx (pdim PΦ (someL σ')) wo) (WordIdx (pdim PΦ (someL σ')) wi) ℂ)
    (hmo : ls.length < wo.length) (hao : ActsT ρ wo[ls.length]) (hmi : 0 < wi.length) (hai : ActsT ρ wi[0])
    (hR : OpCommute (wordShift (ActsT ρ) CutRow wo ls.length hmo hao) (wordShift (ActsT ρ) CutRow wi 0 hmi hai) Km)
    (hC : OpCommute (wordShift (ActsT ρ) CutCol wo ls.length hmo hao) (wordShift (ActsT ρ) CutCol wi 0 hmi hai) Km)
    (hentio : ∀ o i, Km o i ≠ 0 → ∃ (v : Fin d) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))),
      GPt (ρ.letter .even) v t t ≠ 0 ∧ GPt (ρ.letter .even) v t' t' ≠ 0 ∧ (CoreT _ t).1 = (CoreT _ t').1 ∧
      tupStrands crd MFr MTup i = List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t, TA t j)) ∧
      tupStrands crd MFr MTup o = ls.flatMap (fun _ => [crd (1, 0), crd (1, 0)]) ++
        List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t', TA t' j)))
    (o : WordIdx (pdim PΦ (someL σ')) wo) (i : WordIdx (pdim PΦ (someL σ')) wi) (he : Km o i ≠ 0) :
    (tupStrands crd MFr MTup o).drop (2 * ls.length) = tupStrands crd MFr MTup i := by
  subst hwo hwi
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  have hlt : ∀ (ℓ : LineLetter N) (s : Fin (pdim PΦ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT PΦ (someL σ') (sOf ρ) MTup _ s j = if j.val = 0 then ((fun _ => ((0 : Fin n), (0 : Fin n))) ℓ).1
        else ((fun _ => ((0 : Fin n), (0 : Fin n))) ℓ).2 := fun ℓ s j => by
    rw [cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA ℓ s j]
    split <;> rfl
  obtain ⟨v, t, t', hP, hP', hl, hst, hst'⟩ := hentio o i he
  have hsO := tupStrands_lines_last ρ tagTr PΦ σ' GPt trXL crd (fun _ => ((0 : Fin n), (0 : Fin n))) TC hlt ls o
  rw [hst'] at hsO
  have hti := cutA_tup_inj ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA hinjA _ _
    (ofFn_crd_inj ρ crd (hst.symm.trans
      (tupStrands_single ρ PΦ σ' crd _ i)))
  have hto := cutA_tup_inj ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA hinjA _ _
    (ofFn_crd_inj ρ crd (List.append_cancel_left hsO))
  obtain ⟨hlast, -, hset⟩ := wordShift_lastIdx (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even)
    (ActsT ρ) CutRow hA ls hmo hao o
  obtain ⟨hlastC, -, -⟩ := wordShift_lastIdx (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even)
    (ActsT ρ) CutCol hA ls hmo hao o
  have hlR : (wordShift (ActsT ρ) CutRow _ ls.length hmo hao).live o = true := by
    rw [wordShift_lastIdx_live (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even) (ActsT ρ) CutRow hA ls hmo
      hao o]
    exact hliveA _
  have hlC : (wordShift (ActsT ρ) CutCol _ ls.length hmo hao).live o = true := by
    rw [wordShift_lastIdx_live (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter .even) (ActsT ρ) CutCol hA ls hmo
      hao o]
    exact hliveA _
  have hr := (hR.support he hlR).2
  have hc := (hC.support he hlC).2
  rw [hlast] at hr
  rw [hlastC] at hc
  have heq : lastIdx _ _ ls o = i.1 := by
    rw [← hto, ← hti]
    refine cutA_eq ρ P gg σ' fam rowI colI blkX multX hinjA _ _ hl.symm ?_ ?_ ?_
    · rw [(gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t').mp hP',
        (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t).mp hP]
    · rw [hto, hti]
      exact hr
    · rw [hto, hti]
      exact hc
  rw [tupStrands_lines_last ρ tagTr PΦ σ' GPt trXL crd (fun _ => ((0 : Fin n), (0 : Fin n))) TC hlt ls o,
    List.drop_left' (length_lineStrands crd (fun _ => ((0 : Fin n), (0 : Fin n))) ls), heq,
    tupStrands_single ρ PΦ σ' crd _ i]

variable (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (hL : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
    coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s = coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s')
  (hXr : ∀ b v i r s, letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
  (hXc : ∀ b v i r s, letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))
  (Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPgl : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgR : ∀ i r s x v, letterOps (ActsT ρ) CutRow i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutRow i r s x)
  (hPgC : ∀ i r s x v, letterOps (ActsT ρ) CutCol i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutCol i r s x)

set_option hygiene false in
local notation "WOB" w:max => ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))

set_option hygiene false in
local notation "WIB" w:max => ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))

set_option hygiene false in
local notation "FAB" w:max =>
  fun (z : List (Fin d)) (r : TagRefs) => Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), r)

open scoped Notation.PtL Notation.RowL Notation.ColL Notation.RowPt Notation.ColPt

include hexM hinjA hinjX hL hptXl hXr hPgl hPgR in
/-- **The units of the row slots of `A` commute with the block of a collected block at a list of tags** when its
coupon family carries the left units of its input to those of its output `A` (`hF`). -/
theorem couponBlk_opComm_row (w : W) (z : List (Fin d)) (l c : J₀)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WIB w) 0 a c) :
    OpCommute (wordShift (ActsT ρ) CutRow _ _ (block_hmo ρ w) (block_hao ρ w))
      (wordShift (ActsT ρ) CutRow _ 0 (block_hmi ρ w) (block_hai ρ w))
      (couponBlk ρ roleOf PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) z l c) := fun i r s => by
  rw [← posOp_single_op (ActsT ρ) CutRow i r s _ _ (block_hmo ρ w) (block_hao ρ w),
    ← posOp_single_op (ActsT ρ) CutRow i r s _ 0 (block_hmi ρ w) (block_hai ρ w)]
  refine coupon_comm ρ roleOf PΦ σ' GPt Pg Fam PtL hPgl (ρ.coupon (.block w)) z l c _ _ (RowL i r s) (RowL i r s)
    (RowPt i r s) (hPgR i r s) (RowPt i r s) (hPgR i r s) _ 0 ?_
  rw [shapeAt_cutRow ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL i r s _ _ (block_hmo ρ w)
      (block_hao ρ w),
    shapeAt_cutRow ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL i r s _ 0 (block_hmi ρ w)
      (block_hai ρ w)]
  exact hF z refs₀ l c i r s

include hexM hinjA hinjX hR hptXl hXc hPgl hPgC in
/-- **The units of the column slots of `A` commute with the block of a collected block at a list of tags** when its
coupon family carries the right units of its input to those of its output `A` (`hF`). -/
theorem couponBlk_opComm_col (w : W) (z : List (Fin d)) (l c : J₀)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WIB w) 0 a c) :
    OpCommute (wordShift (ActsT ρ) CutCol _ _ (block_hmo ρ w) (block_hao ρ w))
      (wordShift (ActsT ρ) CutCol _ 0 (block_hmi ρ w) (block_hai ρ w))
      (couponBlk ρ roleOf PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) z l c) := fun i r s => by
  rw [← posOp_single_op (ActsT ρ) CutCol i r s _ _ (block_hmo ρ w) (block_hao ρ w),
    ← posOp_single_op (ActsT ρ) CutCol i r s _ 0 (block_hmi ρ w) (block_hai ρ w)]
  refine coupon_comm ρ roleOf PΦ σ' GPt Pg Fam PtL hPgl (ρ.coupon (.block w)) z l c _ _ (ColL i r s) (ColL i r s)
    (ColPt i r s) (hPgC i r s) (ColPt i r s) (hPgC i r s) _ 0 ?_
  rw [shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r s _ _ (block_hmo ρ w)
      (block_hao ρ w),
    shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r s _ 0 (block_hmi ρ w)
      (block_hai ρ w)]
  exact hF z refs₀ l c i s r

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
    Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hcomm : ∀ (z : List (Fin d)) (w : W),
    FamComm ρ PΦ (someL σ') (ptAt PΦ (someL σ') Pg z) (Fam z) (.block w))
  (hPgA : ∀ v, Pg (ρ.letter .even) v = GPt (ρ.letter .even) v)

/-- The lines at the cut with matrix indices sit on the zero pair of indices. -/
theorem cutM_hlineTup (ℓ : LineLetter N) (s : Fin (pdim PΦ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
    (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ s j = if j.val = 0 then ((fun _ => ((0 : Fin n), (0 : Fin n))) ℓ).1
      else ((fun _ => ((0 : Fin n), (0 : Fin n))) ℓ).2 := by
  rw [cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA ℓ s j]
  split <;> rfl

include hexM hinjA hinjX H hptX hinj hFc hcomm hPgA in
/-- **A nonzero entry of the block of a collected block at a tag carries coordinates of `A` on the projector of the tag
at one pair of labels** on its input and after its lines on its output. -/
theorem couponBlk_entryM (w : W) (v : Fin d) (l c : J₀)
    (o : WordIdx (pdim PΦ (someL σ')) (WOB w)) (i : WordIdx (pdim PΦ (someL σ')) (WIB w))
    (hne : couponBlk ρ roleOf PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) [v] l c o i ≠ 0) :
    ∃ (v' : Fin d) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))),
      GPt (ρ.letter .even) v' t t ≠ 0 ∧ GPt (ρ.letter .even) v' t' t' ≠ 0 ∧ (CoreT _ t).1 = (CoreT _ t').1 ∧
      tupStrands crd MFr MTup i = List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t, TA t j)) ∧
      tupStrands crd MFr MTup o = (ρ.words w).flatMap (fun _ => [crd (1, 0), crd (1, 0)]) ++
        List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t', TA t' j)) := by
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  obtain ⟨s, s', q, -, -, -, hs, hsl, hst, hs', hsl', hst'⟩ :=
    block_entry ρ roleOf tagTr PΦ σ' GPt Pg Fam trXL crd (fun _ => ((0 : Fin n), (0 : Fin n))) hinj hFc hcomm TC
      (cutM_hlineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA) w [v] l c o i hne
  simp only [List.getD_cons_zero, hPgA] at hs hs'
  have hP := TC.diag_a hs
  have hP' := TC.diag_a hs'
  have st := TC.shift _ v s (isSortT_even ρ) hs
  have st' := TC.shift _ v s' (isSortT_even ρ) hs'
  rw [hsl] at st
  rw [hsl'] at st'
  have hm : lab q (ρ.words w).length = l := smul_left_cancel (tagTr v) (st'.symm.trans st)
  refine ⟨v, s, s', hP, hP', ?_, hst, hst'⟩
  show coordLabels PΦ (someL σ') _ s = coordLabels PΦ (someL σ') _ s'
  rw [hsl, hsl', hm]

include hexM hinjA hinjX hL hR hliveA H hptX hptXl hXr hXc hPgl hPgR hPgC hinj hFc hcomm hPgA in
/-- **The output `A` of a nonzero entry of the block of a collected block at a tag carries the strands of its input**
(Section 17), when its coupon family carries the left and
the right units of its input to those of its output `A` (`hFL`, `hFR`). -/
theorem couponBlk_ioM (w : W)
    (hFL : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WIB w) 0 a c)
    (hFR : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WIB w) 0 a c)
    (v : Fin d) (l c : J₀) (o : WordIdx (pdim PΦ (someL σ')) (WOB w)) (i : WordIdx (pdim PΦ (someL σ')) (WIB w))
    (hne : couponBlk ρ roleOf PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) [v] l c o i ≠ 0) :
    (tupStrands crd MFr MTup o).drop (2 * (ρ.words w).length) = tupStrands crd MFr MTup i :=
  block_io_core ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX liveI encA encE encX
    ιA ptX crd hexM hinjA hinjX hliveA H hptX (ρ.words w) (block_output ρ w) (block_input ρ w) _ (block_hmo ρ w)
    (block_hao ρ w) (block_hmi ρ w) (block_hai ρ w)
    (couponBlk_opComm_row ρ roleOf P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX ML Fam hL hptXl hXr
      Pg hPgl hPgR w [v] l c hFL)
    (couponBlk_opComm_col ρ roleOf P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX MR Fam hR hptXl hXc
      Pg hPgl hPgC w [v] l c hFR)
    (fun o i h => couponBlk_entryM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX H hptX Fam Pg hinj hFc hcomm hPgA w v l c o i h) o i hne

/-- **The first strand of `A` with the left label keeps a coordinate on the projector of a tag** at the cut. -/
theorem cutM_hAstr0 (v : Fin d) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (hP : GPt (ρ.letter .even) v t t ≠ 0)
    (_ : (coordLabels PΦ (someL σ') _ t).1 = (coordLabels PΦ (someL σ') _ t').1)
    (h : TA t ⟨0, by rw [sOf_even]; omega⟩ = TA t' ⟨0, by rw [sOf_even]; omega⟩) :
    GPt (ρ.letter .even) v t' t' ≠ 0 := by
  obtain ⟨-, hf, -⟩ := cutA_strand0 ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t t' _ rfl h
  exact (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t').mpr
    (hf ▸ (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX v t).mp hP)

set_option hygiene false in
local notation "PKM" => (TagKeyBlocksP ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam fun _ => ((0 : Fin n), (0 : Fin n)))

include hexM hinjA hinjX hliveA H hptX in
/-- **The strands of `A` admitted by the gate of a collected block are those of a coordinate of `A` on the projector of
the first tag**: the class readers of the tag accept on each strand the strand of a coordinate of the tag at the left
label, and the matrix indices of the two combine to one coordinate (`hexM`), when the Kronecker operator of the family
of the reader of `A` at a tag is the projector of the tag (`hRd`). -/
theorem blockGate_admM [Fintype G] (κ : Lp.K →+* ℂ) (par : Fin sd → ZMod 2)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron PΦ (someL σ') (ρ.letter .even)
      (readerFam PΦ (someL σ') (Fam z) (ρ.letter .even) t) = GPt (ρ.letter .even) (z.getD t 0))
    (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (ys xs : List (Fin sd))
    (hg : blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PKM MFr MTup) (keyPlainML κ crd par PKM MFr MTup)
      (keyCL crd PKM) w t refs l ys xs ≠ 0) :
    ∃ (v : Fin d) (t₀ : Fin (pdim PΦ (someL σ') (ρ.letter .even))), GPt (ρ.letter .even) v t₀ t₀ ≠ 0 ∧
      crdAt crd xs 0 = TA t₀ ⟨0, by rw [sOf_even]; omega⟩ ∧ crdAt crd xs 1 = TA t₀ ⟨1, by rw [sOf_even]; omega⟩ := by
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  unfold blockGate at hg
  obtain ⟨s₀, hP₀, hl₀, hz₀⟩ := rdDiag_grade_supp ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam trXL κ crd
    (fun _ => ((0 : Fin n), (0 : Fin n))) (trXv tagTr trXL) TC hRd ⟨0, by norm_num⟩ _ l _ h0
    (left_ne_zero_of_mul (right_ne_zero_of_mul hg))
  obtain ⟨s₁, hP₁, hl₁, hz₁⟩ := rdDiag_grade_supp ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam trXL κ crd
    (fun _ => ((0 : Fin n), (0 : Fin n))) (trXv tagTr trXL) TC hRd ⟨1, by norm_num⟩ _ l _ h1
    (right_ne_zero_of_mul (right_ne_zero_of_mul hg))
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hf₀ := (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX _ _).mp hP₀
  have hf₁ := (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX _ _).mp hP₁
  rcases hs : (totEquiv PΦ (someL σ') (ρ.letter .even)).symm s₀ with ⟨⟨a, b⟩, c⟩
  obtain rfl : s₀ = totEquiv PΦ (someL σ') _ ⟨(a, b), c⟩ := (Equiv.symm_apply_eq _).mp hs
  have hlc : liveI _ a b c = true := by
    have e := hliveA (totEquiv PΦ (someL σ') _ ⟨(a, b), c⟩)
    rwa [liveT_totEquiv] at e
  obtain ⟨c', -, hf, -, -, hr, hc⟩ := hexM _ hA a b c (RowT _ (totEquiv PΦ (someL σ') _ ⟨(a, b), c⟩)) (ColT _ s₁) hlc
  have hc0 := coreT_totEquiv P gg σ' fam blkX multX _ a b c
  have hc1 := coreT_totEquiv P gg σ' fam blkX multX _ a b c'
  have hfam : (CoreT _ (totEquiv PΦ (someL σ') _ ⟨(a, b), c'⟩)).2.1 =
      (CoreT _ (totEquiv PΦ (someL σ') _ ⟨(a, b), c⟩)).2.1 := by
    rw [hc0, hc1]
    exact hf
  have hlab : (CoreT _ s₁).1 = (CoreT _ (totEquiv PΦ (someL σ') _ ⟨(a, b), c⟩)).1 := hl₁.trans hl₀.symm
  refine ⟨_, totEquiv PΦ (someL σ') _ ⟨(a, b), c'⟩, (gaugePt_A_ne ρ P gg σ' fam tagIx blkX multX ptX _ _).mpr
    (hfam.trans hf₀), ?_, ?_⟩
  · unfold crdAt
    rw [hz₀, crdIdx_crd]
    exact (cutA_strand0_of ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ _ rfl
      (by rw [hc0, hc1]) hfam ((rowT_totEquiv P gg σ' rowI _ a b c').trans hr)).symm
  · unfold crdAt
    rw [hz₁, crdIdx_crd]
    have hb : (CoreT _ s₁).1.2 = b := congrArg Prod.snd (hlab.trans (by rw [hc0]))
    exact (cutA_strand1_of ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA _ _ _ one_ne_zero
      (by rw [hc1]; exact hb.symm) (hfam.trans (hf₀.trans hf₁.symm))
      ((colT_totEquiv P gg σ' colI _ a b c').trans hc)).symm

include hexM hinjA hinjX hL hptXl hXr hPgl hPgR in
/-- The units of the row slots of `A` commute with the union of the blocks of a collected block of a grade. -/
theorem tagBlockU_opComm_row (w : W) (l : J₀) (g : G)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WIB w) 0 a c) :
    OpCommute (wordShift (ActsT ρ) CutRow _ _ (block_hmo ρ w) (block_hao ρ w))
      (wordShift (ActsT ρ) CutRow _ 0 (block_hmi ρ w) (block_hai ρ w))
      (tagBlockU ρ roleOf tagTr PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) l g) := fun i r s => by
  unfold tagBlockU
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun v _ => couponBlk_opComm_row ρ roleOf P gg σ' fam tagIx rowI colI blkX multX liveI ptX
    hexM hinjA hinjX ML Fam hL hptXl hXr Pg hPgl hPgR w [v] l (g • l) hF i r s

include hexM hinjA hinjX hR hptXl hXc hPgl hPgC in
/-- The units of the column slots of `A` commute with the union of the blocks of a collected block of a grade. -/
theorem tagBlockU_opComm_col (w : W) (l : J₀) (g : G)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WIB w) 0 a c) :
    OpCommute (wordShift (ActsT ρ) CutCol _ _ (block_hmo ρ w) (block_hao ρ w))
      (wordShift (ActsT ρ) CutCol _ 0 (block_hmi ρ w) (block_hai ρ w))
      (tagBlockU ρ roleOf tagTr PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) l g) := fun i r s => by
  unfold tagBlockU
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun v _ => couponBlk_opComm_col ρ roleOf P gg σ' fam tagIx rowI colI blkX multX liveI ptX
    hexM hinjA hinjX MR Fam hR hptXl hXc Pg hPgl hPgC w [v] l (g • l) hF i r s

include hexM hinjA hinjX H hptX hinj hFc hcomm hPgA in
/-- The input of a nonzero entry of the union of the blocks of a collected block of a grade is a coordinate of `A` on
the projector of a tag. -/
theorem tagBlockU_entryM (w : W) (l : J₀) (g : G) (o : WordIdx (pdim PΦ (someL σ')) (WOB w))
    (i : WordIdx (pdim PΦ (someL σ')) (WIB w))
    (hne : tagBlockU ρ roleOf tagTr PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) l g o i ≠ 0) :
    ∃ (v : Fin d) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))), GPt (ρ.letter .even) v t t ≠ 0 ∧
      tupStrands crd MFr MTup i = List.ofFn (fun j => crd (grT PΦ (someL σ') (MFr).gr _ t, TA t j)) := by
  unfold tagBlockU at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨v, -, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨v', t, -, hP, -, -, hst, -⟩ := couponBlk_entryM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult
    tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX H hptX Fam Pg hinj hFc hcomm hPgA w
    v l (g • l) o i hne'
  exact ⟨v', t, hP, hst⟩

include hexM hinjA hinjX hL hR hliveA H hptX hptXl hXr hXc hPgl hPgR hPgC hinj hFc hcomm hPgA in
/-- The output `A` of a nonzero entry of the union of the blocks of a collected block of a grade carries the strands of
its input. -/
theorem tagBlockU_ioM (w : W)
    (hFL : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WIB w) 0 a c)
    (hFR : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WIB w) 0 a c)
    (l : J₀) (g : G) (o : WordIdx (pdim PΦ (someL σ')) (WOB w)) (i : WordIdx (pdim PΦ (someL σ')) (WIB w))
    (hne : tagBlockU ρ roleOf tagTr PΦ σ' GPt Pg Fam (ρ.coupon (.block w)) l g o i ≠ 0) :
    (tupStrands crd MFr MTup o).drop (2 * (ρ.words w).length) = tupStrands crd MFr MTup i := by
  unfold tagBlockU at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨v, -, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact couponBlk_ioM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX liveI
    encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX ML MR Fam hL hR hptXl hXr hXc Pg hPgl hPgR hPgC hinj hFc
    hcomm hPgA w hFL hFR v l (g • l) o i hne'

include hexM hinjA hinjX hL hR hliveA H hptX hptXl hXr hXc hPgl hPgR hPgC hinj hFc hcomm hPgA in
/-- **The union of the blocks of a collected block of a grade at the cut is keyed at its column letter on the strand
lists the gate admits** (Lemma 17.27), when its coupon family carries the left and the right units of its input to
those of its output `A` (`hFL`, `hFR`), the partner tags of `A` are injective (`hιA`) and the Kronecker operator of the
family of the reader of `A` at a tag is the projector of the tag (`hRd`). -/
theorem block_hkeyM [Fintype G] (κ : Lp.K →+* ℂ) (par : Fin sd → ZMod 2)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron PΦ (someL σ') (ρ.letter .even)
      (readerFam PΦ (someL σ') (Fam z) (ρ.letter .even) t) = GPt (ρ.letter .even) (z.getD t 0))
    (hιA : ∀ f f' : Gy (someL σ' (ρ.letter .even)), ιA _ f = ιA _ f' → f = f') (w : W)
    (hFL : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WIB w) 0 a c)
    (hFR : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WOB w) (ρ.words w).length a c * (FAB w) z r a c =
        (FAB w) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WIB w) 0 a c)
    {kt : ℕ} (refs : TagRefs) (t : Fin kt → Fin d) (l : J₀) :
    KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
      (fun o i => (PKM).block (ρ.coupon (.block w)) l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i)
      (fun ys xs => blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PKM MFr MTup)
        (keyPlainML κ crd par PKM MFr MTup) (keyCL crd PKM) w t refs l ys xs ≠ 0) :=
  block_keyedOn_core ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX liveI encA encE
    encX ιA ptX crd hexM hinjA hinjX hliveA H hptX (ρ.words w) (block_output ρ w) (block_input ρ w) _ (block_hmo ρ w)
    (block_hao ρ w) (block_hmi ρ w) (block_hai ρ w)
    (tagBlockU_opComm_row ρ roleOf tagTr P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX ML Fam hL
      hptXl hXr Pg hPgl hPgR w l _ hFL)
    (tagBlockU_opComm_col ρ roleOf tagTr P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX MR Fam hR
      hptXl hXc Pg hPgl hPgC w l _ hFR)
    (fun o i h => tagBlockU_ioM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      liveI encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX ML MR Fam hL hR hptXl hXr hXc Pg hPgl hPgR hPgC
      hinj hFc hcomm hPgA w hFL hFR l _ o i h)
    (fun o i h => tagBlockU_entryM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX H hptX Fam Pg hinj hFc hcomm hPgA w l _ o i h) hιA _
    (fun ys xs h => blockGate_admM ρ roleOf tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX Fam Pg κ par hRd w t refs l ys xs h)

end BlockCut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
