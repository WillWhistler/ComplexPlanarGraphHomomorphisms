module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SlotData

/-!
# The frames of the labelled fibre

Lemma 17.16 (the arrow normal forms),
Lemma 17.27.

**The fibre frames** (`FibreFrames`) of a family of blocks `Ψ` of the atoms at the tuples `zz` are:
* the grade of every fibre coordinate of a letter, carrying the left label to the right label on sort
  letters (the label action of Lemma 17.16, read isotypically: a coordinate of grade `g` at `(l, l')` has
  `g • l = l'`, with no freeness);
* the matrix-unit coordinates `B` of every letter fibre (Section 17);
* the complex slot data (`SlotDataC`): the slot matrices and the configuration-free blocks;
* the readers in Lemma 17.27 form: on a sort letter, the block of the reader at a tag preserves the
  grades and is, in matrix units, the tensor product of its slot matrices on the coordinates of the grade
  of the tag, zero on the others;
* the copy in Lemma 17.27 form: the block is cut to the grades of its output tags and is, in matrix units
  summed over the output paths related by the law, the matrix-unit copy of its slot matrices.

The frames of the slots are the graded frames `grFrame` of `gr` and `B`; the slot matrices over the record
field are `slots.frK f`. From the fibre frames the frame relation (E) holds at every reader atom of a sort
letter (`FibreFrames.readerE`) and at every copy atom (`FibreFrames.copy_e`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n : ℕ} {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {Lt : Type} {F : Alphabet Lt} {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (Ψ : ∀ (a : RefAtom (withReaders T.signature)) (b c : J₀),
    Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
  (zz : List (Fin D) × List (Fin D))

/-- The complex matrices of the reader of `x` at a configuration. -/
abbrev readerMatsC (Dc : SlotDataC G n N T.letters T.signature.coupons D) (x : Fin T.letters) (τ : Config D)
    (t : Fin (sOf ρ x)) : Matrix (Fin n) (Fin n) ℂ :=
  Dc.frRC (.reader x ⟨t.val % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 (tagTr τ.1)

/-- **The fibre frames** of the family of blocks `Ψ` at the tuples `zz`. -/
structure FibreFrames where
  /-- The grade of a fibre coordinate of a letter. -/
  gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σL x)) l l' → G
  /-- The matrix-unit coordinates of the letter fibres. -/
  B : ∀ x (l l' : J₀), Matrix (Fin (sOf ρ x) → Fin n) (Φ.Idx (.letter (σL x)) l l') ℂ
  /-- The complex slot data. -/
  slots : SlotDataC G n N T.letters T.signature.coupons D
  /-- On a sort letter, a coordinate of grade `g` at `(l, l')` has `g • l = l'`. -/
  hgr : ∀ x (l l' : J₀) (i : Φ.Idx (.letter (σL x)) l l'), IsSortT ρ x → gr x l l' i • l = l'
  /-- Every field line is a line of the fibre: one-dimensional over every right label Lemma 17.27. -/
  hline : ∀ ℓ : LineLetter N, line (σL (ρ.letter (CompiledLetter.ofLine ℓ)))
  /-- The readers preserve the grades. -/
  readerGrade : ∀ x (t : ℕ) (l l' : J₀) j i, IsSortT ρ x →
    letterBlock Φ σL x (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
      (Ψ (Fin.natAdd T.signature.coupons x, readerRefs t)) l l' j i ≠ 0 → gr x l l' j = gr x l l' i
  /-- The readers in matrix units (Lemma 17.27: the projectors `P_g, L_i, R_j`). -/
  readerForm : ∀ x (t : ℕ) (l l' : J₀) ι i, IsSortT ρ x →
    (B x l l' * letterBlock Φ σL x (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
      (Ψ (Fin.natAdd T.signature.coupons x, readerRefs t)) l l') ι i =
    if gr x l l' i = tagTr (refConfig zz (readerRefs t)).1 then
      (tensorIdx (readerMatsC ρ tagTr slots x (refConfig zz (readerRefs t))) * B x l l') ι i else 0
  /-- The copy is cut to the grades of its output tags. -/
  copyGrade : ∀ (refs : TagRefs) a c b i jj kk,
    copyLetterBlock Φ σL (ρ.letter .even) (ρ.letter .even) (ρ.letter .even) (copy_input ρ _ rfl) (copy_output ρ _ rfl)
      (Ψ (Fin.castAdd T.letters (ρ.coupon .copy), refs)) a c b (i, jj) kk ≠ 0 →
    gr (ρ.letter .even) a b i = tagTr (refConfig zz refs).2.1 ∧ gr (ρ.letter .even) b c jj = tagTr (refConfig zz refs).2.2
  /-- The copy in matrix units (Lemma 17.27). -/
  copyForm : ∀ (refs : TagRefs) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
      (kk : Φ.Idx (.letter (σL (ρ.letter .even))) (p 0) (p (Fin.last _))) ι₁ ι₂,
    (∑ q, if fibreLaw lineR tagTr ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon .copy), refs) p = some q then
      ∑ i, ∑ jj, B (ρ.letter .even) (p 0) (q 1) ι₁ i * B (ρ.letter .even) (q 1) (p (Fin.last _)) ι₂ jj *
        copyLetterBlock Φ σL (ρ.letter .even) (ρ.letter .even) (ρ.letter .even) (copy_input ρ _ rfl)
          (copy_output ρ _ rfl) (Ψ (Fin.castAdd T.letters (ρ.coupon .copy), refs)) (p 0) (p (Fin.last _)) (q 1)
          (i, jj) kk else 0) =
    if gr (ρ.letter .even) (p 0) (p (Fin.last _)) kk = tagTr (refConfig zz refs).1 then
      (copyIdxG (sOf_even ρ) (sOf_even ρ) (sOf_even ρ) (tagTr (refConfig zz refs).1) (tagTr (refConfig zz refs).2.1)
        (tagTr (refConfig zz refs).2.2)
        (slots.frC .copyR (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2)
        (slots.frC .copyC (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2)
        (slots.frC .copyU (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2) *
        B (ρ.letter .even) (p 0) (p (Fin.last _))) (ι₁, ι₂) kk else 0

namespace FibreFrames

variable {ρ roleOf lineR tagTr Φ σL Ψ zz}
variable (FF : FibreFrames ρ roleOf lineR tagTr Φ σL Ψ zz)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (κ : Lp.K →+* ℂ) (f : ℂ → Lp.K) (hf : ∀ z ∈ FF.slots.entries, κ (f z) = z)

/-- The frames of the letters: the graded frames of the fibre frames. -/
abbrev frames : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ σL x)) ℂ :=
  grFrame Φ σL crd (sOf ρ) FF.gr FF.B

include hf in
/-- **The frame relation (E) at every copy atom**, from the fibre frames. -/
theorem copy_e (hinj : ∀ k, roleOf (ρ.coupon k) = k) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    (atomMat (sOf ρ) (matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
        (strandTabC crd (tagTrs tagTr) (FF.slots.frK f) (FF.slots.frRK f) frSh plainM σc)
        (strandTabOfC crd (tagTrs tagTr) (FF.slots.frK f) (FF.slots.frRK f) frSh plainM σc) par) zz
        (Fin.castAdd T.letters (ρ.coupon .copy), refs)).map κ *
        wordFrame (FF.frames crd) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))) p =
      ∑ q, wordFrame (FF.frames crd) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))) q *
        configuredBlkΨ Φ σL (fibreLaw lineR tagTr ρ roleOf zz (J₀ := J₀)) Ψ
          (Fin.castAdd T.letters (ρ.coupon .copy), refs) p q := by
  refine copyE_strands ρ roleOf lineR crd tagTr (FF.slots.frK f) (FF.slots.frRK
      f) frSh plainM σc par hinj Φ σL Ψ FF.gr FF.B κ zz refs
    (FF.copyGrade refs) ?_ p
  intro p' kk ι₁ ι₂
  rw [FF.copyForm refs p' kk ι₁ ι₂, FF.slots.frK_map κ f hf, FF.slots.frK_map κ f hf, FF.slots.frK_map κ f hf]

end FibreFrames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
