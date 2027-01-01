module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames

/-!
# Frames with reflections of the split, the cup, the cap and the edge on supports

See Lemma 17.27. The coupon of a role in the closed strand data is the program of the role at the transitions of its
configuration (`roleAtom_kernel`). For the split, the cup, the cap and the edge of an odd strand the words are those of
the role (`split_input`, …), the nonzero entries have the shapes of `OddShapes`, and so with the forms of the atoms
(their strand matrices read between the graded frames are the fibre blocks of their maps) and the conditions on index
tuples of the supports, the atoms have frames with reflections (`splitFramesOn`, `cupFramesOn`, `capFramesOn`,
`edgeFramesOn`, through `gradedAtomFramesOn`).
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

section Kernel

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The kernel of the coupon of a role in the closed strand data** is the program of the role at its
configuration. -/
theorem roleAtom_kernel (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (τ : Config D)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) :
    matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
        (strandTabC crd trs fr frR frSh plainM σc) (strandTabOfC crd trs fr frR frSh plainM σc)
          par τ
        (Fin.castAdd T.letters (ρ.coupon k)) y x' =
      kern par (progMoves crd trs fr frR frSh plainM (roleProg ρ.words (fun w => ρ.coupon (.block w)) k) τ)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
  have e := matWithReaders_mapEntry (closeLetter (c := 1)) (closedKind (R := slotCount N T.letters T.signature.coupons)
      false false) (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh plainM)
    (strandTabC crd trs fr frR frSh plainM σc) (strandTabOfC crd trs fr frR frSh plainM σc)
    (strandTabC_close crd trs fr frR frSh plainM σc)
      (strandTabOfC_close crd trs fr frR frSh plainM σc)
    (sOf ρ) (couponLS ρ roleOf) (readerLS ρ) par
  have e' := congrFun (congrFun (congrFun (congrFun e τ) (Fin.castAdd T.letters (ρ.coupon k))) y) x'
  refine e'.trans ?_
  unfold matWithReaders
  rw [progAt_withReaders_coupon, List.map_map]
  congr 1
  unfold couponLS
  rw [hinj]
  rfl

/-- The input of the split coupon is the odd letter of orientation `o`. -/
theorem split_input (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split o))) = [ρ.letter (.odd o)] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the split coupon is the odd letter of orientation `o` followed by the strand
    letter. -/
theorem split_output (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split o))) =
      [ρ.letter (.odd o), ρ.letter .even] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the cup coupon is the strand letter. -/
theorem cup_input (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup o))) = [ρ.letter .even] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the cup coupon is the odd letters of orientations `o` and `!o`. -/
theorem cup_output (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup o))) =
      [ρ.letter (.odd o), ρ.letter (.odd (!o))] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the cap coupon is the odd letters of orientations `o` and `!o`. -/
theorem cap_input (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap o))) =
      [ρ.letter (.odd o), ρ.letter (.odd (!o))] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the cap coupon is empty. -/
theorem cap_output (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap o))) = [] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- The input of the edge coupon is the odd letter of orientation `o`. -/
theorem edge_input (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge o))) = [ρ.letter (.odd o)] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the edge coupon is the odd letter of orientation `o`. -/
theorem edge_output (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge o))) = [ρ.letter (.odd o)] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- Each odd letter has four strands. -/
theorem sOf_odd (o : Bool) : sOf ρ (ρ.letter (.odd o)) = 4 := by rw [sOf_letter]; rfl

/-- Each line letter has two strands. -/
theorem sOf_ofLine (ℓ : LineLetter N) : sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)) = 2 := by rw [sOf_letter]; rfl

/-- The input of the exchange coupon is the line letter `ℓ` followed by the odd letter of
    orientation `o`. -/
theorem exch_input (ℓ : LineLetter N) (o : Bool) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o))) =
      [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (.odd o)] := by
  rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the exchange coupon is the odd letter of orientation `o` followed by the line
    letter `ℓ`. -/
theorem exch_output (ℓ : LineLetter N) (o : Bool) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o))) =
      [ρ.letter (.odd o), ρ.letter (CompiledLetter.ofLine ℓ)] := by
  rw [withReaders_output_coupon, ρ.output_eq]; rfl

end Kernel

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) (trs : SlotKey N → Config d → G × G × G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (fr : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin d → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (gr : ∀ y (l l' : J₀), Φ.Idx (.letter (someL σ' y)) l l' → G)
  (B : ∀ y (l l' : J₀), Matrix (Fin (sOf ρ y) → Fin n) (Φ.Idx (.letter (someL σ' y)) l l') ℂ)
  (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin n) → Prop)

/-- The program of a role at the configuration of a tuple of tags, its slots read at the transitions `trs`. -/
abbrev roleProgAt (k : CompiledRole N W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) : List (Move Lp.K sd) :=
  progMoves crd trs fr frR frSh plainM (roleProg ρ.words (fun w => ρ.coupon (.block w)) k)
    (refConfig (List.ofFn t, List.ofFn t) refs)

/-- The transition of the `i`-th tag of the configuration of a tuple of tags. -/
abbrev cfgTr {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) : G × G × G :=
  (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1, tagTr (refConfig (List.ofFn t, List.ofFn t) refs).2.1,
    tagTr (refConfig (List.ofFn t, List.ofFn t) refs).2.2)

/-- The tags of the configuration of a tuple of tags. -/
abbrev cfgTag {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) : Fin d × Fin d × Fin d :=
  ((refConfig (List.ofFn t, List.ofFn t) refs).1, (refConfig (List.ofFn t, List.ofFn t) refs).2.1,
    (refConfig (List.ofFn t, List.ofFn t) refs).2.2)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
