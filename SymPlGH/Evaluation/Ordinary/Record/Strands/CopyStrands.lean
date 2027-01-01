module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyFrames

/-!
# The frame relation of the copy of the strand data

See Lemma 17.27.

The copy coupon of the closed strand data is, at a configuration, the copy program at the transitions
of its tags with the matrices `fr copyR`, `fr copyC`, `fr copyU` (`copyAtom_kernel`). Its words are
`[A]` and `[A, A]`, letters of two strands. So the frame relation (E) of the copy atom in the graded
frames follows from the form of the copy block in matrix-unit coordinates (`copyE_strands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (tagTr : Fin D → G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The kernel of the copy coupon of the closed strand data** is the copy program at the transitions
of its configuration. -/
theorem copyAtom_kernel (hinj : ∀ k, roleOf (ρ.coupon k) = k) (τ : Config D)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
        (strandTabC crd (tagTrs tagTr) fr frR frSh plainM σc) (strandTabOfC crd (tagTrs tagTr) fr frR frSh plainM σc)
          par τ
        (Fin.castAdd T.letters (ρ.coupon .copy)) y x' =
      kern par (copyMoves crd (tagTr τ.1) (tagTr τ.2.1) (tagTr τ.2.2)
        (fr .copyR τ.1 τ.2.1 τ.2.2) (fr .copyC τ.1 τ.2.1 τ.2.2)
        (fr .copyU τ.1 τ.2.1 τ.2.2))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
  have e := matWithReaders_mapEntry (closeLetter (c := 1)) (closedKind (R := slotCount N T.letters T.signature.coupons)
      false false) (strandTab crd (tagTrs tagTr) fr frR frSh plainM) (strandTabOf crd (tagTrs tagTr) fr frR frSh plainM)
    (strandTabC crd (tagTrs tagTr) fr frR frSh plainM σc) (strandTabOfC crd (tagTrs tagTr) fr frR frSh plainM σc)
    (strandTabC_close crd (tagTrs tagTr) fr frR frSh plainM σc)
      (strandTabOfC_close crd (tagTrs tagTr) fr frR frSh plainM σc)
    (sOf ρ) (couponLS ρ roleOf) (readerLS ρ) par
  have e' := congrFun (congrFun (congrFun (congrFun e τ) (Fin.castAdd T.letters (ρ.coupon .copy))) y) x'
  refine e'.trans ?_
  unfold matWithReaders
  rw [progAt_withReaders_coupon, List.map_map]
  congr 1
  unfold couponLS
  rw [hinj]
  exact progMoves_copy crd (tagTrs tagTr) fr frR frSh plainM ρ.words (fun w => ρ.coupon (.block w)) τ

/-- The law of an atom keeps the end labels. -/
theorem fibreLaw_ends {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
    (zz : List (Fin D) × List (Fin D)) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (h : fibreLaw lineR tagTr ρ roleOf zz a p = some q) :
    q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) := by
  classical
  unfold fibreLaw at h
  split_ifs at h with he
  cases h
  exact ⟨he.choose_spec.1, he.choose_spec.2.1⟩

/-- The strand letter has two strands. -/
theorem sOf_even : sOf ρ (ρ.letter .even) = 2 := by rw [sOf_letter]; rfl

/-- The input of the copy coupon is the strand letter. -/
theorem copy_input (c : Fin T.signature.coupons) (hc : c = ρ.coupon .copy) :
    (withReaders T.signature).input (Fin.castAdd T.letters c) = [ρ.letter .even] := by
  subst hc; rw [withReaders_input_coupon, ρ.input_eq]; rfl

/-- The output of the copy coupon is two strand letters. -/
theorem copy_output (c : Fin T.signature.coupons) (hc : c = ρ.coupon .copy) :
    (withReaders T.signature).output (Fin.castAdd T.letters c) = [ρ.letter .even, ρ.letter .even] := by
  subst hc; rw [withReaders_output_coupon, ρ.output_eq]; rfl

/-- **The frame relation (E) of the copy atom of the strand data** (Lemma 17.27), in the
graded frames, for the law of the propagation: from the form of the copy block in matrix-unit
coordinates. -/
theorem copyE_strands (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
    {Lt : Type} {F : Alphabet Lt} {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
    (Ψ : ∀ (a : RefAtom (withReaders T.signature)) (b c : J₀),
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σL x)) l l' → G)
    (B : ∀ x (l l' : J₀), Matrix (Fin (sOf ρ x) → Fin n) (Φ.Idx (.letter (σL x)) l l') ℂ)
    (κ : Lp.K →+* ℂ) (zz : List (Fin D) × List (Fin D)) (refs : TagRefs)
    (hΔ : ∀ a c b i jj kk, copyLetterBlock Φ σL (ρ.letter .even) (ρ.letter .even) (ρ.letter .even)
      (copy_input ρ _ rfl) (copy_output ρ _ rfl) (Ψ (Fin.castAdd T.letters (ρ.coupon .copy), refs)) a c b (i, jj) kk ≠ 0 →
      gr (ρ.letter .even) a b i = tagTr (refConfig zz refs).2.1 ∧ gr (ρ.letter .even) b c jj = tagTr (refConfig zz refs).2.2)
    (hB2 : ∀ (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
      (kk : Φ.Idx (.letter (σL (ρ.letter .even))) (p 0) (p (Fin.last _))) ι₁ ι₂,
      (∑ q, if fibreLaw lineR tagTr ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon .copy), refs) p = some q then
        ∑ i, ∑ jj, B (ρ.letter .even) (p 0) (q 1) ι₁ i * B (ρ.letter .even) (q 1) (p (Fin.last _)) ι₂ jj *
          copyLetterBlock Φ σL (ρ.letter .even) (ρ.letter .even) (ρ.letter .even) (copy_input ρ _ rfl)
            (copy_output ρ _ rfl) (Ψ (Fin.castAdd T.letters (ρ.coupon .copy), refs)) (p 0) (p (Fin.last _)) (q 1)
            (i, jj) kk else 0) =
      if gr (ρ.letter .even) (p 0) (p (Fin.last _)) kk = tagTr (refConfig zz refs).1 then
        (copyIdxG (sOf_even ρ) (sOf_even ρ) (sOf_even ρ) (tagTr (refConfig zz refs).1) (tagTr (refConfig zz refs).2.1)
          (tagTr (refConfig zz refs).2.2)
          ((fr .copyR (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2).map κ)
          ((fr .copyC (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2).map κ)
          ((fr .copyU (refConfig zz refs).1 (refConfig zz refs).2.1 (refConfig zz refs).2.2).map κ) *
          B (ρ.letter .even) (p 0) (p (Fin.last _))) (ι₁, ι₂) kk else 0)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    (atomMat (sOf ρ) (matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
        (strandTabC crd (tagTrs tagTr) fr frR frSh plainM σc) (strandTabOfC crd (tagTrs tagTr) fr frR frSh plainM σc)
          par) zz
        (Fin.castAdd T.letters (ρ.coupon .copy), refs)).map κ *
        wordFrame (grFrame Φ σL crd (sOf ρ) gr B) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))) p =
      ∑ q, wordFrame (grFrame Φ σL crd (sOf ρ) gr B)
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))) q *
        configuredBlkΨ Φ σL (fibreLaw lineR tagTr ρ roleOf zz (J₀ := J₀)) Ψ
          (Fin.castAdd T.letters (ρ.coupon .copy), refs) p q := by
  classical
  set τ := refConfig zz refs
  let f : List (Fin sd) → List (Fin sd) → ℂ := fun y x' =>
    κ (kern par (copyMoves crd (tagTr τ.1) (tagTr τ.2.1) (tagTr τ.2.2)
      (fr .copyR τ.1 τ.2.1 τ.2.2) (fr .copyC τ.1 τ.2.1 τ.2.2)
      (fr .copyU τ.1 τ.2.1 τ.2.2)) y x')
  have hK : (atomMat (sOf ρ) (matWithReaders (sOf ρ) (couponLC ρ roleOf (D := D)) (readerLC ρ (D := D))
      (strandTabC crd (tagTrs tagTr) fr frR frSh plainM σc) (strandTabOfC crd (tagTrs tagTr) fr frR frSh plainM σc)
        par) zz
      (Fin.castAdd T.letters (ρ.coupon .copy), refs)).map κ =
      Matrix.of fun y x' => f (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
    ext y x'
    simp only [Matrix.map_apply, Matrix.of_apply, atomMat, f]
    rw [copyAtom_kernel ρ roleOf crd tagTr fr frR frSh plainM σc par hinj]
  rw [hK]
  exact copyE_one Φ σL crd (sOf ρ) gr B (ρ.letter .even) (ρ.letter .even) (ρ.letter .even)
    (sOf_even ρ) (sOf_even ρ) (sOf_even ρ) (copy_input ρ _ rfl) (copy_output ρ _ rfl)
    (tagTr τ.1) (tagTr τ.2.1) (tagTr τ.2.2) _ _ _ f
    (fun Y₁ Y₂ X => kern_copy_eq crd par κ (sOf_even ρ) (sOf_even ρ) (sOf_even ρ) _ _ _ _ _ _ Y₁ Y₂ X)
    (Ψ (Fin.castAdd T.letters (ρ.coupon .copy), refs))
    (fibreLaw lineR tagTr ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon .copy), refs))
    (fibreLaw_ends ρ roleOf lineR tagTr (J₀ := J₀) zz (Fin.castAdd T.letters (ρ.coupon .copy), refs)) hΔ hB2 p

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
