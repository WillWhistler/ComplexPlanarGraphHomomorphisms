module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTrack

/-!
# Labelled frames of the plain roles read at their tags

See Lemma 17.27. The strand matrix of a role atom read at its
tags, at a label, is the kernel of the program of the role at its faces, every letter with the slot matrices at the
label of its face (`atomMatAtP_role`). As for the guarded roles (`LabelledRoles`), labelled frames with reflections of
a plain role follow from the reading of its labelled strand matrix and from two conditions on index tuples at the pairs
of label paths allowed by the law (`roleOutP_two`, `roleKillP_two`, `compiledFramesLP`). The reader letters in front
of the program put every input strand at the transition of its reader and the marks of the lines keep the lines at
their transitions (`swapProgram_track`), so these conditions are about index tuples only: a line swap (`swapFramesL`), its
second line read after the first, each line marked at the face of the output.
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


section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- The program of a role read at its tags, at the configuration of a tuple of tags, every letter with the slot
matrices at the label of its face. -/
abbrev roleProgAtP (k : CompiledRole N W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) : List (Move Lp.K sd) :=
  progMovesT tagTr lineR trXL crd frL frRL frSh plainML (roleProgT ρ.letter ρ.words (fun w => ρ.coupon (.block w)) k)
    (refConfig (List.ofFn t, List.ofFn t) refs) l

/-- The strand matrix of a role atom read at its tags, at a label, is the kernel of the program of the role read at
its tags, every letter with the slot matrices at the label of its face. -/
theorem atomMatAtP_role (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l (Fin.castAdd T.letters (ρ.coupon k),
        refs) y x =
      kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) :=
  roleAtom_kernelP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj k t refs l y x

/-- A nonzero kernel of a plain role atom has labels satisfying the law. -/
theorem kern_ne_of_atomMatAtP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    {y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))}
    {x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))}
    (h : (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y x ≠ 0) :
    κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)) ≠ 0 := by
  rwa [Matrix.map_apply, atomMatAtP_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj k t refs l y
      x] at h

/-- **The labelled strand matrix vanishes at every input tuple outside the supports along its input path** when the
strand matrix at the label of the left face does so at the pairs of label paths allowed by the law. -/
theorem compiledMLP_kill {kt : ℕ} (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin n) → Prop)
    (a : RefAtom (withReaders T.signature))
    (hkill : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) sp) _ p c)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)) (y c)
    (h : (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) sp) _ p c := by
  classical
  by_cases hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q
  · rw [compiledMLP_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl] at h
    exact hkill t p q hl y c h
  · rw [compiledMLP_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl] at h
    exact absurd (by rw [Matrix.map_apply, Matrix.zero_apply, map_zero]) h

/-- **Labelled frames with reflections of one atom read at its tags** in graded frames on supports: the reading of
its labelled strand matrix at every pair of label paths with common end labels, and, at the pairs allowed by the law,
the output tuple of every nonzero entry of its strand matrix at the label of the left face supported along the output
path and its input tuple along the input path. -/
def compiledFramesLP {kt : ℕ} (a : RefAtom (withReaders T.signature)) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (hidx : ∀ i, idx a i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      (wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).output a.1) q)ᴴ *
        (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ *
          wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).input a.1) p =
        fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
    (hout : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y)
    (hkill : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ {a} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) :=
  gradedAtomFramesOnL Fr hσ legs idx (fun b hb i => by obtain rfl := Set.mem_singleton_iff.1 hb; exact hidx i)
    Ψ Gm hG hdec
    (fun t b hb p q h => by obtain rfl := Set.mem_singleton_iff.1 hb; exact hform t p q h)
    (fun t b hb p q _ y c hne _ => by
      classical
      obtain rfl := Set.mem_singleton_iff.1 hb
      by_cases hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) b p = some q
      · rw [compiledMLP_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t b hl] at hne
        exact hout t p q hl y c hne
      · rw [compiledMLP_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t b hl] at hne
        exact absurd (map_zero κ) hne)
    (fun t b hb p q _ y c hne _ => by
      obtain rfl := Set.mem_singleton_iff.1 hb
      exact compiledMLP_kill ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par Fr.sp b hkill t p q y c hne)

/-- **The reading of the labelled strand matrix of an atom read at its tags** between the graded frames. -/
abbrev LFormP (a : RefAtom (withReaders T.signature)) {kt : ℕ} (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ) : Prop :=
  ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
    (wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).output a.1) q)ᴴ *
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ *
        wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).input a.1) p =
      fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q

/-- **The output condition of a role atom read at its tags with a two-letter output word.** -/
abbrev LOutTwoP (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (a b : Fin T.letters) (g₁ g₂ : (Fin kt → Fin d) → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q →
    ∀ (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs (p 0))
        (digits (sOf ρ) a (trCoord crd (g₁ t) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t) ι₂)) xs) ≠ 0 →
      Fr.sp a (lab q 0) (lab q 1) (g₁ t) ι₁ ∧ Fr.sp b (lab q 1) (lab q 2) (g₂ t) ι₂

/-- **The input condition of a role atom read at its tags with a two-letter input word.** -/
abbrev LKillTwoP (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (a b : Fin T.letters) (ga gb : (Fin kt → Fin d) → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q →
    ∀ (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs (p 0))
        ys (digits (sOf ρ) a (trCoord crd (ga t) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t) ιb))) ≠ 0 →
      Fr.sp a (lab p 0) (lab p 1) (ga t) ιa ∧ Fr.sp b (lab p 1) (lab p 2) (gb t) ιb

/-- **The output of a role atom read at its tags with a two-letter output word is supported along the output path.** -/
theorem roleOutP_two (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (a b : Fin T.letters)
    (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [a, b])
    (g₁ g₂ : (Fin kt → Fin d) → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l) ys xs) ≠ 0 →
      xs.length = strandLen (sOf ρ) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) →
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = sOf ρ a ∧ (∀ z ∈ yA, ∃ j, z = crd (g₁ t, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (g₂ t, j))
    (hout : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q →
      ∀ (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n) (xs : List (Fin sd)),
        κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs (p 0))
          (digits (sOf ρ) a (trCoord crd (g₁ t) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t) ι₂)) xs) ≠ 0 →
        Fr.sp a (lab q 0) (lab q 1) (g₁ t) ι₁ ∧ Fr.sp b (lab q 1) (lab q 2) (g₂ t) ι₂)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y := by
  have hk' := kern_ne_of_atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ :=
      κ) hinj k t refs (p 0) hne
  have hys := hsh t (p 0) _ _ hk' (length_toListS _ _ _)
  have ho := hout t p q hl
  clear hne hl
  revert q y ho hk' hys
  rw [hw]
  intro q y hk' hys ho
  obtain ⟨yA, yB, hyAB, hlA, hA, hB⟩ := hys
  obtain ⟨hda, hdb⟩ := digits_two_of crd (sOf ρ) y hyAB hlA hA hB
  refine suppW_two_of crd (sOf ρ) Fr.sp _ _ _ _ q y hda hdb fun ι₁ ι₂ h₁ h₂ => ?_
  have := ho ι₁ ι₂ (toListS (sOf ρ) _ c) (by rw [h₁, h₂, ← toListS_two]; exact hk')
  simpa [lab] using this

/-- **The input of a role atom read at its tags with a two-letter input word is supported along the input path.** -/
theorem roleKillP_two (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (a b : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a, b])
    (ga gb : (Fin kt → Fin d) → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l) ys xs) ≠ 0 →
      xs.length = sOf ρ a + sOf ρ b →
      ∃ xA xB, xs = xA ++ xB ∧ xA.length = sOf ρ a ∧ (∀ z ∈ xA, ∃ j, z = crd (ga t, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd (gb t, j))
    (hkill : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q →
      ∀ (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n) (ys : List (Fin sd)),
        κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs (p 0))
          ys (digits (sOf ρ) a (trCoord crd (ga t) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t) ιb))) ≠ 0 →
        Fr.sp a (lab p 0) (lab p 1) (ga t) ιa ∧ Fr.sp b (lab p 1) (lab p 2) (gb t) ιb)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c := by
  have hk' := kern_ne_of_atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ :=
      κ) hinj k t refs (p 0) hne
  have hki := hkill t p q hl
  have hsh' := hsh t (p 0)
  clear hne hl
  revert p c hki hk' hsh'
  rw [hw]
  intro p c hk' hki hsh'
  obtain ⟨xA, xB, hxs, hl', hA, hB'⟩ := hsh' _ _ hk' (by rw [length_toListS]; simp [strandLen])
  obtain ⟨hda, hdb⟩ := digits_two_of crd (sOf ρ) c hxs hl' hA hB'
  refine suppW_two_of crd (sOf ρ) Fr.sp _ _ _ _ p c hda hdb fun ιa ιb ha hb => ?_
  have := hki ιa ιb (toListS (sOf ρ) _ y) (by rw [ha, hb, ← toListS_two]; exact hk')
  simpa [lab] using this

/-! ### The line swap -/

/-- The letters of the labelled program of a swap. -/
theorem swap_letters (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l =
      (readerTMoves 0 (fun j => readerL crd fun h => frRL (.reader (ρ.letter (CompiledLetter.ofLine ℓ))
          ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) (cfgTag t refs).1 h l) (1 : G) 2 ++
        readerTMoves 2 (fun j => readerL crd fun h => frRL (.reader (ρ.letter (CompiledLetter.ofLine ℓ'))
          ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) (cfgTag t refs).1 h (lineR ℓ l)) (1 : G) 2).map TMove.toMove ++
      swapMoves (G := G) (plainML (.swap ℓ ℓ') l) ++
      (readerTMoves 0 (fun j => readerL crd fun h => frRL (.reader (ρ.letter (CompiledLetter.ofLine ℓ'))
          ⟨(j + 2) % 4, Nat.mod_lt _ (by norm_num)⟩) (cfgTag t refs).1 h l) (1 : G) 2 ++
        readerTMoves 2 (fun j => readerL crd fun h => frRL (.reader (ρ.letter (CompiledLetter.ofLine ℓ))
          ⟨(j + 2) % 4, Nat.mod_lt _ (by norm_num)⟩) (cfgTag t refs).1 h (lineR ℓ' l)) (1 : G) 2).map
        TMove.toMove := by
  simp only [roleProgAtP, roleProgT, progMovesT_append, progMovesT_at, faceLabel_nil, faceLabel_line]
  rw [progMoves_strandReaders, progMoves_strandReaders, progMoves_swap, progMoves_lineMarks, progMoves_lineMarks]
  simp [readerTMoves, TMove.toMove, List.map_map, Function.comp_def]

/-- **Labelled frames with reflections of a line swap read at its tags** (Lemma 17.27): the reading of its labelled
strand matrix; the reader letters of each line at every label supported at its transition; the letter of the swap
keeping the transitions of its strands; and at the pairs of label paths allowed by the law the nonzero entries of its
program at the label of the left face with the index tuples of the lines in the supports at the labels of the paths. -/
def swapFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (kt := kt) Fr legs idx Ψ)
    (hRl : ∀ (m : LineLetter N) (l : J₀) j v h, h ≠ 1 →
      frRL (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v h l = 0)
    (hS : ∀ l : J₀, KeepLetter crd (plainML (.swap ℓ ℓ') l))
    (hout : LOutTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ')) (ρ.letter (CompiledLetter.ofLine ℓ)) (fun _ => 1) (fun _ => 1))
    (hkill : LKillTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (CompiledLetter.ofLine ℓ')) (fun _ => 1) (fun _ => 1)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs)} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have htrack : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l) ys xs) ≠ 0 →
      xs.length = 4 →
      trList crd xs = [some 1, some 1, some 1, some 1] ∧
      trList crd ys = [some 1, some 1, some 1, some 1] := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l)
        ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    rw [swap_letters ρ tagTr lineR trXL crd frL frRL frSh plainML] at hk
    refine swapProgram_track crd par _ _ _ _ (1 : G) (1 : G) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) _ (hS l)
      xs ys hx hk
    · rw [readerL_eq_moveL crd _ 1 fun h hh => hRl ℓ l _ _ h hh]
      exact trLetter_gradedL_moveL crd _ _ _
    · rw [readerL_eq_moveL crd _ 1 fun h hh => hRl ℓ' (lineR ℓ l) _ _ h hh]
      exact trLetter_gradedL_moveL crd _ _ _
    · rw [readerL_eq_moveL crd _ 1 fun h hh => hRl ℓ (lineR ℓ' l) _ _ h hh]
      exact trLetter_gradedL_moveL crd _ _ _
    · rw [readerL_eq_moveL crd _ 1 fun h hh => hRl ℓ' l _ _ h hh]
      exact trLetter_gradedL_moveL crd _ _ _
  have hlen : ∀ xs : List (Fin sd),
      xs.length = strandLen (sOf ρ) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))) →
      xs.length = 4 := by
    intro xs hx; rw [hx, swap_input ρ ℓ ℓ']; simp [strandLen, sOf_ofLine]
  exact compiledFramesLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOutP_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.swap ℓ ℓ') refs Fr _ _
      (swap_output ρ ℓ ℓ') (fun _ => 1) (fun _ => 1)
      (fun t l ys xs hne hx => by
        have h := (htrack t l ys xs hne (hlen xs hx)).2
        refine ⟨ys.take 2, ys.drop 2, (List.take_append_drop _ _).symm, ?_, ?_, ?_⟩
        · have : ys.length = 4 := by simpa [trList] using congrArg List.length h
          simp [this, sOf_ofLine]
        · refine forall_crd_of_trList crd fun t' ht' => ?_
          rw [trList, List.map_take, ← trList, h] at ht'
          simp only [List.take, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
          exact ht'
        · refine forall_crd_of_trList crd fun t' ht' => ?_
          rw [trList, List.map_drop, ← trList, h] at ht'
          simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
          exact ht') hout)
    (roleKillP_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.swap ℓ ℓ') refs Fr _ _
      (swap_input ρ ℓ ℓ') (fun _ => 1) (fun _ => 1)
      (fun t l ys xs hne hx => by
        have hx4 : xs.length = 4 := by rw [hx, sOf_ofLine, sOf_ofLine]
        have h := (htrack t l ys xs hne hx4).1
        refine ⟨xs.take 2, xs.drop 2, (List.take_append_drop _ _).symm, ?_, ?_, ?_⟩
        · simp [hx4, sOf_ofLine]
        · refine forall_crd_of_trList crd fun t' ht' => ?_
          rw [trList, List.map_take, ← trList, h] at ht'
          simp only [List.take, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
          exact ht'
        · refine forall_crd_of_trList crd fun t' ht' => ?_
          rw [trList, List.map_drop, ← trList, h] at ht'
          simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
          exact ht') hkill)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
