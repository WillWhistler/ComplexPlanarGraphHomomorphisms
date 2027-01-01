module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldFrames

/-!
# Labelled frames of the field roles

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique **at that pair of labels**; a line endpoint on `X` satisfies `za = α(a)z`, at a line
endpoint the two slots are connected by the endpoint matrix, and the tables may depend on the specified labels and
tags (Lemmas 17.19, 17.20 and 17.27). An atom of a
role reads its tags and the label of its left face. Its strand matrix at a label is the program of the role at the
transitions of its ports at the label (an `A` and a line at the transitions of their tags, an `X` at the transition
of its frame, `xTrs`) with the slot matrices of the label (`roleAtom_kernel`), whose nonzero entries have every
letter at its transition (`LineShapes`). So the supports of the labelled strand matrix at a pair of label paths
allowed by the law follow from two conditions on index tuples at the labels of the paths: every nonzero entry has its
output index tuples in the supports along the output path, and its input index tuples in the supports along the input
path (`suppW_one_of`, `suppW_two_of`), and labelled frames with reflections follow from the reading
(`evenFieldFramesL`, `oddFieldFramesL`, `oddLeafFramesL`, and `exchFramesL` for a line exchange, whose `X` is read on
both sides).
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

section Supports

variable {n k sd : ℕ} [NeZero sd] {G : Type} [_root_.Group G] [DecidableEq G] (crd : G × Fin k ↪ Fin sd)
  (s : Fin n → ℕ)
  {J₀ : Type} (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop)

/-- **A coordinate of a one-letter word at a transition is supported along a path** when its index tuple is in the
support at the labels of the path. -/
theorem suppW_one_of (a : Fin n) (g : G) (q : Path J₀ [a]) (y : WordIdx (strandDim (d := sd) s) [a])
    (hdig : ∀ z ∈ digits s a y.1, ∃ j, z = crd (g, j))
    (hsp : ∀ ι, trCoord crd g ι = y.1 → sp a (q 0) (q (Fin.succ 0)) g ι) :
    suppW (grSuppOn crd s sp) [a] q y := by
  obtain ⟨ι, hι⟩ := trCoord_of_digits crd s a g y.1 hdig
  exact ⟨⟨g, ι, hsp ι hι, hι⟩, trivial⟩

/-- **A coordinate tuple of a two-letter word at transitions is supported along a path** when its index tuples are
in the supports at the labels of the path. -/
theorem suppW_two_of (a b : Fin n) (ga gb : G) (q : Path J₀ [a, b]) (y : WordIdx (strandDim (d := sd) s) [a, b])
    (hda : ∀ z ∈ digits s a y.1, ∃ j, z = crd (ga, j)) (hdb : ∀ z ∈ digits s b y.2.1, ∃ j, z = crd (gb, j))
    (hsp : ∀ ιa ιb, trCoord crd ga ιa = y.1 → trCoord crd gb ιb = y.2.1 →
      sp a (q 0) (q (Fin.succ 0)) ga ιa ∧ sp b (q (Fin.succ 0)) (q (Fin.succ (Fin.succ 0))) gb ιb) :
    suppW (grSuppOn crd s sp) [a, b] q y := by
  obtain ⟨ιa, ha⟩ := trCoord_of_digits crd s a ga y.1 hda
  obtain ⟨ιb, hb⟩ := trCoord_of_digits crd s b gb y.2.1 hdb
  obtain ⟨h₁, h₂⟩ := hsp ιa ιb ha hb
  exact ⟨⟨ga, ιa, h₁, ha⟩, ⟨gb, ιb, h₂, hb⟩, trivial⟩

/-- The digits of the two letters of a split list, from a decomposition of the list. -/
theorem digits_two_of {a b : Fin n} {g₁ g₂ : G} (y : WordIdx (strandDim (d := sd) s) [a, b]) {yA yB : List (Fin sd)}
    (hy : toListS s [a, b] y = yA ++ yB) (hl : yA.length = s a) (hA : ∀ z ∈ yA, ∃ j, z = crd (g₁, j))
    (hB : ∀ z ∈ yB, ∃ j, z = crd (g₂, j)) :
    (∀ z ∈ digits s a y.1, ∃ j, z = crd (g₁, j)) ∧ ∀ z ∈ digits s b y.2.1, ∃ j, z = crd (g₂, j) := by
  rw [toListS_two] at hy
  obtain ⟨e₁, e₂⟩ := List.append_inj hy ((length_digits s a _).trans hl.symm)
  exact ⟨e₁ ▸ hA, e₂ ▸ hB⟩

end Supports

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

/-- The strand matrix of a role atom at a label is the kernel of the program of the role at that label. -/
theorem atomMatAt_role (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon k), refs) y x =
      kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML
          l) k t
        refs) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) :=
  roleAtom_kernel ρ roleOf crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML
      l) σc par
    hinj k (refConfig (List.ofFn t, List.ofFn t) refs) y x

/-- A nonzero kernel of a role atom has labels satisfying the law. -/
theorem kern_ne_of_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    {y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))}
    {x : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))}
    (h : (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y x ≠ 0) :
    kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML
        l) k t refs)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) ≠ 0 := by
  intro h0
  apply h
  rw [Matrix.map_apply, atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj k t refs l y x,
    h0, map_zero]

/-! ### The supports of a role atom from conditions on index tuples, by the shapes of its words -/

/-- **The output of a role atom with a one-letter output word is supported along the output path** when every
nonzero entry of its program at the label of the left face has its output at one transition, with index tuple in the
support at the labels of the output path. -/
theorem roleOut_one (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (c' : Fin T.letters)
    (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [c'])
    (g' : (Fin kt → Fin d) → J₀ → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys xs) ≠ 0 →
      xs.length = strandLen (sOf ρ) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) →
      ∀ z ∈ ys, ∃ j, z = crd (g' t l, j))
    (hout : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
        some q →
      ∀ (ι' : Fin (sOf ρ c') → Fin n) (xs : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) k t refs) (digits (sOf ρ) c' (trCoord crd (g' t (p 0)) ι')) xs) ≠ 0 →
        Fr.sp c' (lab q 0) (lab q 1) (g' t (p 0)) ι')
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y := by
  have hk := kern_ne_of_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj k t refs
    (p 0) hne
  have hk' : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt
      frSh (p 0))
      (plainAt plainML (p 0)) k t refs)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 := by
    intro h0; exact hk (κ.injective (by rw [h0, map_zero]))
  have hys := hsh t (p 0) _ _ hk' (length_toListS _ _ _)
  have ho := hout t p q hl
  clear hne hk hl
  revert q y ho hk' hys
  rw [hw]
  intro q y hk' hys ho
  rw [toListS_one] at hys
  refine suppW_one_of crd (sOf ρ) Fr.sp _ _ q y hys fun ι' hι' => ?_
  have := ho ι' (toListS (sOf ρ) _ c) (by rw [hι', ← toListS_one]; exact hk')
  simpa [lab] using this

/-- **The output of a role atom with a two-letter output word is supported along the output path** when every
nonzero entry of its program at the label of the left face has its two output letters at two transitions, with index
tuples in the supports at the labels of the output path. -/
theorem roleOut_two (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (a b : Fin T.letters)
    (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [a, b])
    (g₁ g₂ : (Fin kt → Fin d) → J₀ → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys xs) ≠ 0 →
      xs.length = strandLen (sOf ρ) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) →
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = sOf ρ a ∧ (∀ z ∈ yA, ∃ j, z = crd (g₁ t l, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (g₂ t l, j))
    (hout : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
        some q →
      ∀ (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n) (xs : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) k t refs) (digits (sOf ρ) a (trCoord crd (g₁ t (p 0)) ι₁) ++ digits (sOf ρ) b
          (trCoord crd (g₂ t (p 0)) ι₂)) xs) ≠ 0 →
        Fr.sp a (lab q 0) (lab q 1) (g₁ t (p 0)) ι₁ ∧ Fr.sp b (lab q 1) (lab q 2) (g₂ t (p 0)) ι₂)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y := by
  have hk := kern_ne_of_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj k t refs
    (p 0) hne
  have hk' : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt
      frSh (p 0))
      (plainAt plainML (p 0)) k t refs)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 := by
    intro h0; exact hk (κ.injective (by rw [h0, map_zero]))
  have hys := hsh t (p 0) _ _ hk' (length_toListS _ _ _)
  have ho := hout t p q hl
  clear hne hk hl
  revert q y ho hk' hys
  rw [hw]
  intro q y hk' hys ho
  obtain ⟨yA, yB, hyAB, hlA, hA, hB⟩ := hys
  obtain ⟨hda, hdb⟩ := digits_two_of crd (sOf ρ) y hyAB hlA hA hB
  refine suppW_two_of crd (sOf ρ) Fr.sp _ _ _ _ q y hda hdb fun ι₁ ι₂ h₁ h₂ => ?_
  have := ho ι₁ ι₂ (toListS (sOf ρ) _ c) (by rw [h₁, h₂, ← toListS_two]; exact hk')
  simpa [lab] using this

/-- **The input of a role atom with a one-letter input word is supported along the input path** when every nonzero
entry of its program at the label of the left face has its input at one transition, with index tuple in the support
at the labels of the input path. -/
theorem roleKill_one (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (a : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a])
    (g : (Fin kt → Fin d) → J₀ → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys xs) ≠ 0 →
      xs.length = sOf ρ a → ∀ z ∈ xs, ∃ j, z = crd (g t l, j))
    (hkill : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
        some q →
      ∀ (ι : Fin (sOf ρ a) → Fin n) (ys : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) k t refs) ys (digits (sOf ρ) a (trCoord crd (g t (p 0)) ι))) ≠ 0 →
        Fr.sp a (lab p 0) (lab p 1) (g t (p 0)) ι)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c := by
  have hk := kern_ne_of_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj k t refs
    (p 0) hne
  have hk' : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt
      frSh (p 0))
      (plainAt plainML (p 0)) k t refs)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 := by
    intro h0; exact hk (κ.injective (by rw [h0, map_zero]))
  have hki := hkill t p q hl
  have hsh' := hsh t (p 0)
  clear hne hk hl
  revert p c hki hk' hsh'
  rw [hw]
  intro p c hk' hki hsh'
  have hxs := hsh' _ _ hk' (by rw [length_toListS]; simp [strandLen])
  rw [toListS_one] at hxs
  refine suppW_one_of crd (sOf ρ) Fr.sp _ _ p c hxs fun ι hι => ?_
  have := hki ι (toListS (sOf ρ) _ y) (by rw [hι, ← toListS_one]; exact hk')
  simpa [lab] using this

/-- **The input of a role atom with a two-letter input word is supported along the input path** when every nonzero
entry of its program at the label of the left face has its two input letters at two transitions, with index tuples in
the supports at the labels of the input path. -/
theorem roleKill_two (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (a b : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a, b])
    (ga gb : (Fin kt → Fin d) → J₀ → G)
    (hsh : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l) k t
        refs) ys xs) ≠ 0 →
      xs.length = sOf ρ a + sOf ρ b →
      ∃ xA xB, xs = xA ++ xB ∧ xA.length = sOf ρ a ∧ (∀ z ∈ xA, ∃ j, z = crd (ga t l, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd (gb t l, j))
    (hkill : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
        some q →
      ∀ (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n) (ys : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) k t refs) ys (digits (sOf ρ) a (trCoord crd (ga t (p 0)) ιa) ++ digits (sOf ρ) b
          (trCoord crd (gb t (p 0)) ιb))) ≠ 0 →
        Fr.sp a (lab p 0) (lab p 1) (ga t (p 0)) ιa ∧ Fr.sp b (lab p 1) (lab p 2) (gb t (p 0)) ιb)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
      (Fin.castAdd T.letters (ρ.coupon k), refs)).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c := by
  have hk := kern_ne_of_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj k t refs
    (p 0) hne
  have hk' : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt
      frSh (p 0))
      (plainAt plainML (p 0)) k t refs)
      (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 := by
    intro h0; exact hk (κ.injective (by rw [h0, map_zero]))
  have hki := hkill t p q hl
  have hsh' := hsh t (p 0)
  clear hne hk hl
  revert p c hki hk' hsh'
  rw [hw]
  intro p c hk' hki hsh'
  obtain ⟨xA, xB, hxs, hl', hA, hB'⟩ := hsh' _ _ hk' (by rw [length_toListS]; simp [strandLen])
  obtain ⟨hda, hdb⟩ := digits_two_of crd (sOf ρ) c hxs hl' hA hB'
  refine suppW_two_of crd (sOf ρ) Fr.sp _ _ _ _ p c hda hdb fun ιa ιb ha hb => ?_
  have := hki ιa ιb (toListS (sOf ρ) _ y) (by rw [ha, hb, ← toListS_two]; exact hk')
  simpa [lab] using this

/-- **Labelled frames with reflections of an even field atom** (Lemma 17.27, the line multiplication `L_r ⊗ A → A`):
the reading of its labelled strand matrix, and at every pair of label paths allowed by the law the nonzero entries of
its program at the label of the left face with the output index tuple in the support along the output path and the
input index tuples (the line at the unit transition and `A` at the input transition) in the supports along the input
path. -/
def evenFieldFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      EndsAgree p q →
      (wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).output
          (Fin.castAdd T.letters (ρ.coupon (.evenField r)))) q)ᴴ *
        (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t
          (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p q).map κ *
        wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).input
          (Fin.castAdd T.letters (ρ.coupon (.evenField r)))) p =
      fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a)))
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p q)
    (hout : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      ∀ (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n) (xs : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) (.evenField r) t refs) (digits (sOf ρ) (ρ.letter .even)
          (trCoord crd (cfgTr tagTr t refs).2.1 ι')) xs) ≠ 0 →
        Fr.sp (ρ.letter .even) (lab q 0) (lab q 1) (cfgTr tagTr t refs).2.1 ι')
    (hkill : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p = some q →
      ∀ (ιL : Fin (sOf ρ (ρ.letter (.line r false))) → Fin n) (ι₀ : Fin (sOf ρ (ρ.letter .even)) → Fin n)
        (ys : List (Fin sd)),
        κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
            0))
          (plainAt plainML (p 0)) (.evenField r) t refs) ys (digits (sOf ρ) (ρ.letter (.line r false))
          (trCoord crd 1 ιL) ++ digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι₀))) ≠ 0 →
        Fr.sp (ρ.letter (.line r false)) (lab p 0) (lab p 1) 1 ιL ∧
          Fr.sp (ρ.letter .even) (lab p 1) (lab p 2) (cfgTr tagTr t refs).1 ι₀) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.evenField r) t refs) ys xs) ≠ 0 →
      xs.length = sOf ρ (ρ.letter (.line r false)) + sOf ρ (ρ.letter .even) →
      (∃ xA xB, xs = xA ++ xB ∧ xA.length = sOf ρ (ρ.letter (.line r false)) ∧
        (∀ z ∈ xA, ∃ j, z = crd (1, j)) ∧ ∀ z ∈ xB, ∃ j, z = crd ((cfgTr tagTr t refs).1, j)) ∧
      ∀ z ∈ ys, ∃ j, z = crd ((cfgTr tagTr t refs).2.1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.evenField r) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_evenField] at hk
    obtain ⟨⟨xA, xB, hxs, hl, hA, hB'⟩, hys⟩ :=
      evenFieldT_shape crd par _ _ _ _ _ _ xs ys (by rw [hx, sOf_line, sOf_even]) hk
    exact ⟨⟨xA, xB, hxs, hl.trans (sOf_line ρ r false).symm, hA, hB'⟩, hys⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.evenField r) refs Fr _
      (evenField_output ρ r) (fun t _ => (cfgTr tagTr t refs).2.1)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (by
        rw [hx, evenField_input ρ r]; simp [strandLen])).2) hout)
    (roleKill_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.evenField r) refs Fr _ _
      (evenField_input ρ r) (fun _ _ => 1) (fun t _ => (cfgTr tagTr t refs).1)
      (fun t l ys xs hne hx => (hshape t l ys xs hne hx).1) hkill)

/-! ### The conditions of a role atom, and the remaining roles -/

/-- **The reading of the labelled strand matrix of an atom between the graded frames** at every pair of label paths
with common end labels. -/
abbrev LForm (a : RefAtom (withReaders T.signature)) {kt : ℕ} (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ) : Prop :=
  ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
    (wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).output a.1) q)ᴴ *
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ *
        wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).input a.1) p =
      fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q

/-- **The output condition of a role atom with a one-letter output word**: at the pairs of label paths allowed by
the law, a nonzero entry of its program at the label of the left face has its output index tuple in the support at
the labels of the output path. -/
abbrev LOutOne (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (c' : Fin T.letters) (g' : (Fin kt → Fin d) → J₀ → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    ∀ (ι' : Fin (sOf ρ c') → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
          0))
        (plainAt plainML (p 0)) k t refs) (digits (sOf ρ) c' (trCoord crd (g' t (p 0)) ι')) xs) ≠ 0 →
      Fr.sp c' (lab q 0) (lab q 1) (g' t (p 0)) ι'

/-- **The output condition of a role atom with a two-letter output word.** -/
abbrev LOutTwo (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (a b : Fin T.letters) (g₁ g₂ : (Fin kt → Fin d) → J₀ → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    ∀ (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
          0))
        (plainAt plainML (p 0)) k t refs) (digits (sOf ρ) a (trCoord crd (g₁ t (p 0)) ι₁) ++ digits (sOf ρ) b
        (trCoord crd (g₂ t (p 0)) ι₂)) xs) ≠ 0 →
      Fr.sp a (lab q 0) (lab q 1) (g₁ t (p 0)) ι₁ ∧ Fr.sp b (lab q 1) (lab q 2) (g₂ t (p 0)) ι₂

/-- **The input condition of a role atom with a one-letter input word**: at the pairs of label paths allowed by the
law, a nonzero entry of its program at the label of the left face has its input index tuple in the support at the
labels of the input path. -/
abbrev LKillOne (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (a : Fin T.letters) (g : (Fin kt → Fin d) → J₀ → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    ∀ (ι : Fin (sOf ρ a) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
          0))
        (plainAt plainML (p 0)) k t refs) ys (digits (sOf ρ) a (trCoord crd (g t (p 0)) ι))) ≠ 0 →
      Fr.sp a (lab p 0) (lab p 1) (g t (p 0)) ι

/-- **The input condition of a role atom with a two-letter input word.** -/
abbrev LKillTwo (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (a b : Fin T.letters) (ga gb : (Fin kt → Fin d) → J₀ → G) : Prop :=
  ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    ∀ (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL (p 0)) crd (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt frSh (p
          0))
        (plainAt plainML (p 0)) k t refs) ys (digits (sOf ρ) a (trCoord crd (ga t (p 0)) ιa) ++ digits (sOf ρ) b
        (trCoord crd (gb t (p 0)) ιb))) ≠ 0 →
      Fr.sp a (lab p 0) (lab p 1) (ga t (p 0)) ιa ∧ Fr.sp b (lab p 1) (lab p 2) (gb t (p 0)) ιb

/-- The supports of a word without letters hold trivially. -/
theorem suppW_nil_of (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin n) → Prop) {w : List (Fin T.letters)} (hw : w = [])
    (q : Path J₀ w)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) w) : suppW (grSuppOn crd (sOf ρ) sp) w q y := by
  subst hw
  trivial

/-- The transitions of the tags of the configuration of a tuple of tags, at every label. -/
abbrev cfgTrAt (k : Fin 3) {kt : ℕ} (refs : TagRefs) : (Fin kt → Fin d) → J₀ → G :=
  fun t _ => match k with
    | 0 => (cfgTr tagTr t refs).1
    | 1 => (cfgTr tagTr t refs).2.1
    | 2 => (cfgTr tagTr t refs).2.2

/-- **Labelled frames with reflections of a copy atom** (Lemma 17.27). -/
def copyFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon .copy), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon .copy), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .copy (kt := kt) refs Fr
        (ρ.letter .even)
      (ρ.letter .even) (cfgTrAt tagTr 1 refs) (cfgTrAt tagTr 2 refs))
    (hkill : LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .copy (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon .copy), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        .copy t refs) ys xs) ≠ 0 →
      xs.length = 2 → (∀ z ∈ xs, ∃ j, z = crd ((cfgTr tagTr t refs).1, j)) ∧
        ∃ yA yB, ys = yA ++ yB ∧ yA.length = 2 ∧ (∀ z ∈ yA, ∃ j, z = crd ((cfgTr tagTr t refs).2.1, j)) ∧
          ∀ z ∈ yB, ∃ j, z = crd ((cfgTr tagTr t refs).2.2, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        .copy t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_copy] at hk
    obtain ⟨-, hx', hy⟩ := copyMoves_shape crd par _ _ _ _ _ _ xs ys hx hk
    exact ⟨hx', hy⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .copy refs Fr _ _
      (copy_output ρ _ rfl) (cfgTrAt tagTr 1 refs) (cfgTrAt tagTr 2 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨-, yA, yB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, copy_input ρ _ rfl]; simp [strandLen, sOf_even])
        exact ⟨yA, yB, h1, h2.trans (sOf_even ρ).symm, h3, h4⟩) hout)
    (roleKill_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .copy refs Fr _
      (copy_input ρ _ rfl) (cfgTrAt tagTr 0 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (hx.trans (sOf_even ρ))).1) hkill)

/-- **Labelled frames with reflections of a split atom** (Lemma 17.27). -/
def splitFramesL (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.split o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.split o)), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split o) (kt := kt) refs Fr
        (ρ.letter (.odd o))
      (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.split o) 1 refs) (cfgTrXAt tagTr lineR trXL (.split o) 2 refs))
    (hkill : LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (cfgTrXAt tagTr lineR trXL (.split o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.split o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.split o) t refs) ys xs) ≠ 0 →
      xs.length = 4 → (∀ z ∈ xs, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.split o) t refs l).1, j)) ∧
        ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd
          ((cfgTrX tagTr lineR trXL (.split o) t refs l).2.1, j)) ∧
          ∀ z ∈ yB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.split o) t refs l).2.2, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.split o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_split] at hk
    obtain ⟨hx', hy⟩ := splitT_shape crd par _ _ _ _ _ _ _ _ xs ys hx hk
    exact ⟨hx', hy⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.split o) refs Fr _ _
      (split_output ρ o) (cfgTrXAt tagTr lineR trXL (.split o) 1 refs) (cfgTrXAt tagTr lineR trXL (.split o) 2 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨-, yA, yB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, split_input ρ o]; simp [strandLen, sOf_odd])
        exact ⟨yA, yB, h1, h2.trans (sOf_odd ρ o).symm, h3, h4⟩) hout)
    (roleKill_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.split o) refs Fr _
      (split_input ρ o) (cfgTrXAt tagTr lineR trXL (.split o) 0 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (hx.trans (sOf_odd ρ o))).1) hkill)

/-- **Labelled frames with reflections of a cup atom of the odd sort** (Lemma 17.27). -/
def cupFramesL (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup o) (kt := kt) refs Fr
        (ρ.letter (.odd o))
      (ρ.letter (.odd (!o))) (cfgTrXAt tagTr lineR trXL (.cup o) 1 refs) (cfgTrXAt tagTr lineR trXL (.cup o) 2 refs))
    (hkill : LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup o) (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.cup o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.cup o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.cup o) t refs) ys xs) ≠ 0 →
      xs.length = 2 → (∀ z ∈ xs, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.cup o) t refs l).1, j)) ∧
        ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd
          ((cfgTrX tagTr lineR trXL (.cup o) t refs l).2.1, j)) ∧
          ∀ z ∈ yB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.cup o) t refs l).2.2, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.cup o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_cup] at hk
    obtain ⟨hx', hy⟩ := cupT_shape crd par _ _ _ _ _ _ _ _ xs ys hx hk
    exact ⟨hx', hy⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cup o) refs Fr _ _
      (cup_output ρ o) (cfgTrXAt tagTr lineR trXL (.cup o) 1 refs) (cfgTrXAt tagTr lineR trXL (.cup o) 2 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨-, yA, yB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, cup_input ρ o]; simp [strandLen, sOf_even])
        exact ⟨yA, yB, h1, h2.trans (sOf_odd ρ o).symm, h3, h4⟩) hout)
    (roleKill_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cup o) refs Fr _
      (cup_input ρ o) (cfgTrXAt tagTr lineR trXL (.cup o) 0 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (hx.trans (sOf_even ρ))).1) hkill)

/-- **Labelled frames with reflections of an edge atom of the odd sort** (Lemma 17.27). -/
def edgeFramesL (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge o) (kt := kt) refs Fr
        (ρ.letter (.odd o))
      (cfgTrXAt tagTr lineR trXL (.edge o) 1 refs))
    (hkill : LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (cfgTrXAt tagTr lineR trXL (.edge o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.edge o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.edge o) t refs) ys xs) ≠ 0 →
      xs.length = 4 → (∀ z ∈ xs, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.edge o) t refs l).1, j)) ∧
        ∀ z ∈ ys, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.edge o) t refs l).2.1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.edge o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_edge] at hk
    obtain ⟨hx', -, hy⟩ := edgeT_shape crd par _ _ _ _ _ _ xs ys hx hk
    exact ⟨hx', hy⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.edge o) refs Fr _
      (edge_output ρ o) (cfgTrXAt tagTr lineR trXL (.edge o) 1 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (by
          rw [hx, edge_input ρ o]; simp [strandLen, sOf_odd])).2) hout)
    (roleKill_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.edge o) refs Fr _
      (edge_input ρ o) (cfgTrXAt tagTr lineR trXL (.edge o) 0 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (hx.trans (sOf_odd ρ o))).1) hkill)

/-- **Labelled frames with reflections of a line exchange atom** (Lemmas 17.27 and 17.19): the `X` read on both sides
at the transitions of its tags, the line at the unit transition. -/
def exchFramesL (ℓ : LineLetter N) (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o)), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (ρ.letter (CompiledLetter.ofLine ℓ)) (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 1 refs)
        (fun _ _ => 1))
    (hkill : LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ o) (kt := kt) refs
      Fr (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (.odd o)) (fun _ _ => 1)
        (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.exch ℓ o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.exch ℓ o) t refs) ys xs) ≠ 0 →
      xs.length = 6 →
      (∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (1, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.exch ℓ o) t refs l).1, j)) ∧
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd
        ((cfgTrX tagTr lineR trXL (.exch ℓ o) t refs l).2.1, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.exch ℓ o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_exch] at hk
    exact exchT_shape crd par _ _ _ _ xs ys hx hk
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.exch ℓ o) refs Fr _ _
      (exch_output ρ ℓ o) (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 1 refs) (fun _ _ => 1)
      (fun t l ys xs hne hx => by
        obtain ⟨-, yA, yB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, exch_input ρ ℓ o]; simp [strandLen, sOf_odd, sOf_ofLine])
        exact ⟨yA, yB, h1, h2.trans (sOf_odd ρ o).symm, h3, h4⟩) hout)
    (roleKill_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.exch ℓ o) refs Fr _ _
      (exch_input ρ ℓ o) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 0 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨⟨xA, xB, h1, h2, h3, h4⟩, -⟩ := hshape t l ys xs hne (by rw [hx, sOf_ofLine, sOf_odd])
        exact ⟨xA, xB, h1, h2.trans (sOf_ofLine ρ ℓ).symm, h3, h4⟩) hkill)

/-- **Labelled frames with reflections of an odd field atom** (Lemma 17.8). -/
def oddFieldFramesL (r : Fin N) (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs) (kt := kt) Fr legs idx Ψ)
    (hout : LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r o) (kt := kt) refs
        Fr (ρ.letter (.odd o))
      (cfgTrXAt tagTr lineR trXL (.oddF r o) 1 refs))
    (hkill : LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r o) (kt := kt) refs
        Fr
      (ρ.letter (.line r (!o))) (ρ.letter .even) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.oddF r o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.oddField r o) t refs) ys xs) ≠ 0 →
      xs.length = 4 →
      (∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧
        (∀ z ∈ xA, ∃ j, z = crd (1, j)) ∧ ∀ z ∈ xB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.oddF r o) t refs l).1, j))
          ∧
      ∀ z ∈ ys, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.oddF r o) t refs l).2.1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.oddField r o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_oddField] at hk
    exact oddFieldT_shape crd par _ _ _ _ _ _ _ xs ys hx hk
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (roleOut_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddField r o) refs Fr _
      (oddField_output ρ r o) (cfgTrXAt tagTr lineR trXL (.oddF r o) 1 refs)
      (fun t l ys xs hne hx => (hshape t l ys xs hne (by
          rw [hx, oddField_input ρ r o]; simp [strandLen, sOf_line, sOf_even])).2) hout)
    (roleKill_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddField r o) refs Fr _ _
      (oddField_input ρ r o) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.oddF r o) 0 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨⟨xA, xB, h1, h2, h3, h4⟩, -⟩ := hshape t l ys xs hne (by
          rw [hx, sOf_line, sOf_even])
        exact ⟨xA, xB, h1, h2.trans (sOf_line ρ r (!o)).symm, h3, h4⟩) hkill)

/-- **Labelled frames with reflections of a cap atom of the odd sort** (Lemma 17.27). -/
def capFramesL (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.cap o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.cap o)), refs) (kt := kt) Fr legs idx Ψ)
    (hkill : LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cap o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (ρ.letter (.odd (!o))) (cfgTrXAt tagTr lineR trXL (.cap o) 0 refs)
        (cfgTrXAt tagTr lineR trXL (.cap o) 1 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.cap o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.cap o) t refs) ys xs) ≠ 0 →
      xs.length = 8 →
      ∃ xA xB, xs = xA ++ xB ∧ xA.length = 4 ∧ (∀ z ∈ xA, ∃ j, z = crd
        ((cfgTrX tagTr lineR trXL (.cap o) t refs l).1, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.cap o) t refs l).2.1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.cap o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_cap] at hk
    obtain ⟨-, h⟩ := capT_shape crd par _ _ _ _ _ _ xs ys hx hk
    exact h
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (fun t p q _ y c _ => suppW_nil_of ρ crd Fr.sp (cap_output ρ o) q y)
    (roleKill_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cap o) refs Fr _ _
      (cap_input ρ o) (cfgTrXAt tagTr lineR trXL (.cap o) 0 refs) (cfgTrXAt tagTr lineR trXL (.cap o) 1 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨xA, xB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, sOf_odd, sOf_odd])
        exact ⟨xA, xB, h1, h2.trans (sOf_odd ρ o).symm, h3, h4⟩) hkill)

/-- **Labelled frames with reflections of an odd leaf atom** (Lemma 17.9). -/
def oddLeafFramesL (r : Fin N) (o : Bool) (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs) (kt := kt) Fr legs idx Ψ)
    (hkill : LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddLeaf r o) (kt := kt) refs
        Fr
      (ρ.letter (.line r o)) (ρ.letter (.odd o)) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.leaf r o) 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have hshape : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
          plainML l)
        (.oddLeaf r o) t refs) ys xs) ≠ 0 →
      xs.length = 6 →
      ∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (1, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd ((cfgTrX tagTr lineR trXL (.leaf r o) t refs l).1, j) := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
        (.oddLeaf r o) t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    simp only [roleProgAt] at hk
    rw [progMoves_oddLeaf] at hk
    obtain ⟨-, h⟩ := oddLeafT_shape crd par _ _ _ _ _ xs ys hx hk
    exact h
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (fun t p q _ y c _ => suppW_nil_of ρ crd Fr.sp (oddLeaf_output ρ r o) q y)
    (roleKill_two ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddLeaf r o) refs Fr _ _
      (oddLeaf_input ρ r o) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.leaf r o) 0 refs)
      (fun t l ys xs hne hx => by
        obtain ⟨xA, xB, h1, h2, h3, h4⟩ := hshape t l ys xs hne (by
          rw [hx, sOf_line, sOf_odd])
        exact ⟨xA, xB, h1, h2.trans (sOf_line ρ r o).symm, h3, h4⟩) hkill)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
