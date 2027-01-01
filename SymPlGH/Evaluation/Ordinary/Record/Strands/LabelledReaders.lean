module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderSupport

/-!
# Labelled frames of the root, the counit and the readers

See Lemma 17.27. The law keeps the end labels
of the root and of the counit, so their `A` runs from a label to itself. With their letters at the identity transition
at every label, the root and the counit have labelled frames with reflections when the unit and the counit at every
label are supported at that label (`rootFramesL`, `counitFramesL`).

A reader of a sort letter steps the label by the transition of its tag. With its letters at a label supported on the
diagonal of one transition (on `A` the transition of the tag, on a typed `X` the transition of the coordinates of the
frame), a nonzero entry of its strand matrix at the label joins two coordinates at that transition whose index tuples
give a nonzero entry of the tensor product of its matrices there (`readerAtomMatAt_ne`). So the reader has labelled
frames with reflections when the index tuples of every such entry lie in the support at the label and its step
(`readerFramesL`).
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

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineS : LineLetter N → Gl) {D : ℕ} [NeZero D] (tagS : Fin D → Gl)

/-- **The law of a reader of a sort letter steps its label by the step of its tag.** -/
theorem fibreLaw_reader_step {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]
    (zz : List (Fin D) × List (Fin D)) (x : Fin T.letters) (hx : IsSortT ρ x) (t : ℕ)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (h : fibreLaw lineS tagS ρ roleOf zz (Fin.natAdd T.signature.coupons x, readerRefs t) p = some q) :
    p (Fin.last _) = tagS (zz.1.getD t 0) • p 0 := by
  classical
  have hin : ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_input_reader]; rfl
  have hτ : (refConfig zz (readerRefs t)).1 = zz.1.getD t 0 := by simp [refConfig, refTag, readerRefs]
  have hcs : atomCs lineS tagS ρ roleOf zz (Fin.natAdd T.signature.coupons x, readerRefs t) =
      ([some (tagS (zz.1.getD t 0))], [some (tagS (zz.1.getD t 0))]) := by
    rw [atomCs_reader]; unfold readerCs; rw [ite_eq_left_of_eq_true _ _ (eq_true hx), hτ]
  unfold fibreLaw at h
  split_ifs at h with he
  obtain ⟨-, -, hp, -⟩ := he.choose_spec
  rw [hcs] at hp
  have := hp.1 _ rfl
  rw [lab_one_of_length_one hin, lab_zero] at this
  exact this

end Law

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

/-- **Labelled frames with reflections of the root atom** (Lemma 17.27):
the reading of its labelled strand matrix, its letter at the identity transition at every label, and the unit at every
label supported at that label. -/
def rootFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon .root), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon .root), refs) (kt := kt) Fr legs idx Ψ)
    (hroot : ∀ l, TrLetter crd (plainML .rootU l) 1 1)
    (hunit : ∀ (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n),
      κ (kern par [.cup 0 (plainML .rootU l)] (digits (sOf ρ) (ρ.letter .even) (trCoord crd 1 ι')) []) ≠ 0 →
        Fr.sp (ρ.letter .even) l l 1 ι') :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon .root), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  refine compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (fun t p q hl y c hne => ?_) (fun t p q _ y c _ => suppW_nil_of ρ crd Fr.sp (root_input ρ) p c)
  have hk := kern_ne_of_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj .root t refs
    (p 0) hne
  simp only [roleProgAt] at hk
  rw [progMoves_root] at hk
  have hk' : κ (kern par [.cup 0 (plainML .rootU (p 0))] (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 :=
    fun h0 => hk (κ.injective (by rw [map_zero]; exact h0))
  obtain ⟨h0, h1⟩ := fibreLaw_keeps_ends lineR (tagSteps tagTr) ρ roleOf _ _ p q hl
  clear hne hk hl
  revert p q y c
  rw [root_input ρ, root_output ρ]
  intro p q y c hk' h0 h1
  rw [toListS_one] at hk'
  have hc : toListS (sOf ρ) ([] : List (Fin T.letters)) c = [] := rfl
  rw [hc] at hk'
  have hdig := cup_shape_one crd par _ (hroot (p 0)) (digits (sOf ρ) (ρ.letter .even) y.1) [] rfl
    (fun h => hk' (by rw [h, map_zero]))
  refine suppW_one_of crd (sOf ρ) Fr.sp _ 1 q y hdig fun ι' hι' => ?_
  have hq1 : q (Fin.succ 0) = p 0 := h1
  rw [h0, hq1]
  exact hunit (p 0) ι' (by rw [hι']; exact hk')

/-- **A nonzero entry of a cap at the unit transition on two strands** has its two strands at the unit transition. -/
theorem cap_shape_two (C : Matrix (Fin sd) (Fin sd) Lp.K) (hC : TrLetter crd C 1 1) (ys xs : List (Fin sd))
    (hx : xs.length = 2) (hk : kern par [.cap 0 C] ys xs ≠ 0) : ∀ z ∈ xs, ∃ j, z = crd (1, j) := by
  obtain ⟨-, a, b, -, hab⟩ := suppIn_cap par (suppIn_delta (K := Lp.K) xs) 0 C ys hk
  have hy : ys.length = 0 := by
    have hl := congrArg List.length hab
    simp only [insertTwo, List.take_zero, List.drop_zero, List.nil_append, List.length_cons] at hl
    omega
  exact cap_shape_one crd par C hC ys xs hy hk

/-- **Labelled frames with reflections of the counit atom** (for Lemma 17.27): the reading of its
labelled strand matrix,
and at every pair of label paths allowed by the law the input index tuple of every nonzero entry of its program at the
label of the left face in the support along the input path (its letter is the cap at the unit transition, zero unless
the tag of its input reads the unit transition). -/
def counitFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon .counit), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) (kt := kt) Fr legs idx Ψ)
    (hkill : LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .counit (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 0 refs)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon .counit), refs)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  refine compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (fun t p q _ y c _ => suppW_nil_of ρ crd Fr.sp (counit_output ρ) q y)
    (roleKill_one ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .counit refs Fr _ (counit_input ρ)
      (cfgTrAt tagTr 0 refs) (fun t l ys xs hne hx => ?_) hkill)
  have hk : kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
      plainML l)
      .counit t refs) ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  simp only [roleProgAt] at hk
  rw [progMoves_counit] at hk
  by_cases h1 : (xTrs tagTr lineR trXL l .counit (refConfig (List.ofFn t, List.ofFn t) refs)).1 = 1
  · have h1' : cfgTrAt tagTr 0 refs t l = 1 := h1
    rw [h1']
    exact cap_shape_two crd par _ (trLetter_cfgL crd _ 1 1 _) ys xs (hx.trans (sOf_even ρ)) hk
  · exact absurd (kern_zero_first par _ (fun ψ => by simp [cfgL, h1, step_cap_zero]) [] ys xs) hk

/-- **A nonzero entry of a reader atom at a label** (Lemma 17.27): with the letters of the reader at the label supported
on the diagonal of one transition `h`, a nonzero entry of its program joins two coordinates at that transition whose
index tuples give a nonzero entry of the tensor product of its matrices at `h` at the label. -/
theorem readerAtomMatAt_ne (x : Fin T.letters) (hsx : 0 < sOf ρ x) {kt : ℕ} (t : Fin kt → Fin d) (t₀ : ℕ) (l : J₀)
    (h : G) (hA : ∀ j h', h' ≠ h → frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h' l = 0)
    (y c : Fin (strandDim (d := sd) (sOf ρ) x))
    (hne : κ (kern par ((List.range (sOf ρ x)).map fun j => Move.mat j (readerSlotLetters crd (frRAt frRL l) x
      (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) j)) (digits (sOf ρ) x y) (digits (sOf ρ) x c)) ≠ 0) :
    ∃ ι' ι, trCoord crd h ι' = y ∧ trCoord crd h ι = c ∧
      tensorIdx (readerMatsAt ρ (frRAt frRL l) κ x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) h) ι' ι ≠
        0 := by
  classical
  have hL : ∀ j, readerSlotLetters crd (frRAt frRL l) x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) j =
      gradedL crd (moveL h h
        (frRAt frRL l (.reader x ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
          (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h)) := fun j =>
    (readerL_eq_moveL crd _ _ fun h' hh => hA _ _ hh).trans rfl
  have hf : κ (kern par ((List.range (sOf ρ x)).map fun j => Move.mat j (readerSlotLetters crd (frRAt frRL l) x
        (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) j)) (digits (sOf ρ) x y) (digits (sOf ρ) x c)) =
      readerKernel crd (m := sOf ρ x) h
        (readerMatsAt ρ (frRAt frRL l) κ x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) h) y c := by
    simp only [hL]
    rw [kern_parMats par (sOf ρ x) _ _ _ (length_digits _ _ _) (length_digits _ _ _), map_prod]
    unfold readerKernel
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [at'_digits, at'_digits, gradedL_moveL_map]
  rw [hf] at hne
  obtain ⟨⟨ι', hι'⟩, ⟨ι, hι⟩⟩ := readerKernel_ne crd _ _ hne
  refine ⟨ι', ι, hι', hι, ?_⟩
  rw [← hι', ← hι, readerKernel_trCoord_trCoord crd hsx] at hne
  exact hne

/-- **Labelled frames with reflections of a reader atom of a sort letter** (Lemma 17.27): the reading of its labelled
strand matrix, its letters at every label and tag value supported on the diagonal of one transition stepping the label
as the tag does (the transition of the tag on `A`, the transition of the coordinates of the frame on a typed `X`), and
at every label the index tuples of every nonzero entry of the tensor product of its matrices at that transition in the
support at the label and its step by the tag. -/
def readerFramesL (x : Fin T.letters) (hsx : 0 < sOf ρ x) (hx : IsSortT ρ x) {kt : ℕ} (t₀ : ℕ)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.natAdd T.signature.coupons x, readerRefs t₀) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) (kt := kt) Fr legs idx Ψ)
    (hA : ∀ (l : J₀) (v : Fin d), ∃ h : G, h • l = tagTr v • l ∧ ∀ j h', h' ≠ h → frRL (.reader x j) v h' l = 0)
    (hrd : ∀ (t : Fin kt → Fin d) (l : J₀) (h : G) (ι' ι : Fin (sOf ρ x) → Fin n),
      (∀ j h', h' ≠ h → frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h' l = 0) →
      tensorIdx (readerMatsAt ρ (frRAt frRL l) κ x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) h) ι' ι ≠
        0 →
        Fr.sp x l ((cfgTr tagTr t (readerRefs t₀)).1 • l) h ι' ∧
          Fr.sp x l ((cfgTr tagTr t (readerRefs t₀)).1 • l) h ι) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.natAdd T.signature.coupons x, readerRefs t₀)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  have key : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.natAdd T.signature.coupons x, readerRefs t₀) p =
        some q → ∀ y c,
      (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0)
        (Fin.natAdd T.signature.coupons x, readerRefs t₀)).map κ y c ≠ 0 →
      suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y ∧ suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c := by
    intro t p q hl y c hne
    have hp : p (Fin.last _) = (cfgTr tagTr t (readerRefs t₀)).1 • p 0 := by
      rw [fibreLaw_reader_step ρ roleOf lineR (tagSteps tagTr) (List.ofFn t, List.ofFn t) x hx t₀ p q hl]
      simp [refConfig, refTag, readerRefs]
    obtain ⟨h0, h1⟩ := fibreLaw_keeps_ends lineR (tagSteps tagTr) ρ roleOf _ (Fin.natAdd T.signature.coupons x, readerRefs t₀) p q hl
    have hk : κ (kern par ((List.range (sOf ρ x)).map fun j => Move.mat j (readerSlotLetters crd
        (frRAt frRL (p 0)) x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) j))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ c)) ≠ 0 := by
      rw [← readerAtom_kernel ρ roleOf crd (xTrs tagTr lineR trXL (p 0)) (frAt frL (p 0)) (frRAt frRL (p 0)) (frShAt
          frSh (p 0))
        (plainAt plainML (p 0)) σc par x]
      exact hne
    clear hne hl
    revert p q y c
    rw [withReaders_input_reader, withReaders_output_reader]
    intro p q y c hp h0 h1 hk
    rw [toListS_one, toListS_one] at hk
    obtain ⟨h, -, hvan⟩ := hA (p 0) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1
    obtain ⟨ι', ι, hι', hι, hne⟩ := readerAtomMatAt_ne ρ crd frRL par x hsx t t₀ (p 0) h hvan y.1 c.1 hk
    obtain ⟨hsp', hsp⟩ := hrd t (p 0) h ι' ι hvan hne
    have hq0 : q 0 = p 0 := h0
    have hq1 : q (Fin.succ 0) = (cfgTr tagTr t (readerRefs t₀)).1 • p 0 := h1.trans hp
    have hp1 : p (Fin.succ 0) = (cfgTr tagTr t (readerRefs t₀)).1 • p 0 := hp
    have hs1 : Fr.sp x (q 0) (q (Fin.succ 0)) h ι' := by
      rw [hq0, hq1]; exact hsp'
    have hs2 : Fr.sp x (p 0) (p (Fin.succ 0)) h ι := by
      rw [hp1]; exact hsp
    exact ⟨⟨⟨_, ι', hs1, hι'⟩, trivial⟩, ⟨⟨_, ι, hs2, hι⟩, trivial⟩⟩
  exact compiledFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
      hform
    (fun t p q hl y c hne => (key t p q hl y c hne).1) (fun t p q hl y c hne => (key t p q hl y c hne).2)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
