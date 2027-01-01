module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKeyLinkQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardCounit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The matrix parts of the readers and of the root at the tags, and their letters

See Lemma 17.27.

Where the law holds, the matrix part of the reader of a sort letter at its tag and the label of the left face (the
block `reader` of `QTagKeyBlocks`) is the sector-blind matrix part of the family of the reader at the tags between the
outer labels of the path, and the matrix part of the root at the label (the block `root`) is that of the root, when
the bit matrices and the twists at the tags are those at the canonical tuples (`qReaderBlk_blind`, `qRootBlk_blind`).
A block with one letter is keyed (`keyedBy_one`). So the letters of a reader of a sort letter other than a line at the
transition of its reader, and the letter of the root, are read off from their sector-blind matrix parts
(`hread_reader`, `hread_root`: the hypotheses `hR`, `hread` of `qM₀TableK_reader` and `hplain`, `hread` of
`qM₀TableK_root`).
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

/-! ## Blocks with one letter -/

section One

variable {S O I : Type} {n : ℕ} (pos : Fin 1 → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S)

/-- **A block with one letter is keyed at it.** -/
theorem keyedBy_one (c : Fin 1) : KeyedBy (· = c) pos B sO sI where
  supp P hP := by
    obtain ⟨o, i, hne, hp⟩ := hP 0
    exact ⟨o, i, hne, fun j => by rw [Subsingleton.elim j 0]; exact hp⟩
  keep o i o' i' _ _ hk := ⟨o, i, rfl, fun j => hk j (Subsingleton.elim j c)⟩

end One

section ReaderLink

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop) [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)}
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)

open scoped Notation.LF_WO_etc

variable (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)

  (Btz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)


open scoped Notation.RV Notation.AR Notation.AR0

omit [∀ x, DecidablePred (live x)] in
/-- **Where the law holds the input of a reader of a sort letter ends at the step of its label by its tag**, at any
references. -/
theorem reader_end_refs (x : Fin T.letters) (hx : IsSortT ρ x) (r : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, r) p = some q) :
    p (Fin.last _) = tagTr (refConfig (List.ofFn t, List.ofFn t) r).1 • p 0 := by
  have hs := (adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
    (Fin.natAdd T.signature.coupons x, r) p q hlaw).2.2.1
  rw [atomCs_reader] at hs
  unfold readerCs at hs
  rw [ite_eq_left hx] at hs
  rw [← lab_eq_last p 1 (by rw [withReaders_input_reader]; rfl), ← lab_zero p]
  exact hs.1 _ rfl

include hΨ hFr in
/-- **The fibre block of a reader at the tags at any references** is the family of the reader at its tag between the
ends of the path. -/
theorem reader_tagBlock_refs (x : Fin T.letters) (r : TagRefs) (h : AR x r ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    tagBlock (e := e) legs idx Ψ (AR x r) t p =
      kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) (p 0)
          (p (Fin.last _)) *
        Fam [RV t r] (AR0 x) (p 0) (p (Fin.last _)) *
        (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))
          (p 0) (p (Fin.last _)))ᴴ := by
  unfold tagBlock
  rw [hΨ t _ h, cfgFamily_reader ρ roleOf Φ (someL σ') _ _ _ x r,
    hFr (List.ofFn t) [RV t r] _ r (readerRefs 0) (by simp [refConfig, refTag, readerRefs])]

include hΨ hFr in
/-- **Where the law holds the matrix part of the reader of a sort letter at its tag is the sector-blind matrix part of
its family at the tags** between the outer labels of the path, when the bit matrices and the twists at the tags are
those at the tag (`hBt`, `hτ`). -/
theorem qReaderBlk_blind (x : Fin T.letters) (hx : IsSortT ρ x) (r : TagRefs) (h : AR x r ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR x r) p = some q)
    (hBt : Bt t (AR x r) (p 0) (p (Fin.last _)) = Btz [RV t r] (AR0 x) (p 0) (p (Fin.last _)))
    (hτ : τOf t (AR x r) (p 0) (p (Fin.last _)) = τz [RV t r] (AR0 x) (p 0) (p (Fin.last _))) :
    qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz [RV t r] (AR0 x) (p 0) (tagTr (RV t r) • p 0) =
      blindM (LF t) (Bt t) (τOf t) (AR x r) (p 0) (p (Fin.last _)) := by
  have hend := reader_end_refs (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) x hx r t p q hlaw
  have eB := reader_tagBlock_refs (ρ := ρ) (roleOf := roleOf) (Φ := Φ) (σ' := σ') (Pt := Pt) (Pg := Pg) (Fam := Fam)
    (e := e) (legs := legs) (idx := idx) (hΨ := hΨ) (hFr := hFr) x r h t p
  have hF : liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt [RV t r]) (ptAt Φ (someL σ') Pg [RV t r])
          (Fam [RV t r]))) (AR0 x) (p 0) (p (Fin.last _)) =
      (LF t) (AR x r) (p 0) (p (Fin.last _)) := by
    ext j i
    unfold liveFam kronFam
    dsimp only
    rw [cfgFamily_reader ρ roleOf Φ (someL σ') _ _ _ x (readerRefs 0)]
    exact (congrFun (congrFun eB _) _).symm
  unfold qBlindBl
  rw [← hend]
  unfold blindM
  rw [hF, hBt, hτ]

/-- The last label of the input path of the root coupon is its first label. -/
theorem root_last (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) :
    p (Fin.last _) = p 0 :=
  congrArg p (Fin.ext (by rw [Fin.val_last, root_input ρ]; rfl))

include hΨ hFc hinj in
/-- **The matrix part of the root at a label is the sector-blind matrix part of its family at the tags** at the label
of the path, when the bit matrices and the twists at the tags are those at the empty tag list (`hBt`, `hτ`). -/
theorem qRootBlk_blind (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon .root), refs) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) =
      Btz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) =
      τz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p (Fin.last _))) :
    qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p 0) =
      blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) := by
  have hr : (isGuardedRole (roleOf (ρ.coupon .root)) || isPlain (roleOf (ρ.coupon .root))) = false := by
    rw [hinj]; rfl
  have hl := root_last ρ p
  rw [hl] at hBt hτ ⊢
  have hF : liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt []) (ptAt Φ (someL σ') Pg []) (Fam [])))
        (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p 0) =
      (LF t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p 0) := by
    ext j i
    unfold liveFam kronFam
    dsimp only
    rw [hΨ t _ h, cfgFamily_unguarded ρ roleOf Φ (someL σ') _ _ _ _ hr refs₀,
      cfgFamily_unguarded ρ roleOf Φ (someL σ') _ _ _ _ hr refs, hFc [] (List.ofFn t) _ refs₀ refs]
  unfold qBlindBl blindM
  rw [hF, hBt, hτ]

set_option hygiene false in
local notation "CV" t:max refs:max => (refConfig (List.ofFn t, List.ofFn t) refs).1

include hΨ hFc hinj in
/-- **Where the law holds the matrix part of the counit at its tag is the sector-blind matrix part of its family at
the tags** between the outer labels of the path, when the bit matrices and the twists at the tags are those at the
configuration of the tag (`hBt`, `hτ`). -/
theorem qCounitBlk_blind (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q)
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CV t refs, CV t refs, CV t refs)) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (p 0)
        (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CV t refs, CV t refs, CV t refs)) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (p 0)
        (p (Fin.last _))) :
    qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) .counit (CV t refs, CV t refs, CV t refs)
        (p 0) =
      blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) := by
  have hend := last_eq_endOf ρ roleOf tagTr lineR hinj .counit rfl _ refs p q hlaw
  have hend' : endOf ρ tagTr lineR .counit (CV t refs, CV t refs, CV t refs) (p 0) = p (Fin.last _) := by
    rw [hend]
    simp only [endOf, counit_cs]
  have hF : liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList (CV t refs, CV t refs, CV t refs)))
          (ptAt Φ (someL σ') Pg (cfgList (CV t refs, CV t refs, CV t refs)))
          (Fam (cfgList (CV t refs, CV t refs, CV t refs)))))
        (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (p 0) (p (Fin.last _)) =
      (LF t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) := by
    ext j i
    rw [liveFam_guard ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live hΨ hFc hinj .counit rfl refs h t p q hlaw j i,
      guardBlk_counit ρ roleOf tagTr lineR Pt Pg Fam hinj hFc]
    unfold guardBlk
    rw [hend']
    rfl
  unfold qGuardBlk qBlindBl
  rw [hend']
  unfold blindM
  rw [hF, hBt, hτ]

variable [DecidableEq G] {n : ℕ} [NeZero n] (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (str : ∀ w : List (Fin T.letters), WordIdx C.dim₀ w → List (Fin sd))
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin n × Fin n) (trX : Bool → J₀ → Fin d → G)

variable {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.KB

/-- **The letters of the reader of a letter other than a line** read off by keys: at the transition of its reader,
the letters read off by keys from its block at the tag and the label on its strands, zero elsewhere (the hypothesis
`hR` of `qM₀TableK_reader`). -/
theorem qKeyFrRL_reader (x : Fin T.letters) (hxl : ∀ r b, letterOf ρ x ≠ some (.line r b)) (v : Fin d) (l : J₀)
    (j : Fin 4) (hh : G) :
    qKeyFrRL tagTr trX κ crd KB str (.reader x j) v hh l =
      if hh = keyReaderTr ρ tagTr trX x v l then
        (if hj : j.val < sOf ρ x then keyLetters κ (readerPos crd (sOf ρ x)) (readerCarrier ρ x)
          (fun o i => (KB).reader x v l o i) (fun o => str _ o) (fun i => str _ i) ⟨j.val, hj⟩ else 0)
      else 0 := by
  show qKeyReader tagTr trX κ crd KB str x j v hh l = _
  unfold qKeyReader
  split
  · rename_i r b hlo
    exact absurd hlo (hxl r b)
  · by_cases h1 : hh = keyReaderTr ρ tagTr trX x v l
    · by_cases h2 : j.val < sOf ρ x
      · rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩), ite_eq_left_of_eq_true _ _ (eq_true h1),
          dite_eq_left_of_eq_true (eq_true h2)]
        rfl
      · rw [dite_eq_right_of_eq_false (eq_false fun h => h2 h.2), ite_eq_left_of_eq_true _ _ (eq_true h1),
          dite_eq_right_of_eq_false (eq_false h2)]
    · rw [dite_eq_right_of_eq_false (eq_false fun h => h1 h.1), ite_eq_right_of_eq_false _ _ (eq_false h1)]

set_option hygiene false in
local notation "BMR" x:max r:max t:max p:max => blindM (LF t) (Bt t) (τOf t) (AR x r) (p 0) (p (Fin.last _))

include hΨ hFr in
/-- **The letters of the reader of a sort letter other than a line are read off from its sector-blind matrix part at
the tags** (the hypothesis `hread` of `qM₀TableK_reader` with the letters of `qKeyFrRL_reader`), when its nonzero
entries satisfy the condition of a reader at the transition of its reader (`hpat`) and are keyed at its carrier
(`hkey`), every entry is the image of a field element (`hincl`), the law holds and the bit matrices and twists at the
tags are those at the tag. -/
theorem hread_reader (x : Fin T.letters) (hx : IsSortT ρ x) (r : TagRefs) (h : AR x r ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AR x r) p = some q)
    (hBt : Bt t (AR x r) (p 0) (p (Fin.last _)) = Btz [RV t r] (AR0 x) (p 0) (p (Fin.last _)))
    (hτ : τOf t (AR x r) (p 0) (p (Fin.last _)) = τz [RV t r] (AR0 x) (p 0) (p (Fin.last _)))
    (hpat : ∀ o i, (BMR x r t p) o i ≠ 0 →
      ReaderCond crd (keyReaderTr ρ tagTr trX x (RV t r) (p 0)) (sOf ρ x) (str _ o) (str _ i))
    (hkey : KeyedBy (· = readerCarrier ρ x) (readerPos crd (sOf ρ x)) (fun o i => (BMR x r t p) o i)
      (fun o => str _ o) (fun i => str _ i))
    (hincl : ∀ o i, ∃ c', κ c' = (BMR x r t p) o i) :
    ReadOff κ (ReaderCond crd (keyReaderTr ρ tagTr trX x (RV t r) (p 0)) (sOf ρ x)) (readerPos crd (sOf ρ x))
      (fun j => (fun j' : Fin 4 => if hj : j'.val < sOf ρ x then keyLetters κ (readerPos crd (sOf ρ x))
          (readerCarrier ρ x) (fun o i => (KB).reader x (RV t r) (p 0) o i) (fun o => str _ o) (fun i => str _ i)
          ⟨j'.val, hj⟩ else 0) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
      (fun o i => (BMR x r t p) o i) (fun o => str _ o) (fun i => str _ i) := by
  have hB : (fun o i => (KB).reader x (RV t r) (p 0) o i) = fun o i => (BMR x r t p) o i := by
    funext o i
    show qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz [RV t r] (AR0 x) (p 0) (tagTr (RV t r) • p 0) o i = _
    rw [qReaderBlk_blind ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live Bt τOf hΨ hFr Btz τz x hx r h t p q hlaw hBt hτ]
  have e : (fun j : Fin (sOf ρ x) => (fun j' : Fin 4 => if hj : j'.val < sOf ρ x then keyLetters κ
      (readerPos crd (sOf ρ x)) (readerCarrier ρ x) (fun o i => (KB).reader x (RV t r) (p 0) o i)
      (fun o => str _ o) (fun i => str _ i) ⟨j'.val, hj⟩ else 0) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) =
      keyLetters κ (readerPos crd (sOf ρ x)) (readerCarrier ρ x) (fun o i => (BMR x r t p) o i)
        (fun o => str _ o) (fun i => str _ i) := by
    funext j
    have hj4 : j.val % 4 = j.val := Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (sOf_le ρ x))
    have hlt : (⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4).val < sOf ρ x := by
      show j.val % 4 < sOf ρ x
      rw [hj4]; exact j.isLt
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt), hB]
    congr 1
    exact Fin.ext hj4
  rw [e]
  exact keyLetters_readOff κ (fun ys xs ys' xs' h₁ h₂ hp => readerPos_det crd _ _ ys xs ys' xs' h₁ h₂ hp) hpat hkey
    hincl

include hΨ hFc hinj in
/-- **The letter of the root is read off from its sector-blind matrix part at the tags** (the hypothesis `hread` of
`qM₀TableK_root`, whose plain letter `qKeyPlainML` at the root is the graded unit letter of this letter by
definition), when its nonzero entries satisfy the condition of the root (`hpat`) and every entry is the image of a
field element (`hincl`), the bit matrices and twists at the tags being those at the empty tag list. -/
theorem hread_root (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon .root), refs) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) =
      Btz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) =
      τz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p (Fin.last _)))
    (hpat : ∀ o i, blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
      (p (Fin.last _)) o i ≠ 0 → rootCond crd (str _ o) (str _ i))
    (hincl : ∀ o i, ∃ c', κ c' = blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
      (p (Fin.last _)) o i) :
    ReadOff κ (rootCond crd) (rootPos crd)
      (fun _ => keyLetters κ (rootPos crd) 0 (fun o i => (KB).root (p 0) o i) (fun o => str _ o)
        (fun i => str _ i) 0)
      (fun o i => blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => str _ o) (fun i => str _ i) := by
  have hB : (fun o i => (KB).root (p 0) o i) = fun o i => blindM (LF t) (Bt t) (τOf t)
      (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) o i := by
    funext o i
    show qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) (p 0) (p 0)
      o i = _
    rw [qRootBlk_blind ρ roleOf Φ σ' Pt Pg Fam live Bt τOf hΨ hFc hinj Btz τz refs h t p hBt hτ]
  have e : (fun _ : Fin 1 => keyLetters κ (rootPos crd) 0 (fun o i => (KB).root (p 0) o i) (fun o => str _ o)
      (fun i => str _ i) 0) = keyLetters κ (rootPos crd) 0 (fun o i => blindM (LF t) (Bt t) (τOf t)
        (Fin.castAdd T.letters (ρ.coupon .root), refs) (p 0) (p (Fin.last _)) o i) (fun o => str _ o)
        (fun i => str _ i) := by
    funext j
    rw [Subsingleton.elim j 0, hB]
  rw [e]
  exact keyLetters_readOff κ (fun ys xs ys' xs' h₁ h₂ hp => rootPos_det crd ys xs ys' xs' h₁ h₂ hp) hpat
    (keyedBy_one _ _ _ _ 0) hincl

include hΨ hFc hinj in
/-- **The letter of the counit is read off from its sector-blind matrix part at the tags** (the hypothesis `hread` of
`qM₀TableK_counit`), when its nonzero entries satisfy its guarded condition (`hpat`) and every entry is the image of a
field element (`hincl`), the law holds and the bit matrices and twists at the tags are those at the configuration of
the tag. -/
theorem hread_counit (par : Fin sd → ZMod 2) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q)
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (CV t refs, CV t refs, CV t refs)) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (p 0)
        (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (CV t refs, CV t refs, CV t refs)) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (p 0)
        (p (Fin.last _)))
    (hpat : ∀ o i, blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0)
      (p (Fin.last _)) o i ≠ 0 → tagTr (CV t refs) = 1 ∧ CounitCond crd (str _ o) (str _ i))
    (hincl : ∀ o i, ∃ c', κ c' = blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs)
      (p 0) (p (Fin.last _)) o i) :
    ReadOff κ (fun ys xs => tagTr (CV t refs) = 1 ∧ CounitCond crd ys xs) (counitPos crd)
      (fun _ => qKeyFrL κ crd par KB str .counitU (refConfig (List.ofFn t, List.ofFn t) refs).1
        (refConfig (List.ofFn t, List.ofFn t) refs).2.1 (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
      (fun o i => blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => str _ o) (fun i => str _ i) := by
  have hB : (fun o i => (KB).counit (CV t refs) (p 0) o i) = fun o i => blindM (LF t) (Bt t) (τOf t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) o i := by
    funext o i
    show qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) .counit
      (CV t refs, CV t refs, CV t refs) (p 0) o i = _
    rw [qCounitBlk_blind ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live Bt τOf hΨ hFc hinj Btz τz refs h t p q hlaw hBt hτ]
  have e : (fun _ : Fin 1 => qKeyFrL κ crd par KB str .counitU (refConfig (List.ofFn t, List.ofFn t) refs).1
      (refConfig (List.ofFn t, List.ofFn t) refs).2.1 (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0)) =
      keyLetters κ (counitPos crd) 0 (fun o i => blindM (LF t) (Bt t) (τOf t)
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) (p 0) (p (Fin.last _)) o i) (fun o => str _ o)
        (fun i => str _ i) := by
    funext j
    rw [Subsingleton.elim j 0, ← hB]
    rfl
  rw [e]
  exact keyLetters_readOff κ (fun ys xs ys' xs' h₁ h₂ hp => counitPos_det crd ys xs ys' xs' h₁.2 h₂.2 hp) hpat
    (keyedBy_one _ _ _ _ 0) hincl

end ReaderLink

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
