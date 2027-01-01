module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RecordLabels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRelation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddFrames

/-!
# The labelled strand matrices of the atoms of the compiled expression

See Lemma 17.27.

The slot matrices of the strand data are given at every label (`frL`, `plainML`); at a label they are slot matrices of
the strand data (`frAt`, `plainAt`), and an atom of the compiled expression at a tuple of tags and a label has the
strand matrix of the closed strand data at that label (`atomMatAt`), its slots read at the transitions of the ports at
that label (`xTrs`): an `A` at the transition of its tag, an `X` at the transition of its frame from the label of its
left face to its step by the tag (`trXL`, one transition per orientation and pair of labels, `trXv`; Lemma 17.27, the
readers of a typed `X` act at the transitions of its frame). The labels
step across a wire by a permutation of the labels (Lemma 17.27): across a tag by the action of its transition
(`tagSteps`), across a line by the permutation of the line (`lineR`). **The labelled strand matrix**
of an atom at a tuple of tags and two label paths is its strand
matrix at the label of its left face where the law of the configurations at these steps (`fibreLaw`) takes the input
path to the output path, and zero elsewhere (`compiledML`); these are labelled tables of the compiled atoms
(`compiledTables`).

Labelled frames with reflections of one compiled atom in graded frames on supports follow from the reading of its
labelled strand matrix at every pair of label paths and from two conditions at the pairs allowed by the law: every
nonzero entry of its strand matrix at the label of the left face has its output tuple supported along the output path
and its input tuple supported along the input path (`compiledFramesL`). The second is the vanishing of the labelled
strand matrix at every input tuple outside the supports (`compiledML_kill`).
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

section Atoms

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- The slot matrices at a label. -/
abbrev frAt (l : J₀) :
    Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → Matrix (Fin n) (Fin n) Lp.K :=
  fun sl v v' v'' => frL sl v v' v'' l

/-- The reader slot matrices at a label. -/
abbrev frRAt (l : J₀) : Slot N T.letters T.signature.coupons → Fin d → G → Matrix (Fin n) (Fin n) Lp.K :=
  fun sl v h => frRL sl v h l

/-- The shifts of the slot letters at a label. -/
abbrev frShAt (l : J₀) : Slot N T.letters T.signature.coupons → Config d → ZMod 2 :=
  fun sl τ => frSh sl τ l

/-- The fixed slot letters at a label. -/
abbrev plainAt (l : J₀) : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K :=
  fun sl => plainML sl l

/-- **The steps of the labels across the tags**: the actions of their transitions, as permutations of the labels. -/
abbrev tagSteps (tagTr : Fin d → G) : Fin d → Equiv.Perm J₀ := fun i => MulAction.toPerm (tagTr i)

/-- The tag step acts on labels as the tag transport. -/
@[simp] theorem tagSteps_smul (i : Fin d) (x : J₀) : (tagSteps tagTr i : Equiv.Perm J₀) • x = tagTr i • x := rfl

/-- **The transition of an `X` port** of orientation `o` at the label `l` of its left face, read by the tag `v`: the
transition of the frame of the letter from `l` to the step of `l` by the tag. -/
abbrev trXv (o : Bool) (l : J₀) (v : Fin d) : G := trXL o l (tagTr v • l)

/-- **The transitions of the slots of the roles at the label `l` of the left face of an atom** (Lemma 17.27): an `A`
port and a line at the transitions of their tags, an `X` port at the transition of its frame from the label of its
left face (`trXv`). The second output of a cup and the second input of a cap have the step of `l` by the first tag on
their left, the `X` after the line of a leaf or an exchange the step of `l` by the line. -/
abbrev xTrs (l : J₀) : SlotKey N → Config d → G × G × G
  | .split o, τ => (trXv tagTr trXL o l τ.1, trXv tagTr trXL o l τ.2.1, tagTr τ.2.2)
  | .cup o, τ => (tagTr τ.1, trXv tagTr trXL o l τ.2.1, trXv tagTr trXL (!o) (tagTr τ.2.1 • l) τ.2.2)
  | .cap o, τ => (trXv tagTr trXL o l τ.1, trXv tagTr trXL (!o) (tagTr τ.1 • l) τ.2.1, tagTr τ.2.2)
  | .edge o, τ => (trXv tagTr trXL o l τ.1, trXv tagTr trXL o l τ.2.1, tagTr τ.2.2)
  | .oddF _ o, τ => (tagTr τ.1, trXv tagTr trXL o l τ.2.1, tagTr τ.2.2)
  | .leaf r o, τ => (trXv tagTr trXL o (lineR (r, o) • l) τ.1, tagTr τ.2.1, tagTr τ.2.2)
  | .exch ℓ o, τ => (trXv tagTr trXL o (lineR ℓ • l) τ.1, trXv tagTr trXL o l τ.2.1, tagTr τ.2.2)
  | _, τ => (tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2)

/-- The transitions of the slots of a role at the configuration of a tuple of tags and the label of its left face. -/
abbrev cfgTrX (k : SlotKey N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) : G × G × G :=
  xTrs tagTr lineR trXL l k (refConfig (List.ofFn t, List.ofFn t) refs)

/-- The `i`-th transition of `cfgTrX`, as a function of the tuple of tags and the label of the left face. -/
abbrev cfgTrXAt (k : SlotKey N) (i : Fin 3) {kt : ℕ} (refs : TagRefs) : (Fin kt → Fin d) → J₀ → G :=
  fun t l => match i with
    | 0 => (cfgTrX tagTr lineR trXL k t refs l).1
    | 1 => (cfgTrX tagTr lineR trXL k t refs l).2.1
    | 2 => (cfgTrX tagTr lineR trXL k t refs l).2.2

/-- **The strand matrix of an atom at a tuple of tags and a label**: the closed strand data at the slot matrices of
the label, the slots read at the transitions of the ports at the label. -/
def atomMatAt {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K :=
  atomMat (sOf ρ) (matWithReaders (sOf ρ) (couponLC ρ roleOf (D := d)) (readerLC ρ (D := d))
    (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
    (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l)
        σc) par) (List.ofFn t, List.ofFn t) a

open Classical in
/-- **The labelled strand matrix of an atom of the compiled expression** at a tuple of tags and two label paths: its
strand matrix at the label of its left face where the law of the configurations takes the input path to the output
path, zero elsewhere. -/
def compiledML {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K :=
  if fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q then
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a
  else 0

/-- The labelled strand matrix of an atom is the compiled one along label paths satisfying the law. -/
theorem compiledML_of_law {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    {p : Path J₀ ((withReaders T.signature).input a.1)} {q : Path J₀ ((withReaders T.signature).output a.1)}
    (h : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q) :
    compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q =
      atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a := by
  classical
  unfold compiledML
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Along paths not satisfying the law, the labelled strand matrix vanishes. -/
theorem compiledML_of_not {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    {p : Path J₀ ((withReaders T.signature).input a.1)} {q : Path J₀ ((withReaders T.signature).output a.1)}
    (h : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q) :
    compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q = 0 := by
  classical
  unfold compiledML
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

end Atoms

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

/-- **The labelled strand matrix vanishes at every input tuple outside the supports along its input path** when the
strand matrix at the label of the left face does so at the pairs of label paths allowed by the law. -/
theorem compiledML_kill {kt : ℕ} (sp : ∀ y (_ _ : J₀), G → (Fin (sOf ρ y) → Fin n) → Prop)
    (a : RefAtom (withReaders T.signature))
    (hkill : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) sp) _ p c)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)) (y c)
    (h : (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ y c ≠ 0) :
    suppW (grSuppOn crd (sOf ρ) sp) _ p c := by
  classical
  by_cases hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q
  · rw [compiledML_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl] at h
    exact hkill t p q hl y c h
  · rw [compiledML_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl] at h
    exact absurd (by rw [Matrix.map_apply, Matrix.zero_apply, map_zero]) h

/-- **Labelled frames with reflections of one atom of the compiled expression** in graded frames on supports
Section 17: the reading of its labelled strand matrix at every pair of label paths with common end
labels, and, at the pairs allowed by the law, the output tuple of every nonzero entry of its strand matrix at the
label of the left face supported along the output path and its input tuple along the input path. -/
def compiledFramesL {kt : ℕ} (a : RefAtom (withReaders T.signature)) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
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
        (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q).map κ *
          wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders T.signature).input a.1) p =
        fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
    (hout : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) Fr.sp) _ q y)
    (hkill : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q → ∀ y c,
        (atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a).map κ y c ≠ 0 →
          suppW (grSuppOn crd (sOf ρ) Fr.sp) _ p c) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ {a} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) :=
  gradedAtomFramesOnL Fr hσ legs idx (fun b hb i => by obtain rfl := Set.mem_singleton_iff.1 hb; exact hidx i)
    Ψ Gm hG hdec
    (fun t b hb p q h => by obtain rfl := Set.mem_singleton_iff.1 hb; exact hform t p q h)
    (fun t b hb p q _ y c hne _ => by
      classical
      obtain rfl := Set.mem_singleton_iff.1 hb
      by_cases hl : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) b p = some q
      · rw [compiledML_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t b hl] at hne
        exact hout t p q hl y c hne
      · rw [compiledML_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t b hl] at hne
        exact absurd (map_zero κ) hne)
    (fun t b hb p q _ y c hne _ => by
      obtain rfl := Set.mem_singleton_iff.1 hb
      exact compiledML_kill ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par Fr.sp b hkill t p q y c hne)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
