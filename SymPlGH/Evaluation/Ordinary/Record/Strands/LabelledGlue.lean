module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledReaders
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FramesGlue

/-!
# Labelled frames of all atoms of the compiled expression

See Section 17. Every atom of the compiled expression is the
coupon of a role with its references or the reader of a sort letter at its tag (`compiledOpsS_read_sort`). So labelled
frames with reflections of the role atoms and of the reader atoms of the compiled expression give labelled frames with
reflections of all its atoms (`compiledAtomFramesL`, `compiledFramesAllL`).

For the labelled strand matrices of the compiled atoms (`compiledML`), the conditions of the role atoms of a set of
atoms are collected in `RoleCondsL`: the reading of the labelled strand matrices in the graded frames, the positions
of the code legs below the number of tags, the supports of the nonzero entries of the programs of the guarded roles at
the labels of the left faces (an `X` at the transition of its frame), and the unit letter at the identity transition
with the unit supported at every label. The conditions of the reader atoms are collected in `ReaderCondsL`: the
reading, the positions of the code legs, the letters of the readers on the diagonal of one transition at every label
and tag value, stepping the label as the tag does, and the supports of the nonzero entries of their matrices there.
The labelled frames of the role atoms follow by cases on the role (`roleFramesL`), the plain roles carrying their own
labelled frames; and those of the reader atoms follow from the reader conditions (`readerFramesAllL`).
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

section Compiled

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {d : ℕ} [NeZero d] {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {σ : Lp.K →+* Lp.K} {kt : ℕ}
  {M : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K}
  {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}

end Compiled

section Conds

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

/-- **The conditions of the role atoms of a set of atoms for labelled frames with reflections** (Lemma 17.19): at
every role atom of the set, the positions of its code legs below the number of tags and, at the roles other than the
plain ones (which are read at their faces, `PlainCondsL`), the reading of its labelled strand matrix in the graded
frames; at the guarded roles, the supports of the nonzero entries of their programs at the labels of the left faces,
letter by letter at the transitions of their ports (an `A` and a line at those of their tags, an `X` at that of its
frame); and the unit letter at the identity transition at every label, with the unit supported at every label. -/
structure RoleCondsL (S : Set (RefAtom (withReaders T.signature))) (kt : ℕ)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (legs : RefAtom (withReaders T.signature) → ℕ)
    (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ) : Prop where
  form : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = false →
    (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon k), refs) (kt := kt) Fr legs idx Ψ
  idx_lt : ∀ (k : CompiledRole N W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
    ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt
  copyOut : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .copy), refs) ∈ S →
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .copy (kt := kt) refs Fr (ρ.letter .even)
      (ρ.letter .even) (cfgTrAt tagTr 1 refs) (cfgTrAt tagTr 2 refs)
  copyKill : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .copy), refs) ∈ S →
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .copy (kt := kt) refs Fr (ρ.letter .even)
      (cfgTrAt tagTr 0 refs)
  splitOut : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.split o)), refs) ∈ S →
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split o) (kt := kt) refs Fr (ρ.letter
        (.odd o))
      (ρ.letter .even) (cfgTrXAt tagTr lineR trXL (.split o) 1 refs) (cfgTrXAt tagTr lineR trXL (.split o) 2 refs)
  splitKill : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.split o)), refs) ∈ S →
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.split o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (cfgTrXAt tagTr lineR trXL (.split o) 0 refs)
  cupOut : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs) ∈ S →
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup o) (kt := kt) refs Fr (ρ.letter
        (.odd o))
      (ρ.letter (.odd (!o))) (cfgTrXAt tagTr lineR trXL (.cup o) 1 refs) (cfgTrXAt tagTr lineR trXL (.cup o) 2 refs)
  cupKill : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs) ∈ S →
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cup o) (kt := kt) refs Fr (ρ.letter
        .even)
      (cfgTrXAt tagTr lineR trXL (.cup o) 0 refs)
  edgeOut : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs) ∈ S →
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge o) (kt := kt) refs Fr (ρ.letter
        (.odd o))
      (cfgTrXAt tagTr lineR trXL (.edge o) 1 refs)
  edgeKill : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs) ∈ S →
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.edge o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (cfgTrXAt tagTr lineR trXL (.edge o) 0 refs)
  capKill : ∀ (o : Bool) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.cap o)), refs) ∈ S →
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.cap o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (ρ.letter (.odd (!o))) (cfgTrXAt tagTr lineR trXL (.cap o) 0 refs)
        (cfgTrXAt tagTr lineR trXL (.cap o) 1 refs)
  evenFieldOut : ∀ (r : Fin N) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) ∈ S →
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.evenField r) (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 1 refs)
  evenFieldKill : ∀ (r : Fin N) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) ∈ S →
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.evenField r) (kt := kt) refs Fr
      (ρ.letter (.line r false)) (ρ.letter .even) (fun _ _ => 1) (cfgTrAt tagTr 0 refs)
  oddFieldOut : ∀ (r : Fin N) (o : Bool) (refs : TagRefs),
    (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs) ∈ S →
    LOutOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (cfgTrXAt tagTr lineR trXL (.oddF r o) 1 refs)
  oddFieldKill : ∀ (r : Fin N) (o : Bool) (refs : TagRefs),
    (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs) ∈ S →
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddField r o) (kt := kt) refs Fr
      (ρ.letter (.line r (!o))) (ρ.letter .even) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.oddF r o) 0 refs)
  oddLeafKill : ∀ (r : Fin N) (o : Bool) (refs : TagRefs),
    (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs) ∈ S →
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.oddLeaf r o) (kt := kt) refs Fr
      (ρ.letter (.line r o)) (ρ.letter (.odd o)) (fun _ _ => 1) (cfgTrXAt tagTr lineR trXL (.leaf r o) 0 refs)
  exchOut : ∀ (ℓ : LineLetter N) (o : Bool) (refs : TagRefs),
    (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o)), refs) ∈ S →
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ o) (kt := kt) refs Fr
      (ρ.letter (.odd o)) (ρ.letter (CompiledLetter.ofLine ℓ)) (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 1 refs)
        (fun _ _ => 1)
  exchKill : ∀ (ℓ : LineLetter N) (o : Bool) (refs : TagRefs),
    (Fin.castAdd T.letters (ρ.coupon (.exch ℓ o)), refs) ∈ S →
    LKillTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.exch ℓ o) (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (.odd o)) (fun _ _ => 1)
        (cfgTrXAt tagTr lineR trXL (.exch ℓ o) 0 refs)
  rootTr : ∀ l : J₀, TrLetter crd (plainML .rootU l) 1 1
  rootUnit : ∀ (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n),
    κ (kern par [.cup 0 (plainML .rootU l)] (digits (sOf ρ) (ρ.letter .even) (trCoord crd 1 ι')) []) ≠ 0 →
      Fr.sp (ρ.letter .even) l l 1 ι'
  counitKill : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S →
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .counit (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 0 refs)

/-- **The conditions of the reader atoms of a set of atoms for labelled frames with reflections** (Lemma 17.27): at
every reader atom of the set, the reading of its labelled strand matrix in the graded frames, the positions of its code
legs below the number of tags, its letters at every label and tag value on the diagonal of one transition stepping the
label as the tag does (on `A` the transition of the tag; on a typed `X` the transition of the coordinates of the
frame), and at every label the index tuples of every nonzero entry of the tensor product of its matrices at that
transition in the support at the label and its step by the tag. -/
structure ReaderCondsL (S : Set (RefAtom (withReaders T.signature))) (kt : ℕ)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (legs : RefAtom (withReaders T.signature) → ℕ)
    (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ) : Prop where
  form : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) (kt := kt) Fr legs idx Ψ
  idx_lt : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
    ∀ i, idx (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) i < kt
  diag : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
    ∀ (l : J₀) (v : Fin d), ∃ h : G, h • l = tagTr v • l ∧
      ∀ j h', h' ≠ h → frRL (.reader (ρ.letter x) j) v h' l = 0
  supp : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
    ∀ (t : Fin kt → Fin d) (l : J₀) (h : G) (ι' ι : Fin (sOf ρ (ρ.letter x)) → Fin n),
      (∀ j h', h' ≠ h → frRL (.reader (ρ.letter x) j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h' l =
        0) →
      tensorIdx (readerMatsAt ρ (frRAt frRL l) κ (ρ.letter x)
        (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) h) ι' ι ≠ 0 →
      Fr.sp (ρ.letter x) l ((cfgTr tagTr t (readerRefs t₀)).1 • l) h ι' ∧
        Fr.sp (ρ.letter x) l ((cfgTr tagTr t (readerRefs t₀)).1 • l) h ι

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  {Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a)))}

/-- **Labelled frames with reflections of the role atoms of a set** (Lemma 17.19), by cases on the role: the
guarded roles, the root and the counit from their conditions, the plain roles from their own labelled frames. -/
def roleFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (H : RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (Fplain : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true →
      (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
      AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
        {(Fin.castAdd T.letters (ρ.coupon k), refs)} kt
        (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
        (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B)) :
    ∀ (k : CompiledRole N W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
      AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
        {(Fin.castAdd T.letters (ρ.coupon k), refs)} kt
        (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
        (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B)
  | .root, refs, h => rootFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj refs Fr hσ legs idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) H.rootTr H.rootUnit
  | .copy, refs, h => copyFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj refs Fr hσ legs idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.copyOut refs h) (H.copyKill refs h)
  | .counit, refs, h => counitFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj refs Fr hσ legs
      idx (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.counitKill refs h)
  | .split o, refs, h => splitFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par o hinj refs Fr hσ
      legs idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.splitOut o refs h) (H.splitKill o refs h)
  | .cup o, refs, h => cupFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par o hinj refs Fr hσ legs idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.cupOut o refs h) (H.cupKill o refs h)
  | .edge o, refs, h => edgeFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par o hinj refs Fr hσ legs
      idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.edgeOut o refs h) (H.edgeKill o refs h)
  | .cap o, refs, h => capFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par o hinj refs Fr hσ legs idx
      (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.capKill o refs h)
  | .evenField r, refs, h => evenFieldFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r refs
      Fr hσ
      legs idx (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.evenFieldOut r refs h)
      (H.evenFieldKill r refs h)
  | .oddField r o, refs, h => oddFieldFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par r o hinj refs
      Fr hσ
      legs idx (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.oddFieldOut r o refs h)
      (H.oddFieldKill r o refs h)
  | .oddLeaf r o, refs, h => oddLeafFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par r o hinj refs
      Fr hσ
      legs idx (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.oddLeafKill r o refs h)
  | .exch ℓ o, refs, h => exchFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par ℓ o hinj refs Fr
      hσ legs idx (H.idx_lt _ refs h) Ψ Gm hG hdec (H.form _ refs rfl h) (H.exchOut ℓ o refs h)
      (H.exchKill ℓ o refs h)
  | .swap ℓ ℓ', refs, h => Fplain (.swap ℓ ℓ') refs rfl h
  | .block w, refs, h => Fplain (.block w) refs rfl h

/-- **Labelled frames with reflections of the reader atoms of the sort letters of a set** (Lemma 17.27) from their
conditions. -/
def readerFramesAllL
    (H : ReaderCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (x : CompiledLetter N) (t₀ : ℕ) (hx : IsSortT ρ (ρ.letter x))
    (h : (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀)} kt
      (compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) :=
  readerFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (ρ.letter x) (sOf_pos ρ _) hx t₀ Fr
    hσ legs idx (H.idx_lt x t₀ h) Ψ Gm hG hdec (H.form x t₀ h) (H.diag x t₀ h) (H.supp x t₀ h)

end Conds

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
