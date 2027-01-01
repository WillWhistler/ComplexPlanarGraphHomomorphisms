module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainBlockL

/-!
# Labelled frames of all atoms of the compiled expression, the plain roles read at their tags

See Section 17. With the plain roles read at their tags and at
the labels of their faces, the labelled strand matrices of the compiled atoms are `compiledMLP`. Away from the plain
roles they are those of `compiledML`, so the labelled frames of the guarded roles, the root, the counit and the readers
carry over (`AtomFramesL.congrM`, `compiledMLP_eq`). The plain roles have their own labelled frames (`swapFramesL`,
`blockFramesL`) from the conditions collected in `PlainCondsL` (`plainFramesL`); there a line has one
coordinate at each label of its left face (`cL`), so the coordinates of a line at distinct pairs of labels may lie in
disjoint supports. Together they give labelled frames with reflections of all atoms of the compiled expression
(`compiledFramesOfCondsLP`).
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

/-- **The conditions of the role atoms on a smaller set.** -/
theorem RoleCondsL.mono {S S' : Set (RefAtom (withReaders T.signature))} (hS : S' ⊆ S) {kt : ℕ}
    {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)} {legs : RefAtom (withReaders T.signature) → ℕ}
    {idx : ∀ a, Fin (legs a) → ℕ}
    {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
    (H : RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ) :
    RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S' kt Fr legs idx Ψ where
  form k refs hk h := H.form k refs hk (hS h)
  idx_lt k refs h := H.idx_lt k refs (hS h)
  copyOut refs h := H.copyOut refs (hS h)
  copyKill refs h := H.copyKill refs (hS h)
  splitOut o refs h := H.splitOut o refs (hS h)
  splitKill o refs h := H.splitKill o refs (hS h)
  cupOut o refs h := H.cupOut o refs (hS h)
  cupKill o refs h := H.cupKill o refs (hS h)
  edgeOut o refs h := H.edgeOut o refs (hS h)
  edgeKill o refs h := H.edgeKill o refs (hS h)
  capKill o refs h := H.capKill o refs (hS h)
  evenFieldOut r refs h := H.evenFieldOut r refs (hS h)
  evenFieldKill r refs h := H.evenFieldKill r refs (hS h)
  oddFieldOut r o refs h := H.oddFieldOut r o refs (hS h)
  oddFieldKill r o refs h := H.oddFieldKill r o refs (hS h)
  oddLeafKill r o refs h := H.oddLeafKill r o refs (hS h)
  exchOut ℓ o refs h := H.exchOut ℓ o refs (hS h)
  exchKill ℓ o refs h := H.exchKill ℓ o refs (hS h)
  rootTr := H.rootTr
  rootUnit := H.rootUnit
  counitKill refs h := H.counitKill refs (hS h)

/-- **The conditions of the plain role atoms of a set of atoms for labelled frames with
reflections** (Lemmas 17.27 and 17.19): at every plain role atom of the set, the reading of its
labelled strand matrix and the positions of
its code legs below the number of tags; the reader letters of the lines at every label supported at their transitions,
the grade reader letters of `A` on the diagonal of the transition of their tag; the letters of the swaps and the blocks
keeping the transitions of their strands; at every label the cup of every line with entries
only at the coordinate of the line at that label (`cL`), supported between the label and its image under the permutation
of the line; and the supports of the index tuples of the nonzero entries of the programs at the labels of the left
faces, the lines created by a block at the coordinates of their labels. -/
structure PlainCondsL (S : Set (RefAtom (withReaders T.signature))) (kt : ℕ)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) (legs : RefAtom (withReaders T.signature) → ℕ)
    (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    Prop where
  form : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true → (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon k), refs) (kt := kt) Fr legs idx Ψ
  idx_lt : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true →
    (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt
  lineReaders : ∀ (m : LineLetter N) (l : J₀) j v h, h ≠ 1 →
    frRL (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v h l = 0
  aReaders : ∀ (l : J₀) j v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l = 0
  swapKeep : ∀ (ℓ ℓ' : LineLetter N) (l : J₀), KeepLetter crd (plainML (.swap ℓ ℓ') l)
  blockKeep : ∀ (w : W) (l : J₀) j, KeepLetter crd (plainML (.blockA (ρ.coupon (.block w)) j) l)
  lineCup : ∀ (l : J₀) ℓ y x, plainML (.lineCup ℓ) l y x ≠ 0 →
    [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l)
  lineSupp : ∀ ℓ (l : J₀), grSuppOn crd (sOf ρ) Fr.sp (ρ.letter (CompiledLetter.ofLine ℓ)) l (lineR ℓ l) (cL ℓ l)
  swapOut : ∀ (ℓ ℓ' : LineLetter N) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) ∈ S →
    LOutTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ')) (ρ.letter (CompiledLetter.ofLine ℓ)) (fun _ => 1) (fun _ => 1)
  swapKill : ∀ (ℓ ℓ' : LineLetter N) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) ∈ S →
    LKillTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (CompiledLetter.ofLine ℓ')) (fun _ => 1) (fun _ => 1)
  blockOut : ∀ (w : W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) ∈ S →
    ∀ (t : Fin kt → Fin d) (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ((pairsFrom lineR l (ρ.words w)).flatMap
            (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) ++
          digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι')) xs) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι'
  blockKill : ∀ (w : W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) ∈ S →
    ∀ (t : Fin kt → Fin d) (l : J₀) (ι : Fin (sOf ρ (ρ.letter .even)) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ys (digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι))) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  {Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a)))}
  {cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)))}

/-- **Labelled frames with reflections of the plain role atoms of a set read at their tags**, by cases on the plain
role. -/
def plainFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (H : PlainCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ
        cL)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a)) :
    ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true → (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
      AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
        {(Fin.castAdd T.letters (ρ.coupon k), refs)} kt
        (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
        (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B)
  | .swap ℓ ℓ', refs, hk, h => swapFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj ℓ ℓ' refs
      Fr hσ legs
      idx (H.idx_lt _ refs hk h) Ψ Gm hG hdec (H.form _ refs hk h) H.lineReaders (H.swapKeep ℓ ℓ')
      (H.swapOut ℓ ℓ' refs h) (H.swapKill ℓ ℓ' refs h)
  | .block w, refs, hk, h => blockFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj w refs Fr hσ
      legs idx
      (H.idx_lt _ refs hk h) Ψ Gm hG hdec (H.form _ refs hk h) H.aReaders (H.blockKeep w) cL H.lineCup H.lineSupp
      (H.blockOut w refs h) (H.blockKill w refs h)
  | .root, _, hk, _ | .copy, _, hk, _ | .counit, _, hk, _ | .split _, _, hk, _ | .cup _, _, hk, _
  | .edge _, _, hk, _ | .cap _, _, hk, _ | .evenField _, _, hk, _ | .oddField _ _, _, hk, _
  | .oddLeaf _ _, _, hk, _ | .exch _ _, _, hk, _ => absurd hk (by simp [isPlain])

/-- A reader atom is not the coupon of a plain role. -/
theorem notPlainAtom_reader (x : Fin T.letters) (r : TagRefs) :
    NotPlainAtom roleOf (Fin.natAdd T.signature.coupons x, r) := by
  intro c hc
  exact absurd (congrArg Fin.val hc) (by simp; omega)

/-- The coupon of a role that is not plain is not the coupon of a plain role. -/
theorem notPlainAtom_coupon (hinj : ∀ k, roleOf (ρ.coupon k) = k) {k : CompiledRole N W} (hk : isPlain k = false)
    (r : TagRefs) : NotPlainAtom roleOf (Fin.castAdd T.letters (ρ.coupon k), r) := by
  intro c hc
  rw [← Fin.castAdd_injective _ _ hc, hinj]
  exact hk

/-- **Labelled frames with reflections of the role atoms of a set read at their tags**: the plain roles from their
conditions, the other roles from theirs through the labelled strand matrices of the programs. -/
def roleFramesLP (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (H : RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    (HP : PlainCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ
        cL)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a)) (k : CompiledRole N W) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon k), refs)} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) :=
  if hk : isPlain k = true then plainFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj HP hσ hG
      hdec k refs hk h
  else
    have hk' : isPlain k = false := by simpa using hk
    (roleFramesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj
      (H.mono ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (S' := {a | a ∈ S ∧ NotPlainAtom roleOf a})
        fun _ ha => by exact ha.1)
      hσ hG hdec (fun k' refs' hk'' h' => absurd (h'.2 _ rfl) (by rw [hinj, hk'']; simp)) k refs
        ⟨h, notPlainAtom_coupon ρ roleOf hinj hk' refs⟩).congrM
      fun t a ha => by
        obtain rfl := Set.mem_singleton_iff.1 ha
        exact (compiledMLP_eq ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t _
          (notPlainAtom_coupon ρ roleOf hinj hk' refs)).symm

end Conds

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
