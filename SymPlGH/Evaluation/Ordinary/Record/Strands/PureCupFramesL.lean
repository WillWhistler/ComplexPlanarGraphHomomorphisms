module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledReading

/-!
# The labelled frames of the pure cups

See Lemma 17.27.

The pure cup of a letter `x` reads the labels of its faces. At the outer label `l` and the inner label `m` it is the
pure cup over the **cup support at `(l, m)`** (`CupSuppL`): the tuples `ι` at the grade `h` such that `x` is supported
at `(m, l)` with `ι` and `x*` at `(l, m)` with the reversed tuple at the grade `h⁻¹` (`pureCupMatL`). The relation of
the pure cup to the fibre cup in the graded frames is its form (`PureCupFormL`): at the labels `(l, m, l)` the graded
frames of `x*` at `(l, m)` and of `x` at `(m, l)` are dual under the fibre cup. With it the pure cups have labelled
frames with reflections (`pureCupFramesOnL`): the pure cup at `(l, m)` reaches only coordinates supported along the
label path `(l, m, l)` (`pureCupL_trOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix BigOperators

namespace Ribbon

section Support

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} {G : Type} [_root_.Group G] {k : ℕ} (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop)

/-- **The support of the pure cup at the outer label `l` and the inner label `m`**: the index tuples `ι` at the grade
`h` such that `x` is supported at `(m, l)` with `ι` and the dual letter at `(l, m)` with the reversed tuple at the
grade `h⁻¹`. -/
def CupSuppL (l m : J₀) (x : CompiledLetter N) (h : G) (ι : Fin (s (ρ.letter x)) → Fin k) : Prop :=
  sp (ρ.letter x) m l h ι ∧ sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι ∘ cupRevIdx ρ s hsd x)

variable [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {K : Type} [CommRing K]

/-- **The pure cup of a letter at the outer label `l` and the inner label `m`**: the pure cup over the cup support at
`(l, m)`. -/
def pureCupMatL (x : CompiledLetter N) (l m : J₀) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) K :=
  pureCupMat ρ s hsd (CupSuppL ρ s hsd sp l m) crd x

end Support

/-! ## The labelled frames of the pure cups -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (Fr : GradedFramesOn Φ (someL σ') G k s)

/-- **The form of the pure cups** (Lemma 17.27: the dual basis on a reversed wire): at the labels `(l, m, l)` the pure
cup at `(l, m)` read against the graded frames of `x*` at `(l, m)` and of `x` at `(m, l)` is the fibre block of the
letter cup. -/
def PureCupFormL : Prop :=
  ∀ (x : CompiledLetter N) (l m : J₀),
    (wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]
        ![l, m, l])ᴴ * (pureCupMatL ρ s hsd Fr.sp crd (K := P.K) x l m).map κ =
      fibreBlkΨ Φ (someL σ') (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
        (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (cupFamily ρ Φ σ' LB) x (atLabel l)
        ![l, m, l]

variable {ρ Φ σ' LB κ s hsd crd Fr}

/-- **The form of the pure cups at every pair of label paths with common end labels.** -/
theorem pureCupL_form (hform : PureCupFormL ρ Φ σ' LB κ s hsd crd Fr) (x : CompiledLetter N)
    (p : Path J₀ ([] : List (Fin T.letters))) (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (hpq : EndsAgree p q) :
    (wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] q)ᴴ *
        (pureCupMatL ρ s hsd Fr.sp crd (K := P.K) x (p 0) (q 1)).map κ *
        wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) ([] : List (Fin T.letters)) p =
      fibreBlkΨ Φ (someL σ') (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
        (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (cupFamily ρ Φ σ' LB) x p q := by
  obtain ⟨l, rfl⟩ : ∃ l, p = atLabel l := ⟨p 0, funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, q = ![l, m, l] := ⟨q 1, funext fun i => by
    fin_cases i
    · exact hpq.1
    · rfl
    · exact hpq.2⟩
  show _ * _ * 1 = _
  rw [Matrix.mul_one]
  exact hform x l m

/-- **The output coordinates of the pure cup at `(l, m)` are supported along the label path `(l, m, l)`.** -/
theorem pureCupL_trOut (x : CompiledLetter N) (p : Path J₀ ([] : List (Fin T.letters)))
    (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (hpq : EndsAgree p q)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters)))
    (hne : (pureCupMatL ρ s hsd Fr.sp crd (K := P.K) x (p 0) (q 1)).map κ y c ≠ 0) :
    suppW (grSuppOn crd s Fr.sp) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] q y := by
  have hne' : pureCupMatL ρ s hsd Fr.sp crd (K := P.K) x (p 0) (q 1) y c ≠ 0 :=
    fun h0 => hne (by rw [Matrix.map_apply, h0, map_zero])
  obtain ⟨g, ix, ⟨hx, hxs⟩, h1, h2⟩ := pureCupMat_ne_zero hne'
  have h0 : q 0 = p 0 := hpq.1
  have h2' : q (Fin.succ (Fin.succ 0)) = p 0 := hpq.2
  refine ⟨⟨g⁻¹, ix ∘ cupRevIdx ρ s hsd x, ?_, h2.symm⟩, ⟨g, ix, ?_, h1.symm⟩, trivial⟩
  · rw [h0]
    exact hxs
  · show Fr.sp (ρ.letter x) (q (Fin.succ 0)) (q (Fin.succ (Fin.succ 0))) g ix
    rw [h2']
    exact hx

variable (ρ Φ σ' LB κ s hsd crd Fr)

/-- **Labelled frames with reflections of the pure cups** (Lemma 17.27): from their form (`PureCupFormL`) in graded
frames on supports. The map of the cup of `x` is the letter cup `LB.cupF x`, without code legs. -/
def pureCupFramesOnL (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))
    (hform : PureCupFormL ρ Φ σ' LB κ s hsd crd Fr) (kt : ℕ) :
    AtomFramesL Φ C σ' P κ e s σ (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) Set.univ kt
      (fun _ x p q => pureCupMatL ρ s hsd Fr.sp crd (K := P.K) x (p 0) (q 1))
      (grFrame Φ (someL σ') crd s Fr.gr Fr.B) :=
  gradedAtomFramesOnL Fr hσ (fun _ => 0) (fun _ i => i.elim0) (fun _ _ i => i.elim0)
    (fun y _ => cupFamily ρ Φ σ' LB y)
    (fun y => ofEquiv (Equiv.prodUnique (Index F.dim (ofList (someL σ')
      [ρ.letter (CompiledLetter.dualL y), ρ.letter y])) Unit).symm * LB.cupF y)
    (fun y => (LB.cupF_real y).comp ((RReal.of_diagram (F := F) (.adjoint (.unitR _))).congr (ofEquiv_adj _)))
    (fun y => legDecomp_noLeg (C := C) (LB.cupF_real y))
    (fun _ x _ p q hpq => pureCupL_form hform x p q hpq)
    (fun _ x _ p q hpq y c hne _ => pureCupL_trOut x p q hpq y c hne)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
