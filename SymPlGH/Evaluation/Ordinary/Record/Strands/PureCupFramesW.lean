module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupTuples
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The signed pure cups and their labelled frames

See Lemma 17.27.

A **signed pure cup** (`pureCupMatLW`) is the pure cup of a letter with the entry at an output strand coordinate `y`
multiplied by a weight `w x l m y`; at the weight one it is the pure cup (`pureCupMatLW_one`). Its form in graded
frames (`PureCupFormLW`) is the form of the pure cups with the signed pure cup (`pureCupFormLW_one`), and it gives
labelled frames with reflections as the pure cup does (`pureCupFramesOnLW`): the weight does not change the support.

In frames on index tuples, a weight `wc` on the coordinates of the letter leg reads as a weight on the strand
coordinates (`tupW`, `tupW_tupCoord`), and the signed form holds when the fibre cup of every letter is the weight of
the coordinate of the letter leg exactly at the pairs of coordinates of inverse grades and reversed tuples
(`pureCupFormLW_of_tuples`; of type Q: `QTuplesF.pureCupFormFW`, `QTuplesF.pureCupFramesFW`, `QTuplesF.capFramesFW`).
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
  [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {K : Type} [CommRing K]
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)

/-- **The signed pure cup of a letter at the outer label `l` and the inner label `m`**: the pure cup at `(l, m)` with
the entry at an output strand coordinate `y` multiplied by the weight `w x l m y`. -/
def pureCupMatLW (x : CompiledLetter N) (l m : J₀) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) K :=
  Matrix.of fun y c => w x l m y * pureCupMatL ρ s hsd sp crd (K := K) x l m y c

end Support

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
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → P.K)

/-- **The form of the signed pure cups** (Lemma 17.27; the cup of `A` is the coproduct of a unit): at the
labels `(l, m, l)` the signed pure cup at `(l, m)` read against the graded frames of `x*` at `(l, m)` and of `x` at
`(m, l)` is the fibre block of the letter cup. -/
def PureCupFormLW : Prop :=
  ∀ (x : CompiledLetter N) (l m : J₀),
    (wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]
        ![l, m, l])ᴴ * (pureCupMatLW ρ s hsd Fr.sp crd w x l m).map κ =
      fibreBlkΨ Φ (someL σ') (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
        (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (cupFamily ρ Φ σ' LB) x (atLabel l)
        ![l, m, l]

variable {ρ Φ σ' LB κ s hsd crd Fr w}

/-- **The form of the signed pure cups at every pair of label paths with common end labels.** -/
theorem pureCupLW_form (hform : PureCupFormLW ρ Φ σ' LB κ s hsd crd Fr w) (x : CompiledLetter N)
    (p : Path J₀ ([] : List (Fin T.letters))) (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (hpq : EndsAgree p q) :
    (wordFrame (grFrame Φ (someL σ') crd s Fr.gr Fr.B) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] q)ᴴ *
        (pureCupMatLW ρ s hsd Fr.sp crd w x (p 0) (q 1)).map κ *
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

/-- **The output coordinates of the signed pure cup at `(l, m)` are supported along the label path `(l, m, l)`.** -/
theorem pureCupLW_trOut (x : CompiledLetter N) (p : Path J₀ ([] : List (Fin T.letters)))
    (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (hpq : EndsAgree p q)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters)))
    (hne : (pureCupMatLW ρ s hsd Fr.sp crd w x (p 0) (q 1)).map κ y c ≠ 0) :
    suppW (grSuppOn crd s Fr.sp) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] q y := by
  refine pureCupL_trOut (κ := κ) (hsd := hsd) x p q hpq y c fun h0 => hne ?_
  rw [Matrix.map_apply] at h0 ⊢
  simp only [pureCupMatLW, Matrix.of_apply, map_mul]
  rw [h0, mul_zero]

variable (ρ Φ σ' LB κ s hsd crd Fr w)

/-- **Labelled frames with reflections of the signed pure cups** (Lemma 17.27): from their form
(`PureCupFormLW`) in graded frames on supports. The map of the cup of `x` is the letter cup `LB.cupF x`, without code
legs. -/
def pureCupFramesOnLW (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))
    (hform : PureCupFormLW ρ Φ σ' LB κ s hsd crd Fr w) (kt : ℕ) :
    AtomFramesL Φ C σ' P κ e s σ (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) Set.univ kt
      (fun _ x p q => pureCupMatLW ρ s hsd Fr.sp crd w x (p 0) (q 1))
      (grFrame Φ (someL σ') crd s Fr.gr Fr.B) :=
  gradedAtomFramesOnL Fr hσ (fun _ => 0) (fun _ i => i.elim0) (fun _ _ i => i.elim0)
    (fun y _ => cupFamily ρ Φ σ' LB y)
    (fun y => ofEquiv (Equiv.prodUnique (Index F.dim (ofList (someL σ')
      [ρ.letter (CompiledLetter.dualL y), ρ.letter y])) Unit).symm * LB.cupF y)
    (fun y => (LB.cupF_real y).comp ((RReal.of_diagram (F := F) (.adjoint (.unitR _))).congr (ofEquiv_adj _)))
    (fun y => legDecomp_noLeg (C := C) (LB.cupF_real y))
    (fun _ x _ p q hpq => pureCupLW_form hform x p q hpq)
    (fun _ x _ p q hpq y c hne _ => pureCupLW_trOut x p q hpq y c hne)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)

end Frames

section Tuples

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  (σ' : Fin T.letters → ι) (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (s x) → Fin k)
  {K : Type} [CommRing K] (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → K)

open Classical in
/-- **The weight on strand coordinates read from a weight on the coordinates of the letter leg**: at an output strand
coordinate of the cup at `(l, m)` whose letter leg is the strand coordinate of a coordinate of `x` at `(m, l)`, the
weight of that coordinate; one elsewhere. -/
def tupW (x : CompiledLetter N) (l m : J₀)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) : K :=
  if h : ∃ t : Fin (pdim Φ (someL σ') (ρ.letter x)), coordLabels Φ (someL σ') _ t = (m, l) ∧
      tupCoord Φ (someL σ') crd s gr tup _ t = y.2.1 then wc x (Classical.choose h) else 1

/-- **The weight on strand coordinates at the strand coordinate of a coordinate** of the letter leg is the weight of
the coordinate, when a grade and a tuple determine a coordinate at its labels. -/
theorem tupW_tupCoord
    (hinj : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (someL σ' x)) l l'), gr x l l' i = gr x l l' j →
      tup x l l' i = tup x l l' j → i = j)
    (hs : ∀ x, 0 < s x) (x : CompiledLetter N) (l m : J₀)
    (a : Fin (strandDim (d := sd) s (ρ.letter (CompiledLetter.dualL x))))
    (t : Fin (pdim Φ (someL σ') (ρ.letter x))) (ht : coordLabels Φ (someL σ') _ t = (m, l)) :
    tupW ρ Φ σ' s crd gr tup wc x l m (a, (tupCoord Φ (someL σ') crd s gr tup _ t, ())) = wc x t := by
  classical
  have hex : ∃ t' : Fin (pdim Φ (someL σ') (ρ.letter x)), coordLabels Φ (someL σ') _ t' = (m, l) ∧
      tupCoord Φ (someL σ') crd s gr tup _ t' = tupCoord Φ (someL σ') crd s gr tup _ t := ⟨t, ht, rfl⟩
  unfold tupW
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  congr 1
  generalize Classical.choose hex = t' at h1 h2
  obtain ⟨⟨⟨a', b'⟩, j'⟩, rfl⟩ := (totEquiv Φ (someL σ') (ρ.letter x)).surjective t'
  obtain ⟨⟨⟨a₁, b₁⟩, j⟩, rfl⟩ := (totEquiv Φ (someL σ') (ρ.letter x)).surjective t
  rw [coordLabels_totEquiv] at h1 ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  rw [tupCoord_totEquiv, tupCoord_totEquiv] at h2
  obtain ⟨hg, htp⟩ := trCoord_inj_pair crd (hs _) h2
  rw [hinj _ _ _ _ _ hg htp]

/-- **The form of the signed pure cups in frames on index tuples** (Lemma 17.27 rule 1): when the fibre cup of every
letter `x`, in Kronecker coordinates at the labels `(l, m, l)`, is the weight `κ (wc x t)` of the coordinate `t` of `x`
at `(m, l)` at a coordinate of `x*` at `(l, m)` whose grade is inverse and whose tuple is reversed, and `0` at the other
such pairs (`hcupM`), the signed pure cups over the supports of the frames, at the weight `tupW wc`, have the form
`PureCupFormLW`. -/
theorem pureCupFormLW_of_tuples
    (hinj : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (someL σ' x)) l l'), gr x l l' i = gr x l l' j →
      tup x l l' i = tup x l l' j → i = j)
    (hdet : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (someL σ' x)) l l₁) (j : Φ.Idx (.letter (someL σ' x)) l l₂),
      gr x l l₁ i = gr x l l₂ j → l₁ = l₂)
    (hs : ∀ x, 0 < s x) (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → P.K)
    (hcupM : ∀ (x : CompiledLetter N) (l m : J₀)
      (s' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) (t : Fin (pdim Φ (someL σ') (ρ.letter x))),
      coordLabels Φ (someL σ') _ s' = (l, m) → coordLabels Φ (someL σ') _ t = (m, l) →
      (kronAt Φ (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l * cupFamily ρ Φ σ' LB x l l *
          (kronAt Φ (someL σ') [] l l)ᴴ) (s', (t, ())) () =
        if grT Φ (someL σ') gr _ s' = (grT Φ (someL σ') gr _ t)⁻¹ ∧
            tupT Φ (someL σ') s tup _ s' = tupT Φ (someL σ') s tup _ t ∘ cupRevIdx ρ s hsd x then κ (wc x t)
        else 0) :
    PureCupFormLW ρ Φ σ' LB κ s hsd crd (tupleFramesOn Φ (someL σ') s gr tup hinj hdet hs)
      (tupW ρ Φ σ' s crd gr tup wc) := by
  classical
  intro x l m
  ext ⟨s', t, u⟩ v
  cases u
  cases v
  have hB := compress_tupleB Φ (someL σ') crd s gr tup (atLabel l) ![l, m, l]
    ((pureCupMatLW ρ s hsd (TupleSp Φ (someL σ') s gr tup) crd (tupW ρ Φ σ' s crd gr tup wc) x l m).map κ)
    (s', (t, ())) ()
  have h1 : wordFrame (grFrame Φ (someL σ') crd s gr (tupleB Φ (someL σ') s tup)) ([] : List (Fin T.letters))
      (atLabel l) = 1 := rfl
  rw [h1, Matrix.mul_one] at hB
  refine hB.trans ?_
  simp only [fibreBlkΨ]
  split_ifs with hC
  · have hfs' : coordLabels Φ (someL σ') _ s' = (l, m) := hC.1.1
    have hft : coordLabels Φ (someL σ') _ t = (m, l) := hC.1.2.1
    have hiff : (∃ h ι, CupSuppL ρ s hsd (TupleSp Φ (someL σ') s gr tup) l m x h ι ∧
        tupCoord Φ (someL σ') crd s gr tup _ t = trCoord crd h ι ∧
        tupCoord Φ (someL σ') crd s gr tup _ s' = trCoord crd h⁻¹ (ι ∘ cupRevIdx ρ s hsd x)) ↔
        (grT Φ (someL σ') gr _ s' = (grT Φ (someL σ') gr _ t)⁻¹ ∧
          tupT Φ (someL σ') s tup _ s' = tupT Φ (someL σ') s tup _ t ∘ cupRevIdx ρ s hsd x) := by
      constructor
      · rintro ⟨h, ι', -, e1, e2⟩
        obtain ⟨rfl, rfl⟩ := trCoord_inj_pair crd (hs _) e1
        exact trCoord_inj_pair crd (hs _) e2
      · rintro ⟨e3, e4⟩
        refine ⟨grT Φ (someL σ') gr _ t, tupT Φ (someL σ') s tup _ t,
          ⟨tupleSp_of_coordLabels Φ σ' s gr tup t hft, ?_⟩, rfl, ?_⟩
        · have hsp := tupleSp_of_coordLabels Φ σ' s gr tup s' hfs'
          rwa [e3, e4] at hsp
        · show trCoord crd (grT Φ (someL σ') gr _ s') (tupT Φ (someL σ') s tup _ s') = _
          rw [e3, e4]
    refine Eq.trans ?_ (hcupM x l m s' t hfs' hft).symm
    rw [Matrix.map_apply]
    show κ (tupW ρ Φ σ' s crd gr tup wc x l m (tupCoord Φ (someL σ') crd s gr tup _ s',
      (tupCoord Φ (someL σ') crd s gr tup _ t, ())) *
        pureCupMatL ρ s hsd (TupleSp Φ (someL σ') s gr tup) crd (K := P.K) x l m
          (tupCoord Φ (someL σ') crd s gr tup _ s', (tupCoord Φ (someL σ') crd s gr tup _ t, ())) ()) = _
    rw [tupW_tupCoord ρ Φ σ' s crd gr tup wc hinj hs x l m _ t hft, map_mul]
    unfold pureCupMatL pureCupMat
    split_ifs with hE hP hP
    · rw [map_one, mul_one]
    · exact absurd (hiff.mp hE) hP
    · exact absurd (hiff.mpr hP) hE
    · rw [map_zero, mul_zero]
  · rfl

end Tuples

end Ribbon

section Cups

open Ribbon

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → P.K)

/-- **The weight on strand coordinates of type Q** read from a weight `wc` on the coordinates of the letter leg. -/
abbrev tupWQ : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → P.K :=
  tupW ρ Φ σ' s (qCrd crd) Q.grQ Q.tupQ wc

/-- **The form of the signed pure cups of type Q in the graded frames of the whole fibre** (Lemma 17.27 rule 1):
when the fibre cup of every letter `x`, in Kronecker coordinates at the labels `(l, m, l)`, is the weight `κ (wc x t)`
of the coordinate `t` of `x` at `(m, l)` at a coordinate of `x*` at `(l, m)` of inverse grade and reversed tuple of
type Q, and `0` elsewhere (`hcupF`). -/
theorem pureCupFormFW
    (hcupF : ∀ (x : CompiledLetter N) (l m : J₀)
      (s' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) (t : Fin (pdim Φ (someL σ') (ρ.letter x))),
      coordLabels Φ (someL σ') _ s' = (l, m) → coordLabels Φ (someL σ') _ t = (m, l) →
      (kronAt Φ (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l * cupFamily ρ Φ σ' LB x l l *
          (kronAt Φ (someL σ') [] l l)ᴴ) (s', (t, ())) () =
        if Q.grF _ s' = (Q.grF _ t)⁻¹ ∧ Q.tupF _ s' = Q.tupF _ t ∘ cupRevIdx ρ s hsd x then κ (wc x t) else 0) :
    PureCupFormLW ρ Φ σ' LB κ s hsd (qCrd crd) Q.frames (Q.tupWQ ρ crd wc) :=
  pureCupFormLW_of_tuples ρ Φ σ' LB κ s hsd (qCrd crd) Q.grQ Q.tupQ Q.injQ Q.detQ Q.pos wc
    fun x l m s' t hs ht => by
      rw [hcupF x l m s' t hs ht, grT_grQ, grT_grQ, tupT_tupQ, tupT_tupQ]

variable (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))

/-- **Labelled frames with reflections of the signed pure cups of type Q in the graded frames of the whole fibre.** -/
def pureCupFramesFW (hform : PureCupFormLW ρ Φ σ' LB κ s hsd (qCrd crd) Q.frames (Q.tupWQ ρ crd wc)) (kt : ℕ) :
    AtomFramesL Φ Cf σ' P κ e s σ (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) Set.univ kt
      (fun _ x p q => pureCupMatLW ρ s hsd Q.SpF (qCrd crd) (Q.tupWQ ρ crd wc) x (p 0) (q 1)) (Q.Wfull crd) :=
  pureCupFramesOnLW ρ Φ Cf σ' LB κ e s hsd (qCrd crd) Q.frames (Q.tupWQ ρ crd wc) σ hσ hform kt

end QTuplesF

end Cups

end SymPlGH.Evaluation.Ordinary.TypedRecord
