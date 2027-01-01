module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesL
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TupleCompress
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEntries

/-!
# The form of the pure cups in frames on index tuples

See Lemma 17.27.

In graded frames on index tuples (`tupleFramesOn`: every coordinate on its tuple, the support of a grade the tuples of
its coordinates), a strand coordinate determines its grade and tuple (`trCoord_inj_pair`), so the pure cup of a letter
`x` read against the frames of `x* x` at the labels `(l, m, l)` is `1` exactly at the pairs of coordinates of `x*` at
`(l, m)` and of `x` at `(m, l)` whose grades are inverse and whose tuples are reversed, and `0` elsewhere. Hence the
form of the pure cups (`PureCupFormL`) holds as soon as the fibre cup of every letter, in Kronecker coordinates at the
labels `(l, m, l)`, is `1` exactly at those pairs (`pureCupFormL_of_tuples`): the entries of the cup of the letter
bends at the cup partners.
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

/-- **A strand coordinate with all strands at one transition determines the transition and the tuple**, when there
is a strand. -/
theorem trCoord_inj_pair {G : Type} [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd) {m : ℕ} (hm : 0 < m)
    {h h' : G} {ι ι' : Fin m → Fin k} (e : trCoord crd h ι = trCoord crd h' ι') : h = h' ∧ ι = ι' := by
  have e' := congrArg finFunctionFinEquiv.symm e
  simp only [trCoord, Equiv.symm_apply_apply] at e'
  obtain ⟨hh, -⟩ := Prod.mk.inj (crd.injective (congrFun e' ⟨0, hm⟩))
  subst hh
  exact ⟨rfl, trCoord_injective crd h e⟩

section Frames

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

/-- **A coordinate of a letter lies in the support of its grade at its labels**, in frames on index tuples. -/
theorem tupleSp_of_coordLabels {x : Fin T.letters} {a b : J₀} (t : Fin (pdim Φ (someL σ') x))
    (ht : coordLabels Φ (someL σ') x t = (a, b)) :
    TupleSp Φ (someL σ') s gr tup x a b (grT Φ (someL σ') gr x t) (tupT Φ (someL σ') s tup x t) := by
  obtain ⟨⟨⟨a', b'⟩, j⟩, rfl⟩ := (totEquiv Φ (someL σ') x).surjective t
  rw [coordLabels_totEquiv] at ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  refine ⟨j, ?_, ?_⟩
  · unfold grT
    rw [Equiv.symm_apply_apply]
  · unfold tupT
    rw [Equiv.symm_apply_apply]

/-- **The form of the pure cups in frames on index tuples** (Lemma 17.27: the dual basis on a reversed wire): when the
fibre cup of every letter `x`, in Kronecker coordinates at the labels `(l, m, l)`, is `1` at a coordinate of `x*` at
`(l, m)` and a coordinate of `x` at `(m, l)` exactly when their grades are inverse and their tuples reversed, and `0`
at the other such pairs (`hcupM`), the pure cups over the supports of the frames have the form `PureCupFormL`. -/
theorem pureCupFormL_of_tuples
    (hinj : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (someL σ' x)) l l'), gr x l l' i = gr x l l' j →
      tup x l l' i = tup x l l' j → i = j)
    (hdet : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (someL σ' x)) l l₁) (j : Φ.Idx (.letter (someL σ' x)) l l₂),
      gr x l l₁ i = gr x l l₂ j → l₁ = l₂)
    (hs : ∀ x, 0 < s x)
    (hcupM : ∀ (x : CompiledLetter N) (l m : J₀)
      (s' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) (t : Fin (pdim Φ (someL σ') (ρ.letter x))),
      coordLabels Φ (someL σ') _ s' = (l, m) → coordLabels Φ (someL σ') _ t = (m, l) →
      (kronAt Φ (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l * cupFamily ρ Φ σ' LB x l l *
          (kronAt Φ (someL σ') [] l l)ᴴ) (s', (t, ())) () =
        if grT Φ (someL σ') gr _ s' = (grT Φ (someL σ') gr _ t)⁻¹ ∧
            tupT Φ (someL σ') s tup _ s' = tupT Φ (someL σ') s tup _ t ∘ cupRevIdx ρ s hsd x then 1 else 0) :
    PureCupFormL ρ Φ σ' LB κ s hsd crd (tupleFramesOn Φ (someL σ') s gr tup hinj hdet hs) := by
  classical
  intro x l m
  ext ⟨s', t, u⟩ v
  cases u
  cases v
  have hB := compress_tupleB Φ (someL σ') crd s gr tup (atLabel l) ![l, m, l]
    ((pureCupMatL ρ s hsd (TupleSp Φ (someL σ') s gr tup) crd (K := P.K) x l m).map κ) (s', (t, ())) ()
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
    unfold pureCupMatL pureCupMat
    split_ifs with hE hP hP
    · exact map_one κ
    · exact absurd (hiff.mp hE) hP
    · exact absurd (hiff.mpr hP) hE
    · exact map_zero κ
  · rfl

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
