module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsSectors
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGensR
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector vector of the legs of `A` read off the configurations at the cut

See Lemmas 17.26 and 17.27 (the twist of a corner of `A`; the tags and labels, hence the twists of the legs of `A`,
are fixed before the bits are summed).

A nonzero bit block of a matrix comes from a nonzero entry at its matrix parts with some bits
(`exists_entry_of_bitBlk_ne`). So when the nonzero entries of a matrix have their coordinates in sets on which the
sector of `A` at every position is prescribed, every nonzero bit block has the sector vector of the prescribed sectors
(`epsOfA_of_bitBlk`, `secVec`), also after restriction to the live coordinates (`epsOfA_liveFam_of_bitBlk`).

At the cut the sector of a matrix part of `A` is the sector of the tag of its coordinates at their labels
(`CutGaugeQ.qSecA_sp`). So when every nonzero entry of a family at an atom has, at every position of `A`, a coordinate
whose tag has at its labels the sector prescribed by the configuration of the atom and its outer labels (`ASec`), the
sector vectors of the nonzero bit blocks of the family on the live coordinates are those read off the configurations
(`CutGaugeQ.epsOfA_eq_εCut`, the hypothesis `hεC` with `εC := εCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Ribbon Strand
open Matrix

section Blocks

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **A nonzero bit block comes from a nonzero entry** at its matrix parts with some bits. -/
theorem exists_entry_of_bitBlk_ne {u v : List (Fin n)} {X : Matrix (WordIdx dim v) (WordIdx dim u) ℂ}
    {j : WordIdx dim₀ v} {i : WordIdx dim₀ u} (h : bitBlk sp X j i ≠ 0) :
    ∃ b' b, X ((splitW sp v).symm (j, b')) ((splitW sp u).symm (i, b)) ≠ 0 := by
  by_contra hc
  apply h
  ext b' b
  by_contra hne
  exact hc ⟨b', b, hne⟩

variable (xa : Fin n)

/-- **The sector vector of prescribed sectors** of the `A` legs: at the `k`-th leg of `A` the sector prescribed at its
position, in the output `so`, in the input `si`. -/
def secVec (v u : List (Fin n)) (so si : ℕ → Fin 2) : Fin ((v ++ u).count xa) → Fin 2 := fun k =>
  if (occPos xa (v ++ u) k : ℕ) < v.length then so (occPos xa (v ++ u) k) else si (occPos xa (v ++ u) k - v.length)

variable (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- **A nonzero bit block has the prescribed sector vector** when the nonzero entries of the matrix have their
coordinates in sets on which the sector of `A` at every position is prescribed. -/
theorem epsOfA_of_bitBlk {u v : List (Fin n)} (X : Matrix (WordIdx dim v) (WordIdx dim u) ℂ)
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (dim x) → Prop) (so si : ℕ → Fin 2)
    (hQo : ∀ p x m b, Qo p x ((sp x).symm (m, b)) → x = xa → sec x m = so p)
    (hQi : ∀ p x m b, Qi p x ((sp x).symm (m, b)) → x = xa → sec x m = si p)
    (hsupp : ∀ o i, X o i ≠ 0 → WordIn₀ Qo v o ∧ WordIn₀ Qi u i)
    (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) (h : bitBlk sp X j i ≠ 0) :
    epsOfA sec xa j i = secVec xa v u so si := by
  obtain ⟨b', b, hne⟩ := exists_entry_of_bitBlk_ne sp h
  obtain ⟨ho, hi⟩ := hsupp _ _ hne
  have e1 := wordIn₀_liftSet₀ sp Qo v _ ho
  have e2 := wordIn₀_liftSet₀ sp Qi u _ hi
  rw [Equiv.apply_symm_apply] at e1 e2
  exact epsOfA_of_wordIn sec xa (LiftSet₀ sp Qo) (LiftSet₀ sp Qi) so si
    (fun p x m ⟨c, hc⟩ hx => hQo p x m c hc hx) (fun p x m ⟨c, hc⟩ hx => hQi p x m c hc hx) j i e1 e2

end Blocks

section Live

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]
  {dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin ((liveCoords K live).dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  (xa : Fin n) (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- **A nonzero bit block of a family restricted to the live coordinates has the prescribed sector vector** when the
nonzero entries of the family have their coordinates in sets on whose live coordinates the sector of `A` at every
position is prescribed. -/
theorem epsOfA_liveFam_of_bitBlk (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (K.dim x) → Prop) (so si : ℕ → Fin 2)
    (hQo : ∀ p x m b, Qo p x (liveEmb K live x ((sp x).symm (m, b))) → x = xa → sec x m = so p)
    (hQi : ∀ p x m b, Qi p x (liveEmb K live x ((sp x).symm (m, b))) → x = xa → sec x m = si p)
    (k : A) (a c : J₀) (hsupp : ∀ o i, Ψk k a c o i ≠ 0 → WordIn₀ Qo (out k) o ∧ WordIn₀ Qi (inp k) i)
    (j : WordIdx dim₀ (out k)) (i : WordIdx dim₀ (inp k)) (h : bitBlk sp (liveFam K live Ψk k a c) j i ≠ 0) :
    epsOfA sec xa j i = secVec xa (out k) (inp k) so si := by
  refine epsOfA_of_bitBlk sp xa sec (liveFam K live Ψk k a c) (LiveSet K live Qo) (LiveSet K live Qi) so si hQo hQi
    (fun o i hne => ?_) j i h
  obtain ⟨h1, h2⟩ := hsupp _ _ hne
  exact ⟨(wordIn₀_liveSet_iff K live Qo (out k) o).2 h1, (wordIn₀_liveSet_iff K live Qi (inp k) i).2 h2⟩

end Live

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

open scoped Notation.PG Notation.K₀_CQ

variable (ρ σ')

/-- **The sector of a coordinate of `A` at its labels** is prescribed: a coordinate of `A` with its tag at its labels
has the sector `s`. -/
def ASecA (s : Fin 2) (u : Fin (pdim PG (someL σ') (ρ.letter .even))) : Prop :=
  ∀ (p : J₀ × J₀) (c : R.Idx (.letter LA) p.1 p.2),
    u = totEquiv PG (someL σ') (ρ.letter .even) ⟨p, c⟩ → gaugeSgA ρ P σ' LB V famA p.1 p.2 (famA p.1 p.2 c) = s

/-- **The sets prescribing the sectors of the coordinates of `A`**: at the `p`-th position a coordinate of `A` has the
sector `s p` at its labels; the coordinates of the other letters are free. -/
def ASec (s : ℕ → Fin 2) : ℕ → ∀ x : Fin T.letters, Fin (pdim PG (someL σ') x) → Prop :=
  fun p x u => ∀ h : x = ρ.letter .even, hQ.ASecA ρ σ' (s p) (h ▸ u)

open Classical in
/-- **On the live coordinates of the sets prescribing the sectors of `A` the sector of the matrix part is the
prescribed one.** -/
theorem qSecA_of_ASec (hσ : Function.Injective σ') (s : ℕ → Fin 2) (p : ℕ) (x : Fin T.letters)
    (m : Fin ((CQ).dim₀ x)) (b : Fin ((CQ).μx x))
    (h : hQ.ASec ρ σ' s p x (liveEmb K₀ (hQ.LiveKG ρ σ') x (((CQ).sp x).symm (m, b))))
    (hx : x = ρ.letter .even) : hQ.qSecA ρ σ' hlA2 hlX2 hσ x m = s p := by
  subst hx
  set t := ((CQ).sp (ρ.letter .even)).symm (m, b)
  have hm : ((CQ).sp (ρ.letter .even) t).1 = m := by simp [t]
  obtain ⟨⟨pr, c⟩, hpc⟩ := (totEquiv PG (someL σ') (ρ.letter .even)).surjective
    (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even) t).1
  rw [← hm, hQ.qSecA_sp hlA2 hlX2 hσ t pr c hpc.symm]
  exact h rfl pr c hpc.symm

variable {kt D : ℕ} [NeZero D] (hσ : Function.Injective σ')

/-- **The sector vector of an atom read off its configuration and its outer labels** from the sectors `so`, `si`
prescribed at the positions of its output and its input. -/
def εCut (so si : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → ℕ → Fin 2)
    (k : Fin (withReaders T.signature).coupons) (τ : Config D) (b c : J₀) :
    Fin (((withReaders T.signature).output k ++ (withReaders T.signature).input k).count (ρ.letter .even)) → Fin 2 :=
  secVec (ρ.letter .even) ((withReaders T.signature).output k) ((withReaders T.signature).input k) (so k τ b c)
    (si k τ b c)

open Classical in
/-- **The sector vectors of the nonzero bit blocks of a family at the cut are those read off the configurations**
(the hypothesis `hεC` with `εOf := epsOfA qSecA` and `εC := εCut so si`) when every nonzero entry of the family at an
atom has, at every position of `A`, a coordinate whose tag has at its labels the sector prescribed by the
configuration of the atom and its outer labels (`hS`). -/
theorem epsOfA_eq_εCut
    (Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders T.signature)) (_ _ : J₀),
      Matrix (WordIdx (pdim PG (someL σ')) ((withReaders T.signature).output a.1))
        (WordIdx (pdim PG (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (so si : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → ℕ → Fin 2)
    (hS : ∀ t (a : RefAtom (withReaders T.signature)) b c o i, Ψk t a b c o i ≠ 0 →
      WordIn₀ (hQ.ASec ρ σ' (so a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c))
          ((withReaders T.signature).output a.1) o ∧
        WordIn₀ (hQ.ASec ρ σ' (si a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c))
          ((withReaders T.signature).input a.1) i)
    (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (j : WordIdx (CQ).dim₀ ((withReaders T.signature).output a.1))
    (i : WordIdx (CQ).dim₀ ((withReaders T.signature).input a.1))
    (h : bitBlk (CQ).sp (liveFam K₀ (hQ.LiveKG ρ σ') (inp := fun a : RefAtom (withReaders T.signature) =>
      (withReaders T.signature).input a.1) (out := fun a => (withReaders T.signature).output a.1) (Ψk t) a b c) j i
        ≠ 0) :
    epsOfA (hQ.qSecA ρ σ' hlA2 hlX2 hσ) (ρ.letter .even) j i =
      εCut ρ so si a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c :=
  epsOfA_liveFam_of_bitBlk K₀ (hQ.LiveKG ρ σ') (CQ).sp (ρ.letter .even) (hQ.qSecA ρ σ' hlA2 hlX2 hσ)
    (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a => (withReaders T.signature).output a.1) (Ψk t)
    (hQ.ASec ρ σ' (so a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c))
    (hQ.ASec ρ σ' (si a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c)) _ _
    (fun p x m b' hq hx => hQ.qSecA_of_ASec ρ σ' hlA2 hlX2 hσ _ p x m b' hq hx)
    (fun p x m b' hq hx => hQ.qSecA_of_ASec ρ σ' hlA2 hlX2 hσ _ p x m b' hq hx) a b c (hS t a b c) j i h

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
