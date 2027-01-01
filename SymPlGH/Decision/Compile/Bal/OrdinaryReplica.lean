module

public import SymPlGH.Decision.Compile.Bal.OrdinaryAmbient
public import SymPlGH.Decision.Compile.Bal.OrdPal.CodeNormal
public import SymPlGH.Decision.Arithmetic.MixedDigits
public import SymPlGH.Decision.ReplicaDatum.OrdinaryLift

/-!
# The ordinary branch at the mixed replica of a normal form

Section 43: the parity palette of this lift is exactly the synchronized replica. Finite type of the
physical lift passes to it at the physical boundaries by Lemma 41.2, and all entries of this palette and of the
normalized lift belong to `ℚ(ζ_l)`; the replica is worked at with the actual library on `A` words, in the
concrete category over the pointed regular frame of the code, with the mixed replica of Lemma 41.2 (digit `t` reads
the twist `σ_{λ_t}`, on roots of unity the power `λ_t`) and the normal form of Lemma 6.7.

The palette of a code of the ordinary branch (`OrdPal.ordPal`), its letter sizes and the replica positions of its
linear tests belong to the mixed replica with `ordDeg c` digits at the exponents `mixedExp (ordL c)`. The ambient of the
branch is therefore built at the mixed replica of a normal form of the sheet whose scaled entries are `l`-th roots of
unity (`OrdPal.exists_codeNormalLift`): from an edge scale `s ≠ 0` and a lift `Lf` of the scaled matrix with scale one
and core diagonal one, the core has entries in `μ_{2l}` (`OrdinaryLift.core_pow_two_mul`), so the digits of the mixed
replica at the code (`ordDigits`: `ordDeg c` digits, exponents coprime to `2l`) give a replica lift `Lf.replicaMat R`
of the mixed replica matrix with scale one and core diagonal one (`OrdinaryLift.replicaMat_scale`,
`OrdinaryLift.replicaMat_core_diag`), and the replica matrix has finite raw type (`ReplicaDigits.frt`). Its code
(`replicaKin`) carries the copy-coordinate physical rule, over whose pointed regular frame the concrete
category of the branch is formed (Section 43).

`ordinary_branchCompleteB_of_rows_rep`: the bounded completeness of the branch follows from an ambient with its strand
detector data, a simple unit and the realization and row data of Theorem 43.4 (`OrdRowData`) at every normal form of
every sheet of the branch at FRT whose scaled entries are `l`-th roots of unity.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary SymPlGH.Decision.ReplicaDatum
open SymPlGH.GHStatement

universe u v

/-- **The input of the first opening at the replica** (for Theorem 43.9): the code of the class library of
the mixed replica lift with digits `R` of a normal lift, at the replica matrix with finite raw type. -/
abbrev replicaKin {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
    (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) :=
  liftKin (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)

/-- The period `ordL c` of the ordinary palette is larger than one. -/
theorem ordL_one_ltAt (c : SheetCode) : 1 < OrdPal.ordLAt pf c := (OrdPal.ordLAt_even_one_lt pf c).2

/-- `ordL_one_ltAt` at the period of the procedure. -/
theorem ordL_one_lt (c : SheetCode) : 1 < OrdPal.ordL c :=
  ordL_one_ltAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

/-- **The digits of the mixed replica at a code** (Lemma 41.2 and Section 43): at a normal form whose entries are `l`-th
roots of unity, `l = ordL c`, the `ordDeg c` digits at the exponents `mixedExp l`, coprime to `2l`; the entries of the
matrix and of the core of the lift are `2l`-th roots of unity (`OrdinaryLift.core_pow_two_mul`). -/
def ordDigitsAt (c : SheetCode) {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
    (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (hroot : ∀ x y, ι (M x y) ^ OrdPal.ordLAt pf c = 1) : Lf.ReplicaDigits where
  d := OrdPal.ordDegAt pf c
  lam := SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt pf c)
  N := 2 * OrdPal.ordLAt pf c
  N_pos := by have := ordL_one_ltAt pf c; omega
  d_pos := Nat.succ_pos _
  coprime := SymPlGH.Decision.Arithmetic.mixedExp_coprime_two_mul (ordL_one_ltAt pf c) (Nat.even_iff.mpr (OrdPal.ordLAt_even_one_lt pf c).1)
  root x y := by rw [pow_mul', hroot, one_pow]
  core_root := Lf.core_pow_two_mul hdiag scale hroot

/-- `ordDigitsAt` at the period of the procedure. -/
abbrev ordDigits := @ordDigitsAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **Bounded completeness of the ordinary branch from its data at the normal forms**
(Theorems 43.9 and 45.2). At every code of the branch denoting a sheet at FRT, for every
normal form of the sheet (an edge scale `s ≠ 0` and a lift `Lf` of the scaled matrix with scale one and
core diagonal one, the scaled matrix at FRT, its entries `l`-th roots of unity), an ambient with row states, finite
Hom spaces, strand
detector data with orthogonal sums natural for the passage of the strand, an ambient self-duality of
the detector objects and a simple unit `o` of `Tc`, at which the realization and row data of Theorem 43.4
(`OrdRowData`) hold, gives the bounded completeness of the branch. In Section 43 the ambient is the concrete
category over the pointed regular frame of the code `replicaKin Lf _ _ _ (ordDigits c Lf _ _ _)` of the
replica, with `o` its unit. -/
theorem ordinary_branchCompleteB_of_rows_repAt {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hpnorm : Computable pnorm) (ints : SheetCode → OrdInts)
    (hints : Computable ints)
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (ordSize pnorm ints)
      (ordSize_computable hpnorm hints))
    (hB : PairShapeDataB.{max u v, v} pnorm bnd)
    (hrows : ∀ (c : SheetCode) {q : ℕ} (P : Presentation q) (L : List ℝ), branchOf c = .ordinaryOdd →
      Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → (EdgeProblem.ordinary P).FRT →
      Described c (.ordinary P) L →
      ∀ (s : P.field.K) (_ : s ≠ 0)
        (Lf : OrdinaryLift fun x y => P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y)),
        (∀ a, Lf.core a a = 1) → Lf.scale = 1 → OrdinaryFRT (s • Matrix.of P.interaction.table) →
        (∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) ^ OrdPal.ordLAt pf c = 1) →
        ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
          (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
          (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
          (Sd : StrandDetectorData d)
          (_ : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j, Sd.P.Natural (O.ι j))
          (_ : Sd.R.AmbientDuals id)
          (o : 𝟙_ (NaturalComponent Sd.Xs Sd.gens) ⟶ 𝟙_ (NaturalComponent Sd.Xs Sd.gens))
          (_ : Fact (UnitProj (tcDagger Sd.Xs Sd.gens) o)) (_ : SimpleUnit (tcDagger Sd.Xs Sd.gens) o),
          OrdRowData sps c L (ints c) bnd Sd o) :
    BranchCompleteB spec .ordinaryOdd := by
  refine ordinary_branchCompleteB.{u, v} pnorm bnd hpnorm ints hints he hB fun c S L hb hd hS hF hL => ?_
  cases S with
  | sorted F B => exact absurd (hd.1.symm.trans (ordinary_of_branchOf hb)) (by simp [EdgeProblem.isOrdinary])
  | ordinary P =>
    have h1 := OrdPal.exists_codeNormalLiftAt pf P hS hd
    obtain ⟨s, hs, Lf, hdiag, scale, hroot⟩ := h1
    exact hrows c P L hb hd hS hF hL s hs Lf hdiag scale (ordinaryFRT_smul _ hs hF) hroot

end SymPlGH.Decision.Compile.Bal
