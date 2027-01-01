module

public import SymPlGH.Paper.PlainLengths.Mem
public import SymPlGH.Paper.PlainLengths.SumSharp
public import SymPlGH.Decision.Compile.Bal.OddCol.DetGenAll

/-!
# The integers of the generators at the sum of the corners, in plain wires

The bounds `detGsN`, `detMg`, `detD0`, `detE0` of the library on the generators at the sum of the corners of the
detector setups, with the lengths of the loop calculus as a parameter `Λ : PlainLengths`:

* `detCP`: the offset `pE n + 4 = 2n + 6` of the leaves of the generators over the stable length, whatever the number
  of corners (`exists_sumGenAll_short`);
* `detDFP`, `detMP`, `detMgP`, `detD0P`, `detE0AtP`, `detE0P`, `detGsNP`: the formulas of the library with the
  membership length `Λ.mem` and the offset `detCP`; computable when `Λ` is valid and its membership length is
  (`detBoundsP_computable`);
* `exists_detGenAllP`: every map of bounded length at the sum of the corners has a bounded expression in a listed
  family of generators, within these bounds.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry
open SymPlGH.Algorithm SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable (Λ : PlainLengths)

/-- **The offset of the leaves of the generators over the stable length**: `c = pE n + 4 = 2n + 6` for at most `n`
chains, whatever the number of corners (`exists_sumGenAll_short`). -/
def detCP (n : ℕ) : ℕ := Bounded.pE n + 4

theorem detCP_primrec : Primrec fun x : DetInts => detCP x.1 := by
  unfold detCP
  exact Primrec.nat_add.comp (pE_primrec' pr_dn) (Primrec.const 4)


/-- **The word length of the memberships at generators of at most `t` leaves**: the larger of the fixed bound `dF` of
the prescribed pairs and the membership length `Λ.mem k ℓ a t`. -/
def detDFP (k ℓ a dF t : ℕ) : ℕ := max dF (Λ.mem k ℓ a t)

/-- **The bound on the stable length at the sum of the corners**: `sumM` at the integers
`(n + k, k (p³ + 1), k)` of the sum, for the word-length function `detDFP Λ k ℓ a dF` of the memberships at the leaves
`m + c` of the generators. -/
def detMP (n p k ℓ a dF : ℕ) : ℕ := Bounded.sumM (n + k) (k * (p ^ 3 + 1)) k (detDFP Λ k ℓ a dF) (detCP n)

/-- **The bound on the leaves of the generators at the sum of the corners**: `M + c`. -/
def detMgP (n p k ℓ a dF : ℕ) : ℕ := detMP Λ n p k ℓ a dF + detCP n

/-- **The bound on the word length of the memberships at the sum of the corners**: `detDFP Λ` at the leaves
`M + c` of the generators. -/
def detD0P (n p k ℓ a dF : ℕ) : ℕ := detDFP Λ k ℓ a dF (detMgP Λ n p k ℓ a dF)

/-- **The expression bound at the sum of the corners at a stable length `m`**:
`sharpBound` with at most `blockBound (n + k)` blocks on words of at most `e` leaves, the word length
`d₀ = detDFP Λ k ℓ a dF (m + c)`, the dimension bound `pairN` of the Hom spaces between normal words of total symmetric
suffix length `2 + (e + 1) d₀`, and the expression bound `symEsU p₀ m (3 + (e + 1) d₀ + (m + 1))` of the symmetric
maps. -/
def detE0AtP (n p k ℓ a dF m : ℕ) : ℕ :=
  Spaces.Graded.sharpBound (Spaces.Pair.PairSetup.blockBound (n + k)) (detE n k)
    (detDFP Λ k ℓ a dF (m + detCP n))
    (Spaces.Graded.pairN k
      (max (Bounded.pDl (n + k) (k * (p ^ 3 + 1))) (Bounded.pRm (n + k) (k * (p ^ 3 + 1)) k))
      (2 + (detE n k + 1) * detDFP Λ k ℓ a dF (m + detCP n)))
    (Spaces.Graded.symEsU (Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k) m
      (3 + (detE n k + 1) * detDFP Λ k ℓ a dF (m + detCP n) + (m + 1)))

/-- **The expression bound at the sum of the corners**: the largest `detE0AtP Λ` over the stable lengths `m ≤ M` (the
expression bound of the symmetric maps need not be monotone in `m`). -/
def detE0P (n p k ℓ a dF : ℕ) : ℕ := Bounded.maxEnum .nat (detE0AtP Λ n p k ℓ a dF) (detMP Λ n p k ℓ a dF)

/-- **The bound on the number of generators at the sum of the corners**: the swaps and the
passages, the blocks and the maps `b` over at most `pNl n` remainders, the two cups and the listed states, at most
`(k² + 1) p₀^j` of them on each of the right-nested words of length `j ≤ M`. -/
def detGsNP (n p k ℓ a dF : ℕ) : ℕ :=
  6 + 2 * Bounded.pNl n + Bounded.pNl n * (Bounded.pNl n * Spaces.Pair.PairSetup.blockBound (n + k)) +
    Bounded.pNl n * (Bounded.pNl n * Bounded.pNb (n + k) (k * (p ^ 3 + 1)) k) +
    (k * k + 1) * (2 ^ (detMP Λ n p k ℓ a dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detMP Λ n p k ℓ a dF)


/-! ### Computability -/

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)

include hΛ hMem


/-- The word-length function `detDFP Λ k ℓ a dF` of the memberships. -/
theorem detDP_primrec : Primrec₂ fun (x : DetInts) (t : ℕ) => detDFP Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 t := by
  unfold detDFP
  exact (Primrec.nat_max.comp (pr_dF.comp Primrec.fst) (hMem.mem_primrec.comp (Primrec.pair (pr_dk.comp Primrec.fst)
    (Primrec.pair (pr_dl.comp Primrec.fst) (Primrec.pair (pr_da.comp Primrec.fst) Primrec.snd))))).to₂

/-- The sequence of the stable lengths at the sum. -/
theorem detSeqP_primrec : Primrec₂ fun (x : DetInts) (j : ℕ) =>
    Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFP Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (detCP x.1)) j :=
  sharpSeq_primrec₂' (sumGl_primrec' pr_dn' detCP_primrec (detDP_primrec hΛ hMem))

/-- **The height of the tree of exponent vectors at the sum is computable**. -/
theorem detTreeP_computable : Computable fun x : DetT.denote =>
    SymPlGH.Decision.Bounds.treeHeight
      (2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1)
      (fun j => Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFP Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detCP x.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1))) := by
  have hp0 := Bounded.pP0_primrec' pr_dn' pr_dp' pr_dk
  have hrq := Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk
  have hK : Computable fun x : DetT.denote =>
      2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp pr_dk pr_dk) (Primrec.const 1))) hp0) hp0).to_comp
  have hB : Computable₂ fun (x : DetT.denote) (j : ℕ) =>
      Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFP Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detCP x.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1)) :=
    ((detSeqP_primrec hΛ hMem).comp Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).to_comp
  exact SymPlGH.Decision.Bounds.treeHeight_computable (σ := DetT) _ _ hK hB

/-- **The bound on the stable length at the sum is computable**. -/
theorem detMP_computable :
    Computable fun x : DetInts => detMP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hA : Computable fun x : DetInts =>
      Bounded.sumA (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1
        (detDFP Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (detCP x.1) :=
    Primrec.nat_add.to_comp.comp (Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk).to_comp (detTreeP_computable hΛ hMem)
  exact ((detSeqP_primrec hΛ hMem).to_comp.comp Computable.id hA).of_eq fun _ => rfl

/-! ### The four bounds -/

theorem detMgP_computable :
    Computable fun x : DetInts => detMgP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (Primrec.nat_add.to_comp.comp (detMP_computable hΛ hMem) detCP_primrec.to_comp).of_eq fun _ => rfl

theorem detD0P_computable :
    Computable fun x : DetInts => detD0P Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ((detDP_primrec hΛ hMem).to_comp.comp Computable.id (detMgP_computable hΛ hMem)).of_eq fun _ => rfl

/-- The expression bound at a stable length `m` is computable in `((n, p, k, ℓ, a, dF), m)`. -/
theorem detE0AtP_computable : Computable fun y : DetInts × ℕ =>
    detE0AtP Λ y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2.1 y.1.2.2.2.2.2 y.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hm : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have he := detE_primrec.comp hx
  have hd₀ := (detDP_primrec hΛ hMem).comp hx (Primrec.nat_add.comp hm (detCP_primrec.comp hx))
  have hed := Primrec.nat_mul.comp (Primrec.nat_add.comp he (Primrec.const 1)) hd₀
  have hN := pairN_primrec' hk (Primrec.nat_max.comp (Bounded.pDl_primrec' hn' hp' hk)
    (Bounded.pRm_primrec' hn' hp' hk)) (Primrec.nat_add.comp (Primrec.const 2) hed)
  have hL := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hed)
    (Primrec.nat_add.comp hm (Primrec.const 1))
  have hEs := Spaces.Graded.symEsU_computable.comp ((Bounded.pP0_primrec' hn' hp' hk).to_comp.pair
    (hm.to_comp.pair hL.to_comp))
  exact (sharpBound_primrec.to_comp.comp ((Bounded.blockBound_primrec.comp hn').to_comp.pair
    (he.to_comp.pair (hd₀.to_comp.pair (hN.to_comp.pair hEs))))).of_eq fun _ => rfl

theorem detE0P_computable :
    Computable fun x : DetInts => detE0P Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have h := Bounded.maxEnum_computable (α := DetInts) .nat
    (f := fun x m => detE0AtP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m) (detE0AtP_computable hΛ hMem)
    (detMP_computable hΛ hMem)
  exact h.of_eq fun _ => rfl

theorem detGsNP_computable :
    Computable fun x : DetInts => detGsNP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hMy : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn := pr_dn.comp hx
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have hNl := Bounded.pNl_primrec' hn hp' hk
  have hNb := Bounded.pNb_primrec' hn' hp' hk
  have hp0 := Bounded.pP0_primrec' hn' hp' hk
  have hbb := Bounded.blockBound_primrec.comp hn'
  have hG : Primrec fun y : DetInts × ℕ =>
      6 + 2 * Bounded.pNl y.1.1 + Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Spaces.Pair.PairSetup.blockBound (y.1.1 + y.1.2.2.1)) +
      Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Bounded.pNb (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1) +
      (y.1.2.2.1 * y.1.2.2.1 + 1) * (2 ^ (y.2 + 1) *
        Bounded.pP0 (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1 ^ y.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.const 2) hNl)) (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hbb)))
      (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hNb)))
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hk) (Primrec.const 1))
        (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.const 2) (Primrec.nat_add.comp hMy (Primrec.const 1)))
          (primrec₂_natPow.comp hp0 hMy)))
  exact (hG.to_comp.comp (Computable.id.pair (detMP_computable hΛ hMem))).of_eq fun _ => rfl

/-- **The bounds of the generators at the sum of the corners are computable**: the number of
generators `detGsNP Λ`, their leaves `detMgP Λ`, the word length `detD0P Λ` of the memberships and the expression
bound `detE0P Λ`, as functions of `(n, p, k, ℓ, a, dF)`. -/
theorem detBoundsP_computable :
    Computable (fun x : DetInts => detGsNP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detMgP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detD0P Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detE0P Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  ⟨(detGsNP_computable hΛ hMem), (detMgP_computable hΛ hMem), (detD0P_computable hΛ hMem), (detE0P_computable hΛ hMem)⟩

end Comp


theorem detDFP_mono (hMem : Λ.MemValid) {k ℓ a dF t t' : ℕ} (h : t ≤ t') :
    detDFP Λ k ℓ a dF t ≤ detDFP Λ k ℓ a dF t' := by
  unfold detDFP
  exact max_le_max le_rfl (hMem.mem_mono h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  (Us : UnitSplit (naturalDagger Od.Xs))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

/-- **Every map of bounded length at the sum of the corners of the detector setups has a bounded expression in a
listed family of generators**. The word length of the memberships at
generators of at most `t` leaves, `detDFP Λ k ℓ a dF t`, the larger of the fixed bound `dF` of the prescribed pairs
and of the membership length `Λ.mem`, and the offset `c` of the leaves are fixed first.
The bounded sharp data at the sum (`Bounded.exists_sumGenAll`, through `exists_sumSharp` and `genAll_sharpData_units`)
then give a stable length `m`, generators of at most `mg = m + c` leaves and `d₀ = detDFP Λ k ℓ a dF mg`. The number of
generators, `mg`, `d₀` and the expression size `E₀` are bounded by the computable functions `detGsNP Λ`, `detMgP Λ`,
`detD0P Λ` and `detE0P Λ` of the chain count `n`, the realized sizes `p` and `k`, the cutoff `ℓ`, the chain length `a`
and `dF`. -/
theorem exists_detGenAllP (hMem : Λ.MemValid) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G₀
    : BimFunctor d F)
    {n p k : ℕ} (hn : Fintype.card Od.Γ ≤ n) (hkF : F.k ≤ k) (hι : Fintype.card ι ≤ k) (hkp : k ≤ p)
    (hw : ∀ c (w : List Od.Γ), Fintype.card ((tcRealization Od G₀).ranges.obj
      (cmpRange (tcUnit (Us.o (a c))) (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤
        p ^ w.length * k)
    (ℓ a' dF : ℕ) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
          real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
      (E₀ d₀ mg : ℕ),
      GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (Us.o (a c)))))
        (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep) (listedGens Gs) E₀ d₀ ∧
      (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) ∧ Λ.mem k ℓ a' mg ≤ d₀ ∧ dF ≤ d₀ ∧
      Gs.length ≤ detGsNP Λ n p k ℓ a' dF ∧ mg ≤ detMgP Λ n p k ℓ a' dF ∧ d₀ ≤ detD0P Λ n p k ℓ a' dF ∧
        E₀ ≤ detE0P Λ n p k ℓ a' dF ∧
      (mg ≤ d₀ →
        haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
          ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩;
        SumSharpCov (tcDagger Od.Xs Od.gens) (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep
          (tc_finiteDimensional fin) (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od) n p k mg Gs) := by
  classical
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
    ⟨unitProj_oSum (fun c => Fact.out) fun _ _ hne => hsep.orth hne⟩
  have hZ : ∀ c x, lact (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) =
      ract (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) :=
    fun c x => Od.letter_lact x
  have hc : Bounded.pE n + 4 ≤ detCP n := le_rfl
  -- the generators at the sum, the word length and the offset fixed first
  obtain ⟨m, Gs, hm, hall, hlv, hlen, hAt⟩ := Bounded.exists_sumGenAll_short (tcDagger Od.Xs Od.gens)
    (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep (tcRowState rows) (tc_finiteDimensional fin)
    (tc_hasOrthSums sums) ((tcRealization Od G₀).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))))) hZ
    (detU Od rows fin Q Us a hs) id (tcChain Od) Od.pair
    (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing) hn hkF hι hw
    (fun c => Od.letter_card_leE (tcRealization Od G₀) (hw c) hkp) (detDFP Λ k ℓ a' dF) hc
  -- `mg = m + c`, `d₀ = oddD0P Λ.toOddLengths k ℓ a mg`, and the bounds over the stable lengths `m ≤ detMP Λ`
  refine ⟨Gs, detE0AtP Λ n p k ℓ a' dF m, detDFP Λ k ℓ a' dF (m + detCP n), m + detCP n, ?_, hlv,
    le_max_right _ _, le_max_left _ _, ?_,
    Nat.add_le_add_right hm _, detDFP_mono Λ hMem (Nat.add_le_add_right hm _), Bounded.le_maxEnum .nat _ hm,
    fun hmg₀ => ⟨m, _, Nat.le_add_right _ _, hAt, fun g hg => by
      have h1 := hlv g hg
      have h2 := wlen_le_wleaves g.1
      have h3 := wlen_le_wleaves g.2.1
      have h5 : Bounded.pE (n + k) * (Fibres.wlen g.1 + Fibres.wlen g.2.1) ≤
          (Bounded.pE (n + k) + 2) * detDFP Λ k ℓ a' dF (m + detCP n) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (le_trans (by omega) hmg₀)
      unfold Bounded.sumGl
      omega⟩⟩
  · rw [listedGens_eq_mem]
    exact hall
  · refine hlen.trans ?_
    have h1 : 1 ≤ Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k := le_max_left _ _
    have h2 : 2 ^ (m + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ m ≤
        2 ^ (detMP Λ n p k ℓ a' dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detMP Λ n p k ℓ a' dF :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hm 1)) (Nat.pow_le_pow_right h1 hm)
    have h3 := Nat.mul_le_mul_left (k * k + 1) h2
    unfold detGsNP
    omega

end SymPlGH.Decision.Compile.Bal.OddCol
