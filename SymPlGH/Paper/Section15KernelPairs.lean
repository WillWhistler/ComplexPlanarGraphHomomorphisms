module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapClassInputs
public import SymPlGH.Paper.Section15KernelAllCuts

/-!
# The kernel test as the disjunction of tests at the pairs of cuts

In the proof of Lemma 15.23 the second test decides `K_j(z, z') ≠ 0` by testing each of the
finitely many traces `Tr(M_{z,e} M_{z',e'})` over the pairs of cuts `e, e' ≤ h`. Here: given cuts
summing to the root of `R⁺ = R.adjoinWire W` and, for every pair of them, a program deciding on the
domain of the tests whether the trace of the product of the two window operators at the pair is not
zero, the disjunction of these programs is the kernel test at the root
(`nonempty_kernelInputs_of_pairTests`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The kernel test at the root from the tests at the pairs of cuts** (Lemma 15.23, the second
test): for self-adjoint idempotents `f a`, `a ∈ S`, summing to the root of `R⁺`, and for every pair
`a, a'` of `S` a program that decides on the domain of the tests whether the trace of the product of
the window operators of the two labellings at `f a` and `f a'` vanishes, the disjunction over the
pairs decides the kernel at the root. -/
theorem nonempty_kernelInputs_of_pairTests (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws)
    (hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    {ι : Type} (S : Finset ι) (f : ι → I.datum.Reg → I.L.K)
    (hfs : ∀ a ∈ S, (I.datum.adjoinWire W).star (f a) = f a)
    (hff : ∀ a ∈ S, (I.datum.adjoinWire W).prod (f a) (f a) = f a)
    (hroot : (I.datum.adjoinWire W).root = ∑ a ∈ S, f a)
    (pp : ι → ι → Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
        (listBitEncoding (finBitEncoding I.d))) BB)
    (hpp : ∀ {w : List (Fin (I.datum.letters + 2))} (t : Expr (I.datum.adjoinWire W).signature [] w)
      (c : Expr (I.datum.adjoinWire W).signature w []), WembDom W I.laws I.datum.IsLetterCap t c →
      ∀ (ℓ ℓ' : Expr.Labels (I.datum.adjoinWire W).Perms (I.datum.adjoinWire W).readerCount
        (Expr.comp (readAll t) c)) (j : ℕ),
        j < (I.datum.adjoinWire W).capCount c → (I.datum.adjoinWire W).topLabel _ ℓ = 1 →
        (I.datum.adjoinWire W).topLabel _ ℓ' = 1 →
        (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 →
        (I.datum.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1 → ∀ a ∈ S, ∀ a' ∈ S,
        ((pp a a').run ((j, ((Expr.comp (readAll t) c).tokens, Expr.encode I.code hr _ ℓ)),
            Expr.encode I.code hr _ ℓ') = true ↔
          Matrix.trace ((I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (f a)
              (Expr.comp (readAll t) c) ℓ (j + 1) *
            (I.datum.adjoinWire W).spineWin (adjoinWire_laws I.laws hWl) (f a')
              (Expr.comp (readAll t) c) ℓ' (j + 1)) ≠ 0)) :
    Nonempty (RootKernelWembInputs I) := by
  classical
  refine ⟨{ W := W, hWl := hWl, hr := hr, kp := anyOfPrograms ((S ×ˢ S).toList.map (fun x => pp x.1 x.2)),
            hkp := ?_ }⟩
  intro w t c hdom ℓ ℓ' j hj h1 h2 h3 h4 _ _
  obtain ⟨-, hc, -, -⟩ := shapes_of_wembDom W I.laws hWl (fun _ hk => isLetterCap_wembCoupon W hk) hdom
  rw [sum_spineK0_ne_zero_iff_cutPairs (adjoinWire_laws I.laws hWl) (adjoinWire_snake hs hWl)
    (adjoinWire_standardBends hb hWl) (star_root_of_laws (adjoinWire_laws I.laws hWl)) S f hfs hff hroot (readAll t) hc ℓ ℓ' j hj h3 h4,
    anyOfPrograms_run]
  constructor
  · rintro ⟨q, hq, hrun⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha, ha'⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hx)
    exact ⟨x.1, ha, x.2, ha', (hpp t c hdom ℓ ℓ' j hj h1 h2 h3 h4 x.1 ha x.2 ha').mp hrun⟩
  · rintro ⟨a, ha, a', ha', h⟩
    exact ⟨pp a a', List.mem_map.mpr ⟨(a, a'), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨ha, ha'⟩), rfl⟩,
      (hpp t c hdom ℓ ℓ' j hj h1 h2 h3 h4 a ha a' ha').mpr h⟩

end SymPlGH.Paper.SupportTest
