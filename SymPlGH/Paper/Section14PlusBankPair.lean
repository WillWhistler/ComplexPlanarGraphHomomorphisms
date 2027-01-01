module

public import SymPlGH.Paper.Section14PlusC1BankSeam

/-! # The class of a local matrix together with the label of its top edge -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

attribute [local instance] Classical.propDecidable

variable {A G : Type} [One G] [Fintype G] {eA : BitEncoding A} {d : ℕ}

/-- The refined index uses the old index and the top permutation. -/
def c1BankPairEquiv (nb : ℕ) (G : Type) [Fintype G] : Fin nb × G ≃ Fin (nb * Fintype.card G) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin G)).trans finProdFinEquiv

variable (nb : ℕ) [NeZero nb] (code : G ↪ Fin d)
  (bankQ : Program ((A × ℕ) × (ℕ × List Bool × List (Fin d))) ℕ
    (prodBitEncoding (prodBitEncoding eA NB) (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB)
      (listBitEncoding (finBitEncoding d))))) NB)

/-- Keep the bank response and the decoded first label, which is the top edge. -/
def c1BankPairQ : Program ((A × ℕ) × (ℕ × List Bool × List (Fin d))) ℕ
    (prodBitEncoding (prodBitEncoding eA NB) (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB)
      (listBitEncoding (finBitEncoding d))))) NB :=
  let lb := listBitEncoding (finBitEncoding d)
  let qb := prodBitEncoding (listBitEncoding BB) lb
  let addr := prodBitEncoding eA NB
  let vals := (projectSecond (listBitEncoding BB) lb).comp
    ((projectSecond NB qb).comp (projectSecond addr (prodBitEncoding NB qb)))
  let first := getDP (constant _ NB 0) vals (code 1)
  let idx := (exactFiniteTagLookupProgram NB (finBitEncoding nb)
    (Finset.univ : Finset (Fin nb)).toList Fin.val 0).comp bankQ
  (ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding d)) NB
    (fun p => (c1BankPairEquiv nb G (p.1, (Expr.decodePerm code p.2).getD 1)).val)).comp
      (idx.fanout first)

theorem c1BankPairQ_run {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}
    (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e)
    (a : A × ℕ) (k : ℕ) (qs : List Bool)
    (h : bankQ.run (a, k, qs, Expr.encode code hr e μ) < nb) :
    (c1BankPairQ nb code bankQ).run (a, k, qs, Expr.encode code hr e μ) =
      (c1BankPairEquiv nb G (⟨_,h⟩, Expr.top e μ)).val := by
  have hh : (Expr.encode code hr e μ).getD 0 (code 1) = code (Expr.top e μ) := by cases e <;> rfl
  let y := (a, k, qs, Expr.encode code hr e μ)
  let tags := (Finset.univ : Finset (Fin nb)).toList
  have hi : (exactFiniteTagLookupProgram NB (finBitEncoding nb) tags Fin.val 0).run (bankQ.run y) =
      ⟨bankQ.run y,h⟩ := by
    apply Fin.ext
    apply exactFiniteTagLookupProgram_value
    exact List.mem_map.mpr ⟨⟨_,h⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  simp only [c1BankPairQ, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, getDP_run, constant_run,
    projectSecond_run, hh, Expr.decodePerm_code, Option.getD_some]
  rw [hi]


end SymPlGH.Paper.Section14Record
