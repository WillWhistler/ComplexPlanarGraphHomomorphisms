module

public import SymPlGH.Paper.Section14PlusDiscFamilyCheckFold

/-!
# Imposing a list of equalities after a support fold

The first fold prints a frame of the relaxed support. The second uses this frame
as its domain. It imposes all the equalities at once with a block of definitions
per equality, even when the two queries use a different alphabet from the tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record

variable {C : Type} {d q r : ℕ} (bits : BitEncoding C) (op : Fin d → Fin d → Fin d → Fin d)
  {arity : C → ℕ} (dom named : (x : C) → (Fin (arity x) → Fin d) → Prop)

/-- Equality tests valid on a domain. Each pair of labels denotes one equality.
The marker program specifies how many of the pairs to read. -/
structure FoldChecks (q : ℕ) where
  marks : Program C (List Unit) bits (listBitEncoding unitBitEncoding)
  lab : (x : C) → ℕ → (Fin (arity x) → Fin d) → Fin q
  query : Program ((C × ℕ) × List (Fin d)) (Fin q)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding q)
  read : ∀ x, ∀ l < 2 * (marks.run x).length, ∀ a, dom x a → query.run ((x, l), List.ofFn a) = lab x l a
  cong : ∀ x, ∀ l < 2 * (marks.run x).length, LabelCongruence op (dom x) (lab x l)
  pair : ∀ x, ∀ k < (marks.run x).length,
    PreservesRelation op (fun z => dom x z ∧ lab x (2 * k) z = lab x (2 * k + 1) z)
  iff_named : ∀ x z, dom x z → (named x z ↔ ∀ k < (marks.run x).length, lab x (2 * k) z = lab x (2 * k + 1) z)

variable {bits op dom named}
  {R T : (x : C) → (Fin (arity x) → Fin d) → Prop}

theorem SupportFoldProgram.preserves (P : SupportFoldProgram bits d r op arity R)
    (hmal : IsMalTsev op) (x : C) : PreservesRelation op (R x) := by
  rw [show R x = _ from funext fun z => propext (P.last x z)]
  exact (P.hyps x).closed_all hmal _ (Nat.sub_lt (List.length_pos_of_ne_nil (P.nonempty x)) Nat.one_pos)

/-- Check the equalities on the frame printed for `R`. Congruences and closure
of equalities restrict from the larger domain to `R`. -/
def FoldChecks.restrict [NeZero r] (G : FoldChecks bits op dom named q) (fallback : Fin d)
    (hmal : IsMalTsev op) (P : SupportFoldProgram bits d r op arity R)
    (hsub : ∀ x z, R x z → dom x z)
    (ht : ∀ x z, T x z ↔ named x z ∧ R x z) : SupportFoldProgram bits d q op arity T where
  dom := R
  base := fun _ _ _ => False
  lab := G.lab
  query := G.query
  frames := (P.witnessProgram fallback).fanout (constant bits _ [])
  defs := (gateDefsProgram q unitBitEncoding).comp G.marks
  hyps := fun x => by
    simp only [Program.fanout_run, constant_run, Program.comp_run, gateDefsProgram_run]
    have hw := P.witnessProgram_for fallback hmal x
    have hclosed := P.preserves hmal x
    refine CheckFold.gateDefs_hyps hmal ⟨hw.1, hw.2.1, hw.2.2⟩ hclosed ?_ ?_ ?_
    · intro l hl a b c a' b' c' ha hb hc ha' hb' hc'
      exact G.cong x l hl a b c a' b' c' (hsub x _ ha) (hsub x _ hb) (hsub x _ hc)
        (hsub x _ ha') (hsub x _ hb') (hsub x _ hc')
    · intro k hk a b c ha hb hc
      exact ⟨hclosed a b c ha.1 hb.1 hc.1,
        (G.pair x k hk a b c ⟨hsub x _ ha.1, ha.2⟩ ⟨hsub x _ hb.1, hb.2⟩ ⟨hsub x _ hc.1, hc.2⟩).2⟩
    · exact fun l hl a ha => G.read x l hl a (hsub x _ ha)
  nonempty := fun x => by
    rw [Program.comp_run, gateDefsProgram_run]
    exact List.ne_nil_of_length_pos (by rw [length_gateDefs]; omega)
  last := fun x z => by
    rw [Program.comp_run, gateDefsProgram_run]
    have hden := CheckFold.gateDefs_denotes (R x) (G.lab x) (G.marks.run x).length
    rw [foldRel_eq_of_denote hden _ (by rw [length_gateDefs]; omega)]
    have hlen : (gateDefs q (G.marks.run x).length).length - 1 = gateStart q (G.marks.run x).length + 0 := by
      rw [length_gateDefs]
      unfold gateStart
      omega
    rw [hlen, CheckFold.gateRel_last, CheckFold.GateDom, ht x z, and_comm]
    exact and_congr_right fun hz => G.iff_named x z (hsub x z hz)


end SymPlGH.Evaluation.Summation
