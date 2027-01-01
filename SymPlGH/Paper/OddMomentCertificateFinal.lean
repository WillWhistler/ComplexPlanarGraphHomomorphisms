module

public import SymPlGH.Paper.OddMomentCertificateTheorem
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.Paper.OddMomentCertificateCalc

/-!
# Theorem 43.4 (containment, nonzero moment at an odd degree)

Let `H` be a twinned Hadamard matrix of the nonbipartite kind whose Hadamard factor has order at least
two, with a nonzero moment at an odd degree (a code of the branch `ordinaryOdd` denoting an ordinary
sheet), with scalar `1` and a choice with unit diagonal of period `ℓ` (Section 43.1). Let a certificate
of this case (Section 43.3, with no numbering, `𝒩 = ℂ`), completed, have a true sentence: the
certificate `Z` at the colour wire of the synchronised power, whose given tensors are those of
Section 43.1 computed from the code, with `Z.Sentence`. Then `H` has finite type, and the certified
space `Z.V`, read at the colours, contains the power `pw(f)` of the value `f` of every connected gadget
of `H` with two terminals whose degrees are positive multiples of `ℓ`.

`theorem_43_4_scale` is the same statement for any scalar: the value is `c' f` with `c' ≠ 0` a power of
a diagonal entry and `f` with values in `ℚ(ζ_ℓ)`, and `Z.V` contains `pw(f)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
open SymPlGH.Decision.Compile.Bal.OrdPal (nCls clsN posRep)
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.RealTest
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile
open PlanarHom SymPlGH

theorem wf_XT {q : ℕ} {giv : List (ℕ × FM)} (Z : Cert q giv) (hZ : Z.Holds) (n : ℕ) :
    ∀ l, Lt.rem l ∈ Z.XT n → l < Z.K.nRem := by
  intro l hl
  simp only [Cert.XT, List.mem_flatten, List.mem_replicate] at hl
  obtain ⟨X, ⟨-, rfl⟩, hX⟩ := hl
  exact hZ.wfXC l hX

theorem iso_XT {q : ℕ} {giv : List (ℕ × FM)} (Z : Cert q giv) (hZ : Z.Holds) (n : ℕ) :
    ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n) := by
  have h := Calc.enc_isometry Z.K hZ.wf hZ.remRel hZ.exRel (Z.XT n) (wf_XT Z hZ n)
  simpa only [sz_XT] using h

/-- **Theorem 43.4, for any scalar.** -/
theorem theorem_43_4_scale {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) [NeZero (nCls c)]
    (Z : Cert (OrdPal.qRAt OrdPal.PeriodFn.least c) (givFM (readG (psiT c (envOf L)) (givT c (envOf L)))))
    (hZ : Z.Sentence (nCls c) (OrdPal.ordLAt OrdPal.PeriodFn.least c)) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * OrdPal.ordLAt OrdPal.PeriodFn.least c) →
        ∃ (f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (OrdPal.ordLAt OrdPal.PeriodFn.least c)) (c' : ℂ), c' ≠ 0 ∧
          (∃ (x₀ : Fin q) (n : ℕ), c' = P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ n) ∧
          (∀ x y, P.field.complexEmbedding (t x y) = c' * (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (OrdPal.ordLAt OrdPal.PeriodFn.least c) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (OrdPal.ordLAt OrdPal.PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c)) f w :=
  cert_43_4_of P c L hb hd hS hD Z hZ (iso_XT Z hZ.1) fun hf => Cert.inCtx_genE Z hZ.1 hf

/-- **Theorem 43.4 (containment, nonzero moment at an odd degree).** -/
theorem theorem_43_4 {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) [NeZero (nCls c)]
    (hsc : ∃ Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      Lf.scale = 1 ∧ SymPlGH.Paper.OddMomentSharp.IsUnitPeriod Lf (OrdPal.ordLAt OrdPal.PeriodFn.least c))
    (Z : Cert (OrdPal.qRAt OrdPal.PeriodFn.least c) (givFM (readG (psiT c (envOf L)) (givT c (envOf L)))))
    (hZ : Z.Sentence (nCls c) (OrdPal.ordLAt OrdPal.PeriodFn.least c)) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * OrdPal.ordLAt OrdPal.PeriodFn.least c) →
        ∃ f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (OrdPal.ordLAt OrdPal.PeriodFn.least c),
          (∀ x y, P.field.complexEmbedding (t x y) = (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (OrdPal.ordLAt OrdPal.PeriodFn.least c) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (OrdPal.ordLAt OrdPal.PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c)) f w :=
  cert_43_4_scalar_of P c L hb hd hS hD hsc Z hZ (iso_XT Z hZ.1) fun hf => Cert.inCtx_genE Z hZ.1 hf

end SymPlGH.Paper.OddMomentCertificate
