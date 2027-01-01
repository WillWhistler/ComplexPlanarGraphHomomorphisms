module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# The bimodule matrix of a map read at the last two slots (Lemma 15.17 of the base change; Lemma 15.16)

Lemma 15.17 (in the proof, the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)`;
the bimodule `X_` read through the opened word), Lemma 15.16 (the padding: the coordinates of the
bimodules of the words).

For a map `φ` of the words in opened carriers read at the last two slots as `f` (`PairReads`), with the coordinate
isometry `G_w = W_w ι_w` of a word (the opening `W_w` of its carrier after the identification `ι_w = wordIso w` of the
word with its opening):

* `mat_eq_of_pairReads`: **the bimodule matrix of `φ` is `ι_vᴴ (W_vᴴ cmp(M) W_u) ι_u = G_vᴴ cmp(M) G_u`**, `M` the
  frame matrix opened by the slots before the last two with `f` on the last two slots (`PairOpened`), `cmp` the
  compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` to the regular range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

variable {R hV hp P pass}

/-- **The bimodule matrix of a map read at the last two slots** is `ι_vᴴ (W_vᴴ cmp(M) W_u) ι_u`, `M` opened by the slots
before the last two with the reading `f` on the last two. -/
theorem mat_eq_of_pairReads {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) :
    ∃ M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ, PairOpened sort M f ∧
      BimCat.mat φ.hom = (BimCat.mat (wordIso R hV hp P pass v).hom)ᴴ *
        (show Matrix (wordOpen R hV hp P pass v).bim.ι (wordOpen R hV hp P pass u).bim.ι ℂ from
          (wordData R hV hp P pass v).Wᴴ *
            (show Matrix (Fin k × (wordData R hV hp P pass v).Y) (Fin k × (wordData R hV hp P pass u).Y) ℂ from
              FrameBank.cmp (R := R) M) * (wordData R hV hp P pass u).W) *
          BimCat.mat (wordIso R hV hp P pass u).hom := by
  obtain ⟨M, -, hpo, -, g, hb, hgM, e⟩ := h
  refine ⟨M, hpo, ?_⟩
  have hφ : φ.hom = (wordIso R hV hp P pass u).hom ≫ wordTransport R hV hp P pass φ.hom ≫
      (wordIso R hV hp P pass v).inv := by
    simp [wordTransport]
  have hinv : BimCat.mat (wordIso R hV hp P pass v).inv = (BimCat.mat (wordIso R hV hp P pass v).hom)ᴴ := by
    rw [← adj_wordIso, BimCat.mat_adj]
  rw [hφ, BimCat.mat_comp, BimCat.mat_comp, e, hinv]
  subst hgM
  rfl

end SymPlGH.Evaluation.Odd.Fine
