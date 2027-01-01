module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCount

/-!
# The data of the block count of the Gram scalar (Lemma 15.17)

See Lemma 15.17.

`BlockCountData R F b` bundles the premises of `gram_of_blockCount`: columns `g` closing the head traces with a real
eigenvalue `k`, and a count family `B_a` (under `F`, summing to `F`) on which the synthesis acts by scalars `s_a` with
`tr B_a = conj(s_a) ε_a`, and the block count `(Σ_(a live) ε_a) k b = tr F`. For a real `b`, a scalar Gram `c P` and a
head `F = Σ_h e_h R_h ≠ 0` with `tr F ≠ 0`, it gives a `OneColumnWitness R F b` (`BlockCountData.exists_witness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The data of the block count** (Lemma 15.17: the closure by an orthonormal basis of the centre corner, the count by
its block points). -/
structure BlockCountData (R : H → Matrix Y Y ℂ) (F : Matrix Y Y ℂ) (b : ℂ) : Type 1 where
  /-- The closure index set. -/
  X : Type
  [fintypeX : Fintype X]
  /-- The closing columns. -/
  g : Matrix H X ℂ
  /-- The closure eigenvalue. -/
  k : ℂ
  hkr : star k = k
  hcl : ∀ h, ∑ x, g h x * ((colAct R g x)ᴴ * F).trace = k * ((R h)ᴴ * F).trace
  /-- The count index set. -/
  Bk : Type
  [fintypeBk : Fintype Bk]
  [decEqBk : DecidableEq Bk]
  /-- The count family. -/
  B : Bk → Matrix Y Y ℂ
  /-- The block scalars. -/
  s : Bk → ℂ
  /-- The block counits. -/
  ε : Bk → ℂ
  hBF : ∀ a, B a * F = B a
  hblock : ∀ a, B a * ∑ x, ((colAct R g x)ᴴ * F).trace • colAct R g x = s a • B a
  htrB : ∀ a, (B a).trace = star (s a) * ε a
  hsum : ∑ a, B a = F
  hcount : (∑ a ∈ Finset.univ.filter (fun a => B a ≠ 0), ε a) * (k * b) = F.trace

attribute [instance] BlockCountData.fintypeX BlockCountData.fintypeBk BlockCountData.decEqBk

/-- **A one-column witness from the data of the block count.** -/
theorem BlockCountData.exists_witness {R : H → Matrix Y Y ℂ} {F : Matrix Y Y ℂ} {b c : ℂ}
    (W : BlockCountData R F b) (hbr : star b = b) (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ)
    (hf : F = ∑ h, e h • R h) (hT : F.trace ≠ 0) (hF0 : F ≠ 0) :
    Nonempty (OneColumnWitness R F b) :=
  witness_of_gram R e F (gram_of_blockCount R e F hg hf W.g W.hcl W.hkr hbr W.B W.s W.ε W.hBF W.hblock W.htrB
    W.hsum W.hcount hT) hf hF0

end SymPlGH.Evaluation.Odd.Codes
