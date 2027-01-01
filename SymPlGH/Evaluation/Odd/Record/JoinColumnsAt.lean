module

public import SymPlGH.Evaluation.Odd.Record.JoinColumns
public import SymPlGH.Evaluation.Odd.Record.JoinNodeAt
public import SymPlGH.Evaluation.Odd.Record.JoinSemantic
/-!
# The tables of keys acting on columns at a join, at a member

Lemma 15.24 (at a join, tensor the two child matrices, contract the common indices and sandwich with the stored
inclusions of the child bases on both sides).

`PhaseComp.joinTables_semTabC`: at a member `C` of the phase calculation over an abstract action, **at a node
`A ++ B` of a word of read pieces whose halves carry corner families with their tables at keys acting on columns, with
a scheme splitting the keys of the node, test keys the actions of exactly the class three-cycles and a Gram key `1`,
the step of the fold prints the tables, at the keys of the node, of the family of projected candidates, a corner
family**. The keys, their tables and the candidate blocks are those of `JoinColumns` (`ColKey`, `semTabC`,
`SchemeSplitsC`, `candProgram_semTabC`, `blocksOf_joinC`); the projected candidates are those of
`PhaseComp.join_projected`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (isUnit_gam classThreeCycles blocksOf_joinC)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp candFam candProgram_semTabC)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The step of the fold at a join prints the tables, at keys on columns, of the family of projected candidates**
(Section 15) at a member: the halves `A`, `B` carry corner families `f₁`, `f₂` of `𝔇₁`, `𝔇₂` with
their tables at the key lists `Ks₁`, `Ks₂` (non-empty); the node `A ++ B`, a word of read pieces, is read through `y`
acting on chain composites as `𝔇₁ ⋆ 𝔇₂`; the scheme splits the keys `Ks` of the node, numbered by `Fin N`; the test
keys are the matrices `W`, the actions of exactly the class three-cycles, and the Gram key is `1`. Then the step prints
the tables at `Ks` of the flagged projected candidates `𝔇 (f₁ a ⋆ f₂ b)`, a corner family of the node. -/
theorem joinTables_semTabC (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsCornerFamily laws 𝔇₁ f₁) (hf₂ : IsCornerFamily laws 𝔇₂ f₂)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (B₁.map V.base))))
    (hne₁ : Ks₁ ≠ []) (hne₂ : Ks₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplitsC A₁ B₁ Ks Ks₁ Ks₂ sch)
    {N : ℕ} (hN : Ks.length = N) (tests : List (Fin N)) (gram : Fin N) (hgram : Ks.getD gram 0 = mkey R 1)
    (W : Fin tests.length → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hWk : ∀ q, Ks.getD (tests.get q) 0 = mkey R (W q))
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ q, stateMat (A₁ ++ B₁) S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W q) :
    let c := candFam A₁ B₁ f₁ f₂
    let f := fun s => stateMat (A₁ ++ B₁) D * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) = semTabC R f Ks ∧
      IsCornerFamily laws (stateMat (A₁ ++ B₁) D) f := by
  intro c f
  have hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a) := fun a => (hf₁.1 a).1
  have hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b) := fun b => (hf₂.1 b).1
  obtain ⟨hproj, hfam⟩ := join_projected hA hAL A₁ B₁ hU cls hcls D hD y hy 𝔇₁ 𝔇₂ hjoin (Set.range f₁)
    (Set.range f₂) (by rintro _ ⟨a, rfl⟩; exact hf₁.1 a) (by rintro _ ⟨b, rfl⟩; exact hf₂.1 b) hf₁.2 hf₂.2 c
    (fun α => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
      simp [c, candFam])
    W hW1 hW2
  refine ⟨?_, hfam⟩
  let Bs : Fin N → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOfC R c (Ks.getD o 0)
  have hct := candProgram_semTabC A₁ B₁ f₁ f₂ hcRL₁ hcRL₂ Ks Ks₁ Ks₂ hne₁ hne₂ sch hs hN
  have hBg : Bs gram = blocksOf R c 1 := by
    show blocksOfC R c (Ks.getD gram 0) = blocksOf R c 1
    rw [hgram, blocksOfC_mkey]
  have hT : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := by
    funext r
    show blocksOfC R c (Ks.getD (tests.get r) 0) = blocksOf R c (W r)
    rw [hWk, blocksOfC_mkey]
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hT]
    exact isUnit_gam (laws := laws) c W
  have hcore := coreProgram_correct (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg, hT] at hcore
  have hj : joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
      (semTabC R f₁ Ks₁) (semTabC R f₂ Ks₂) =
      (coreProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        (coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram) := by
    simp only [joinTables]
    rw [hct]
  rw [hj, hcore]
  have hout : ∀ o : Fin N, outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (Bs o) =
      blocksOfC R f (Ks.getD o 0) := fun o =>
    (blocksOf_joinC c W (stateMat (A₁ ++ B₁) D) hproj (Ks.getD o 0)).symm
  simp only [hout]
  apply List.ext_get (by simp [semTabC, hN])
  intro o h1 h2
  have ho : o < Ks.length := by simpa [semTabC] using h2
  simp [semTabC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
