module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombCols
public import SymPlGH.Evaluation.Odd.Record.JoinColumnsFoldAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of a join of a comb at keys on columns, at the members of a family

Lemma 15.24 (the join of the corner families; the passage coefficients act on values and return to
columns by renewal), Lemmas 15.17 and 15.24.

`PhaseFamily.combNode_evalC`: at a join `A b` of a comb read at the member `i` of a family of the phase calculation
over an abstract action, the letter `b` read at the member `j` reached at the right end of `A`, on a word of read
pieces: when the candidate keys split into the derived keys of the left child and the actions of the letter, and the
passage keys of the node into those of the left child and of the letter, the value of the join with the extension
`combX` is the value of the corner family of the node at the keys `nodeList`, with the record of the node; the family
is linearly independent, its members are projected candidates and its labels are labels of the left child followed by
labels of the letter. The keys, schemes and post-join step are those of `CornerCombCols`; the family of the node is
that of `PhaseFamily.joinNode_evalC`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace PhaseFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

open VerificationData (classThreeCycles)
open VerShared (combSchemes_splits_nodeListC schemeSplitsC_append)
open VerShared (classAverageOp permOp opCoords chainOn candFam clsL clsR)

local notation "c₀" => Fintype.card R.Reg

/-- **The value of a join of a comb with the extension `combX`, at keys on columns** (Section 15),
at the members of a family. At a join `A b` read at the member `i` (the letter `b` at the member `j` reached at the
right end of `A`), on a word of read pieces: the children carry the tables of their corner families at the keys
`nodeList S₁ C₁ Pi₁ Dr₁ Ls₁` and `letterOps … S₂ Xs Pi₂ Dr₂` with their records; the static keys `opsS` of the node
are split by `schS` and carry the class three-cycles and the identity; every candidate `Cand e g` acts on chain
composites as `∑ k', (Dr₁ e b k' g ·) ⋆ (Xs k' ·)` and keeps right-linear vectors right-linear; every passage key
`PiM a k'' k` acts as `∑ k', (Pi₁ a k' k ·) ⋆ (Pi₂ a k'' k' ·)` and maps the right-linear vectors fixed by the corner
of the node to such vectors. Then the value of the join is the value of the corner family of the node at the keys
`nodeList opsS (candList Cand) PiM Dr []`, `Dr` the products of the flagged keys among the identity and the projected
candidates with the passage keys, with the record of the node. The family of the node is linearly independent, its
members are projected candidates `𝔇 (f₁ a ⋆ f₂ c)`, and its labels are labels of the left child followed by labels of
the letter. -/
theorem combNode_evalC (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (i j : F.ι)
    (A₁ : List (Fin V.pieces)) (b : Fin V.pieces) (htr : F.trm i A₁ = some j) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin (A₁ ++ [b]).length → Cl)
    (hcls : ∀ a a', cls a = cls a' → (A₁ ++ [b]).get a = (A₁ ++ [b]).get a')
    (hU : (F.F i).LiveWord (A₁ ++ [b])) (hBj : (F.F j).LiveWord [b])
    (D : (F.F i).NMor [] (A₁ ++ [b])) (hD : D.ω = opCoords (A₁ ++ [b]) (V.classAverageOp (A₁ ++ [b]) cls))
    (D₁ : (F.F i).NMor [] A₁) (hD₁ : D₁.ω = opCoords A₁ (V.classAverageOp A₁ (clsL A₁ [b] cls)))
    (D₂ : (F.F j).NMor [] [b]) (hD₂ : D₂.ω = opCoords [b] (V.classAverageOp [b] (clsR A₁ [b] cls)))
    (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (hℓ₁ : ∀ ℓ ∈ ℓ₁, ℓ.length = A₁.length) (hℓ₂ : ∀ ℓ ∈ ℓ₂, ℓ.length = [b].length)
    (hf₁ : IsCornerFamily laws (PhaseComp.stateMat A₁ D₁) (PhaseComp.labelFamily A₁ D₁ ℓ₁))
    (hf₂ : IsCornerFamily laws (PhaseComp.stateMat [b] D₂) (PhaseComp.labelFamily [b] D₂ ℓ₂))
    {d n₁ n₂ : ℕ}
    (S₁ C₁ Ls₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base))))
    (Pi₁ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base)))
    (Dr₁ : Fin n₁ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim (A₁.map V.base)))
    (S₂ : List (ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base))))
    (Xs : Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (Pi₂ : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base)))
    (e₁ e₂ : CombExt.CombE L.K) (he₁ : e₁.1.1 = S₁.length ∧ e₁.1.2.1 = C₁.length ∧ e₁.2.1.length = n₁)
    (he₂ : e₂.1.1 = S₂.length ∧ e₂.1.2.1 = d ∧ e₂.2.1.length = n₂ ∧ e₂.1.2.2 = b.val)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) L.K)) (schS : List (List Term))
    (hsS : V.SchemeSplitsC A₁ [b] (opsS.map (mkey R)) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁)
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂) schS)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) (hvs : V.VSchemeSplits A₁ [b] vops vops₁ vops₂ vsch)
    (tests : List (Fin opsS.length)) (gram : Fin opsS.length) (hgram : opsS.get gram = 1)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) →
        ∃ q, PhaseComp.stateMat (A₁ ++ [b]) S = opsS.get (tests.get q))
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) ∧
        PhaseComp.stateMat (A₁ ++ [b]) S = opsS.get (tests.get q))
    (Cand : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) L.K)
    (PiM : Fin V.pieces → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)))
    (hCand : ∀ e g X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      Cand e g * chainOn A₁ [b] X₁ X₂ = ∑ k', chainOn A₁ [b] (Dr₁ e b k' g X₁) (Xs k' X₂))
    (hPiM : ∀ a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      PiM a k'' k (chainOn A₁ [b] X₁ X₂) = ∑ k', chainOn A₁ [b] (Pi₁ a k' k X₁) (Pi₂ a k'' k' X₂))
    (hCandRL : ∀ e g (v : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → R.RightLinVec laws (Cand e g * v))
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) L.K)
    (h𝔇eq : PhaseComp.stateMat (A₁ ++ [b]) D = 𝔇)
    (hPiCorner : ∀ a k' k (v : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → 𝔇 * v = v → R.RightLinVec laws (PiM a k' k v) ∧ 𝔇 * PiM a k' k v = PiM a k' k v)
    (h𝔇 : R.adj 𝔇 = 𝔇) :
    ∃ labs : List (List (ℕ × ℕ)),
      (∀ ℓ ∈ labs, ℓ.length = (A₁ ++ [b]).length) ∧
      IsCornerFamily laws 𝔇 (PhaseComp.labelFamily (A₁ ++ [b]) D labs) ∧
      JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces) schS vsch (tests.map Fin.val)
          gram.val
          ((semTabC R (PhaseComp.labelFamily A₁ D₁ ℓ₁) (CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁),
            vTab R (PhaseComp.labelFamily A₁ D₁ ℓ₁) vops₁, ℓ₁), e₁)
          ((semTabC R (PhaseComp.labelFamily [b] D₂ ℓ₂)
              (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂),
            vTab R (PhaseComp.labelFamily [b] D₂ ℓ₂) vops₂, ℓ₂), e₂) =
        ((semTabC R (PhaseComp.labelFamily (A₁ ++ [b]) D labs)
            (CombExt.nodeList (opsS.map (mkey R)) (CombExt.candList fun e g => mkey R (Cand e g)) PiM
              (fun c a k' g => mkey R ((1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇).get
                ((CombExt.opSel (PhaseComp.labelFamily (A₁ ++ [b]) D labs)
                  (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).get c)) * PiM a k' g) []),
          vTab R (PhaseComp.labelFamily (A₁ ++ [b]) D labs) vops, labs),
          ((opsS.length, n₁ * d, e₂.1.2.2),
            ((CombExt.opSel (PhaseComp.labelFamily (A₁ ++ [b]) D labs)
              (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
            e₁.2.2 ++ [((CombExt.opSel (PhaseComp.labelFamily (A₁ ++ [b]) D labs)
              (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
              CombExt.opCoordL (PhaseComp.labelFamily (A₁ ++ [b]) D labs)
                (1 :: CombExt.candList fun e g => 𝔇 * Cand e g * 𝔇))]))) ∧
      LinearIndependent L.K (PhaseComp.labelFamily (A₁ ++ [b]) D labs) ∧
      (∀ k, ∃ α, PhaseComp.labelFamily (A₁ ++ [b]) D labs k =
        𝔇 * candFam A₁ [b] (PhaseComp.labelFamily A₁ D₁ ℓ₁) (PhaseComp.labelFamily [b] D₂ ℓ₂) α) ∧
      ∀ ℓ ∈ labs, ∃ a ∈ ℓ₁, ∃ c ∈ ℓ₂, ℓ = a ++ c := by
  classical
  -- the keys of the node
  have hsX := combSchemes_splits_nodeListC (V := V) A₁ [b] b S₁ C₁ Ls₁ Pi₁ Dr₁ S₂ Xs Pi₂ Dr₂
    (fun e g => mkey R (Cand e g)) PiM hCand hPiM
  have hs := schemeSplitsC_append (V := V) A₁ [b] (opsS.map (mkey R)) _ _ _ schS _ hsS hsX
  set Ks := opsS.map (mkey R) ++ (1 :: (CombExt.candList (fun e g => mkey R (Cand e g)) ++ CombExt.piList PiM))
    with hKs
  have hle : opsS.length ≤ Ks.length := by
    rw [hKs, List.length_append, List.length_map]
    exact Nat.le_add_right _ _
  have hgetK : ∀ q : Fin opsS.length, Ks.getD (Fin.castLE hle q) 0 = mkey R (opsS.get q) := fun q => by
    rw [Fin.val_castLE, hKs, List.getD_append _ _ _ _ (by rw [List.length_map]; exact q.isLt), getD_map_mkey,
      List.getD_eq_getElem _ _ q.isLt, List.get_eq_getElem]
  have hgram' : Ks.getD (Fin.castLE hle gram) 0 = mkey R 1 := by rw [hgetK, hgram]
  have hlenT : (tests.map (Fin.castLE hle)).length = tests.length := List.length_map _
  let W : Fin (tests.map (Fin.castLE hle)).length → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ [b]).map V.base)) L.K := fun q => opsS.get (tests.get (Fin.cast hlenT q))
  have hWk : ∀ q, Ks.getD ((tests.map (Fin.castLE hle)).get q) 0 = mkey R (W q) := fun q => by
    have e : (tests.map (Fin.castLE hle)).get q = Fin.castLE hle (tests.get (Fin.cast hlenT q)) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [e, hgetK]
  have hW1' : ∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) →
        ∃ q, PhaseComp.stateMat (A₁ ++ [b]) S = W q := fun g hg S hS => by
    obtain ⟨q, hq⟩ := hW1 g hg S hS
    refine ⟨Fin.cast hlenT.symm q, ?_⟩
    rw [hq]
    simp only [W, Fin.cast_cast, Fin.cast_eq_self]
  have hW2' : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] (A₁ ++ [b]),
      S.ω = opCoords (A₁ ++ [b]) (V.permOp (A₁ ++ [b]) g) ∧
        PhaseComp.stateMat (A₁ ++ [b]) S = W q := fun q => hW2 (Fin.cast hlenT q)
  have hne₁ : CombExt.nodeList S₁ C₁ Pi₁ Dr₁ Ls₁ ≠ [] := by simp [CombExt.nodeList]
  have hne₂ : CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) S₂ Xs Pi₂ Dr₂ ≠ [] := by
    simp [CombExt.letterOps, CombExt.nodeList]
  have htests : (tests.map (Fin.castLE hle)).map Fin.val = tests.map Fin.val := by
    rw [List.map_map]
    rfl
  have key := joinNode_evalC hA hF hAL i j A₁ [b] htr cls hcls hU hBj D hD D₁ hD₁ D₂ hD₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ hf₁ hf₂
    Ks _ _ hne₁ hne₂ _ hs vops vops₁ vops₂ vsch hvs rfl (tests.map (Fin.castLE hle)) (Fin.castLE hle gram) hgram' W
    hWk hW1' hW2' _ rfl
  dsimp only at key
  obtain ⟨hlen, hfam, hT, hVT, hli, hrep, hcat⟩ := key
  rw [htests] at hlen hfam hT hVT hli hrep hcat
  simp only [Fin.val_castLE] at hlen hfam hT hVT hli hrep hcat
  rw [h𝔇eq] at hfam hrep
  refine ⟨_, hlen, hfam, ?_, hli, hrep, hcat⟩
  have hsch : (CombExt.combX (recPres L) R.conj c₀ d V.pieces).schP.run (e₁, e₂) =
      CombExt.combSchemes c₀ d V.pieces S₁.length C₁.length n₁ S₂.length d n₂ b := by
    rw [CombExt.combX_schP_run, he₁.1, he₁.2.1, he₁.2.2, he₂.1, he₂.2.1, he₂.2.2.1, he₂.2.2.2]
  have hPi : ∀ a k' k j', PiM a k' k (PhaseComp.labelFamily (A₁ ++ [b]) D _ j') ∈
      Submodule.span L.K (Set.range (PhaseComp.labelFamily (A₁ ++ [b]) D _)) := fun a k' k j' => by
    obtain ⟨h1, h2⟩ := hPiCorner a k' k _ (hfam.1 j').1 (hfam.1 j').2
    rw [← h2]
    exact hfam.2 _ h1
  have hpost := CombExt.combPost_joinC laws _ 𝔇 h𝔇 hfam e₁ e₂ he₁.2.2 opsS Cand PiM hCandRL hPi _
    (fun c v _ => rfl)
  have hlenS : schS.length = opsS.length := by rw [hsS.1, List.length_map]
  unfold JoinProg.joinValX JoinProg.joinValXp JoinProg.joinValXv
  rw [hsch, CombExt.combX_testsP_run, List.append_nil]
  unfold JoinProg.joinVal
  dsimp only
  rw [hT, hVT, CombExt.combX_postP_run, hlenS, hpost]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only [hKs, CombExt.nodeList, List.append_nil, semTabC_append, List.append_assoc]

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
