module

public import SymPlGH.Paper.Section14PlusRotSideChainProof
public import SymPlGH.Paper.Section14PlusRotStartHA
public import SymPlGH.Paper.Section14PlusTransReaderPair

/-!
# The chains of the sides at the valuations `RotStartA` (Lemma 14.36, with Lemma 14.43)

The transport of a side of a map of a rotated form with its current legs bent and the chain of the side agree
(`rotSideChain_denC_eq`) at every valuation giving the local tensors of the maps of rotated forms the list `1` or
nothing and the readers at the sources of inclusions nothing, so at every valuation of `RotStartA`; the current `M` of
the wire of the target of the side, transported past the ports `Q`, is the current `N` of the wire of its source: the
transport past the ports is the transport past their string (`trF_pws`), the string of `Q` being the string that the
side carries back across (`pws_dualPorts`). So the input `hchain` of `nodeSimStepCI'_rotMap_of` holds at the legs of
the discs, where the hypotheses of the chains (`RotSideHyps`) hold at the node (`rotStart_hchain`); their field `legs`
is the shape of the legs of the discs at a map of a rotated form (`rotSideHyps_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {d : ℕ}

/-- **The legs of the discs at a map of a rotated form** (the field `legs` of `RotSideHyps`). -/
theorem rotSideHyps_legs {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) :
    ∀ j' o a, Record.discLeg Cat K r i j' o a =
      if j' < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr r.program a, false) :=
  discLeg_rotMap Cat K r hi

variable {Cat K r}

/-- **The transport of the current of the target of a side that is a map `β` past the ports is the current of its
source.** -/
theorem sideSpec_trF (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) {ws : WordProgram}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i ji ja : ℕ} {c₁ : List Item} {uS uT : Word}
    {sp : RotSide P} {N M : ℕ}
    (hs : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) uS uT (some sp))
    (hsrc : sp.incl.src = [(N, true)]) (htgt : sp.adj.tgt = [(M, true)]) :
    Cat.trF ws (dualPorts (Cat.ports ws c₁)) M = N := by
  obtain ⟨a, b, N', x, y, -, -, -, -, ha, -, htr, hb, -, -, rfl⟩ := hs
  simp only at hsrc htgt
  rw [ha] at hsrc
  rw [hb] at htgt
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hsrc htgt
  subst hsrc htgt
  rw [trF_pws hnil happ, pws_dualPorts]
  exact htr

/-- **The input `hchain` of `nodeSimStepCI'_rotMap_of` at the valuations `RotStartA c₁`**, from the agreement of the
transports of the sides with their chains (`rotSideChain_denC_eq`) under the hypotheses of the chains at the node. -/
theorem rotStart_hchain (Dt : PTData P.R.signature d) (c₁ : Fin d) {dimE : ℕ → ℕ} (cands : Bool → List Letter)
    (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hcl : Cat.BankClosed) (jA jI : Bool → ℕ → ℕ) {i tR tL j k : ℕ}
    (hH : RotSideHyps Cat r.program (Record.discLeg Cat K r) Dt c₁ dimE i) :
    ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL ss,
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) = some ss →
      ∀ (isR : Bool) (sp : RotSide P) (N M : ℕ), (if isR then oR else oL) = some sp → sp.incl.src = [(N, true)] →
        sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ RotStartA c₁,
        Dt.denC P.X (Cat.plusProgram r.program) ρ
            (bendE Cat r.program (dualPorts (Cat.ports r.program cJ.1)) N M
              (Cat.transF r.program (dualPorts (Cat.ports r.program cJ.1)) M)) α
            (transFKeys i isR 0 (dualPorts (Cat.ports r.program cJ.1)).length) =
          Dt.denC P.X (Cat.plusProgram r.program) ρ
            (rotChainE Cat r.program sp.side sp.incl (ss.map (if isR then Prod.fst else Prod.snd)) sp.adj
              (rotPorts Cat r.program cJ.1)) α
            (rotChainKeys (Record.discLeg Cat K r) i isR (Cat.ports r.program cJ.1).length
              (rotPorts Cat r.program cJ.1).length jA jI (some sp)) := by
  intro cJ cR cL cLt cRt hnode oR oL ss sR sL hss isR sp N M hsp hsrc htgt ρ α hα
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := hnode
  have hone := rotStartA_subset_rotListOne c₁ hα
  cases isR with
  | true =>
      simp only [↓reduceIte] at hsp
      subst hsp
      exact rotSideChain_denC_eq Cat r.program (Record.discLeg Cat K r) cands hH hcl jA jI true hc sR hsrc htgt (sideSpec_trF hnil happ sR hsrc htgt)
        (oO := oL) hss ρ α hone (fun _ => rotStartA_rot_some c₁ hα _ _ _)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      subst hsp
      exact rotSideChain_denC_eq Cat r.program (Record.discLeg Cat K r) cands hH hcl jA jI false hc sL hsrc htgt (sideSpec_trF hnil happ sL hsrc htgt)
        (oO := oR) hss ρ α hone (fun _ => rotStartA_rot_some c₁ hα _ _ _)

/-! ## The field `cup_perm` at the expansion -/

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The cup of a current of a bank has permutation one** (the field `cup_perm` of `RotSideHyps` at the expansion):
both orientations of the current have permutation one (`plusSigma_bankCurrent`). -/
theorem plus_cup_perm {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    letI := (plusPTData X R ex).grp
    wordPerm (plusPTData X R ex).σ [plusLo X R ex (M, false), plusLo X R ex (M, true)] = 1 := by
  letI := (plusPTData X R ex).grp
  simp only [wordPerm_cons, wordPerm_nil]
  have h1 := plusSigma_bankCurrent X R ex hM false
  have h2 := plusSigma_bankCurrent X R ex hM true
  have e1 : (plusPTData X R ex).σ (plusLo X R ex (M, false)) = 1 := h1
  have e2 : (plusPTData X R ex).σ (plusLo X R ex (M, true)) = 1 := h2
  rw [e1, e2]
  simp

end Plus

end SymPlGH.Paper.Section14Record
