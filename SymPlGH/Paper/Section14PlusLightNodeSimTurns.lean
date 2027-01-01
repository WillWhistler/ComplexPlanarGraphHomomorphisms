module

public import SymPlGH.Paper.Section14PlusLightNodeSimCases

/-!
# The cups of ports in the simulation of the expansion (Lemma 14.36, with Lemma 14.43)

At the data of the summed terms of the expansion (`plusPTData`) the values of the expansions are those of the datum of
the expansion (`plusDataAt`), read in `ℂ` through the embedding of the field. Two compressed expressions without
variables denoting the same value on strings of the datum (`CDen`) therefore agree as maps (`freeOK_plus_of_cden`). With
the hypotheses on the pieces (`PieceHyps`), the cup of the string of a node of the program and the cup of the dual of the ports of
items agree as maps with the cups of the leaves of their letters, and the hypotheses at the nodes without maps of
rotated forms hold (`lightHyps_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option maxHeartbeats 2000000 in
/-- **Two expressions without variables denoting the same value agree as maps** at the data of the summed terms of the
expansion. -/
theorem freeOK_plus_of_cden {pw : WordProgram} {c c' : CExpr (plusRD X R ex).signature} {N : NVal}
    (h0 : plusVarCount c = 0) (h0' : plusVarCount c' = 0) (hc : CDen (P := plusDataAt X R ex) pw c N)
    (hc' : CDen (P := plusDataAt X R ex) pw c' N) : FreeOK (plusPTData X R ex) (plusX X R ex) pw c c' := by
  refine ⟨h0, h0', fun u v u' v' e e' ps ps' he he' => ?_⟩
  obtain ⟨e₀, ps₀, he₀, hm⟩ := hc
  obtain ⟨e₁, ps₁, he₁, hm'⟩ := hc'
  have hE := congrArg Prod.fst (Option.some.inj (he.symm.trans he₀))
  have hE' := congrArg Prod.fst (Option.some.inj (he'.symm.trans he₁))
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
  obtain rfl := eq_of_heq hE
  obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp hE'
  obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE')
  obtain rfl := eq_of_heq hE'
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  have hC : Expr.value (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e =
      Expr.value (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e' := by
    ext y x
    rw [hm y x, hm' y x]
  have hK := ((value_matC (P := plusDataAt X R ex) e).symm.trans hC).trans (value_matC (P := plusDataAt X R ex) e')
  ext y x
  exact (plusDataAt X R ex).ι.injective (congrFun (congrFun hK y) x)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram) {dimE : ℕ → ℕ}

/-- **The cup of the string of a node of the program and the cup of the leaves of its letters agree as maps.** -/
theorem freeOK_plus_cup (h : PieceHyps Cat ws dimE) {p : ℕ} (hp : p < ws.length) :
    FreeOK (plusPTData X R ex) (plusX X R ex) (Cat.plusProgram ws) (.cup (Cat.flatAddr ws p, false))
      (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p)))) := by
  have hflat : portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) = Cat.flatW (ws.word p) := by
    simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]
  have hL : Cat.Listed (Cat.flatW (ws.word p)) := by
    have := h.port (Cat.flatAddr ws p, false)
    rwa [hflat] at this
  have h1 := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.flatAddr ws p, false) (h.dfits (h.port _))
  have h2 := cden_cupPorts h (Section14Composite.leafPorts Cat ws (Cat.flatW (ws.word p)))
  rw [hflat] at h1
  rw [pws_leafPorts _ hL] at h2
  exact freeOK_plus_of_cden rfl (plusVarCount_cupPorts Cat ws _) h1 h2

/-- **The cup of the dual of the ports of items and the cup of the leaves of the letters of the dual items agree as
maps.** -/
theorem freeOK_plus_bendCup (h : PieceHyps Cat ws dimE) (l : List Item) :
    FreeOK (plusPTData X R ex) (plusX X R ex) (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws l)))
      (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws (dualItems l)))) := by
  have h1 := cden_cupPorts h (dualPorts (Cat.ports ws l))
  have h2 := cden_cupPorts h (Section14Composite.leafPorts Cat ws (discLetters Cat ws (dualItems l)))
  rw [pws_dualPorts_dualItems Cat ws h.wl] at h1
  rw [pws_leafPorts (Cat := Cat) (ws := ws) (discLetters Cat ws (dualItems l)) (h.pws (Cat.ports ws (dualItems l)))] at h2
  exact freeOK_plus_of_cden (plusVarCount_cupPorts Cat ws _) (plusVarCount_cupPorts Cat ws _) h1 h2

/-- **The hypotheses at the nodes without maps of rotated forms at the expansion**, from the hypotheses on the pieces
and a nonempty joined set of valuations leaving free the lists of keys without keys of maps of rotated forms and of
their transports. -/
theorem lightHyps_plus (h : PieceHyps Cat ws dimE)
    {A : Set (PlusVarKey → Option (Fin (textLabelCount (plusTDatum X R ex))))} (hne : A.Nonempty)
    (hjoin : JoinClosed A) (hfree : ∀ ks : List PlusVarKey, (∀ k ∈ ks, ¬ k.IsRotTrans) → KeysFree A ks) :
    LightHyps Cat ws (plusPTData X R ex) (plusX X R ex) A :=
  LightHyps.of_words Cat ws _ _ A hne hjoin hfree h.pws h.wl (fun _ hp => freeOK_plus_cup Cat ws h hp)
    (freeOK_plus_bendCup Cat ws h)

end SymPlGH.Paper.Section14Record
