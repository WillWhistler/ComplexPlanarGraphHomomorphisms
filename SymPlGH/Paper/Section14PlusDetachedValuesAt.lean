module

public import SymPlGH.Paper.Section14PlusDetachedSim
public import SymPlGH.Paper.Section14PlusTextDiscClose
public import SymPlGH.Paper.Section14PlusValueFacts
public import SymPlGH.Paper.Section14RecordPlusEntryEqValues
public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusValueOps2

/-!
# The values at a detached tree, at the expansion (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

At the expansion `D⁺` of the kit, with its legs the identities, the equality tensor of two legs of the colour of a
side denotes the pairing of the colour with its dual (`cden_detTwo_capOf`). So the snake of the disc of a detached
tree, the cup of the colour beside the dual colour followed by the equality tensor beside the dual colour, denotes the
identity (the snake of the pairing, `snakeDual_eqOn`) and its expansion has value one; and the end of the expansion,
the equality tensor after the loop has passed the string, has the value of the free part of the bent tree map, where
the pairing of the colour stands in place of the equality tensor (`detValues_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐐" => plusDataKit X B V
set_option hygiene false in
local notation "𝐃" => plusPTData X (routeTyping X) (kitExtra X B V)
set_option hygiene false in
local notation "𝐝" => (routeTable X (routeTyping X)).alphabet.dim

/-- The dual of the colour of a side is its dual colour letter. -/
theorem kit_dualWord_colour (s : Bool) :
    WordNode.dualWord [(𝐂).colourLetter s false] = [(𝐂).colourLetter s true] := by
  simp [WordNode.dualWord, PlusCatalogue.colourLetter]

/-- **The equality tensor of two legs of the colour of a side is the pairing of the colour with its dual.** -/
theorem kit_eqTwo_eqOn_capOf (s : Bool) {k : Fin 𝐐.R.signature.coupons} (hk : (𝐂).eqTwo s = some k) :
    NVal.EqOn 𝐝 (couponVal (P := 𝐐) k [(𝐂).colourLetter s true, (𝐂).colourLetter s false] [])
      (NVal.capOf [(𝐂).colourLetter s false]) := by
  have hk' : keyAt X (routeTyping X) 𝐱 (.eqCap (kitColour X s)) [colourAt X (routeTyping X) s true, kitColour X s]
      [] = some k := (plusCatalogue_eqTwo_eq X B V s).symm.trans hk
  refine (reading_eqTwo X B V s hk').trans ⟨?_, rfl, fun o i ho hi => ?_⟩
  · show [colourAt X (routeTyping X) s true, kitColour X s] = WordNode.dualWord [kitColour X s] ++ [kitColour X s]
    simp [WordNode.dualWord, kitColour, colourAt, colourLetter]
  · change Valid 𝐝 [] o at ho
    change Valid 𝐝 [colourAt X (routeTyping X) s true, kitColour X s] i at hi
    obtain rfl : o = [] := by cases ho; rfl
    obtain ⟨a, b, rfl⟩ : ∃ a b, i = [a, b] := by
      rcases hi with _ | ⟨_, hi⟩
      rcases hi with _ | ⟨_, hi⟩
      cases hi
      exact ⟨_, _, rfl⟩
    show (if [] = ([] : List ℕ) ∧ a = b then (1 : ℂ) else 0) = if [] = ([] : List ℕ) ∧ [b] = [a] then 1 else 0
    by_cases hab : a = b
    · subst hab; simp
    · have hba : ¬ [b] = [a] := fun h => hab (List.singleton_inj.mp h).symm
      simp [hab, hba]

/-- The two colour letters of a side are listed. -/
theorem kit_listed_two (s : Bool) : (𝐂).Listed [(𝐂).colourLetter s true, (𝐂).colourLetter s false] := by
  intro a ha
  rcases List.mem_pair.mp ha with rfl | rfl
  · exact (𝐂).colourLetter_mem s true
  · exact (𝐂).colourLetter_mem s false

/-- **With identity legs the equality tensor of two legs denotes the pairing of the colour with its dual.** -/
theorem cden_detTwo_capOf {ws : WordProgram} (h : PieceHyps 𝐂 ws 𝐝) (leg : ℕ → ℕ → ℕ → Letter → CExpr 𝐐.R.signature)
    (i c : ℕ) (hleg : ∀ o a, leg i c o a = .identity ((𝐂).leafAddr ws a, false)) (s : Bool)
    {k : Fin 𝐐.R.signature.coupons} (hk : (𝐂).eqTwo s = some k) :
    CDen ((𝐂).plusProgram ws) (detTwo 𝐂 ws leg i c s k) (NVal.capOf [(𝐂).colourLetter s false]) := by
  have hl : ∀ o a, a ∈ (𝐂).letters → CDen ((𝐂).plusProgram ws) (leg i c o a) (NVal.idOn [a]) := by
    intro o a ha
    rw [hleg]
    have := cden_identity (P := 𝐐) (pw := (𝐂).plusProgram ws) ((𝐂).leafAddr ws a, false)
    simpa [portWordAt, (𝐂).word_leafAddr ws a ha] using this
  obtain ⟨h1, h2⟩ := (𝐂).eqTwo_words s k hk
  have hx := cden_wrapOcc h hl k [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []
    (by rw [h1]; simp [PlusCatalogue.colourLetter]) (by rw [h2]; rfl)
    (kit_listed_two X B V s) (fun a ha => absurd ha List.not_mem_nil)
  exact hx.of_eqOn (kit_eqTwo_eqOn_capOf X B V s hk)
    (h.dfits (kit_listed_two X B V s)) (h.dfits (fun a ha => absurd ha List.not_mem_nil))

section Expansions

variable {n : ℕ} {S : CouponSignature n} {Xe : CompressedExpansion S} {ws' : WordProgram}

/-- The expansion of a composite of two expanding arms with matching words. -/
theorem detExpand_comp {f g : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars Xe ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars Xe ws' g = some (⟨v, w, eg⟩, pg)) :
    CExpr.expandVars Xe ws' (.comp f g) =
      some (⟨u, w, Expr.comp ef eg⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity ef))) := by
  simp only [CExpr.expandVars, hf, hg]
  rfl

/-- The expansion of a tensor product of two expanding arms. -/
theorem detExpand_tensor {f g : CExpr S} {u v u' v' : List (Fin n)} {ef : Expr S u v} {eg : Expr S u' v'}
    {pf pg : List ℕ} (hf : CExpr.expandVars Xe ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars Xe ws' g = some (⟨u', v', eg⟩, pg)) :
    CExpr.expandVars Xe ws' (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor ef eg⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity ef))) := by
  simp only [CExpr.expandVars, hf, hg]

end Expansions

/-- A word of colour letters of a side is listed. -/
theorem kit_listed_colours (s : Bool) (W : Word)
    (hW : ∀ a ∈ W, a = (𝐂).colourLetter s true ∨ a = (𝐂).colourLetter s false) : (𝐂).Listed W := by
  intro a ha
  rcases hW a ha with rfl | rfl
  · exact (𝐂).colourLetter_mem s true
  · exact (𝐂).colourLetter_mem s false

set_option maxHeartbeats 2000000 in
/-- **The snake of the disc of a detached tree has value one** at the expansion, with the legs of the equality tensor
of two legs the identities. -/
theorem detSnake_value_plus {ws : WordProgram} (h : PieceHyps 𝐂 ws 𝐝) (leg : ℕ → ℕ → ℕ → Letter → CExpr 𝐐.R.signature)
    (i c : ℕ) (hleg : ∀ o a, leg i c o a = .identity ((𝐂).leafAddr ws a, false)) (s : Bool)
    {k : Fin 𝐐.R.signature.coupons} (hk : (𝐂).eqTwo s = some k)
    (u v : List (Fin 𝐐.R.letters)) (e : Expr 𝐐.R.signature u v) (ps : List ℕ)
    (he : CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws) (detSnake 𝐂 ws s (detTwo 𝐂 ws leg i c s k)) =
      some (⟨u, v, e⟩, ps)) :
    ∃ e' : Expr 𝐐.R.signature u u, (⟨u, v, e⟩ : Σ a b, Expr 𝐐.R.signature a b) = ⟨u, u, e'⟩ ∧
      Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat e' = 1 := by
    have hx := cden_detTwo_capOf X B V h leg i c hleg s hk
    have iAv := cden_identity (P := 𝐐) (pw := (𝐂).plusProgram ws) ((𝐂).colourPort ws s true)
    rw [word_colourPort] at iAv
    have iA := cden_identity (P := 𝐐) (pw := (𝐂).plusProgram ws) ((𝐂).colourPort ws s false)
    rw [word_colourPort] at iA
    have cA := cden_cup (pw := (𝐂).plusProgram ws) h.turns ((𝐂).colourPort ws s false) (h.dfits (h.port _))
    rw [word_colourPort] at cA
    have hd := kit_dualWord_colour X B V s
    have c1 := cden_comp (dimE := 𝐝) (cden_tensor iAv cA) (cden_tensor hx iAv)
      (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf, hd])
      (h.dfits (kit_listed_colours X B V s _ (by
        intro a ha
        simp only [NVal.tensor, NVal.idOn, NVal.cupOf, hd, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        tauto)))
    have c2 := cden_tensor c1 (cden_tensor iA iA)
    have E : NVal.EqOn 𝐝 (NVal.tensor (NVal.comp 𝐝 (NVal.tensor (NVal.idOn [(𝐂).colourLetter s true])
        (NVal.cupOf [(𝐂).colourLetter s false])) (NVal.tensor (NVal.capOf [(𝐂).colourLetter s false])
          (NVal.idOn [(𝐂).colourLetter s true])))
        (NVal.tensor (NVal.idOn [(𝐂).colourLetter s false]) (NVal.idOn [(𝐂).colourLetter s false])))
        (NVal.idOn ([(𝐂).colourLetter s true] ++ ([(𝐂).colourLetter s false] ++ [(𝐂).colourLetter s false]))) := by
      have sn := snakeDual_eqOn (d := 𝐝) [(𝐂).colourLetter s false]
      rw [hd] at sn
      exact (sn.tensor (tensor_idOn_eqOn _ _)).trans (tensor_idOn_eqOn _ _)
    have hW : (𝐂).Listed ([(𝐂).colourLetter s true] ++ ([(𝐂).colourLetter s false] ++ [(𝐂).colourLetter s false])) :=
      kit_listed_colours X B V s _ (by
        intro a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        tauto)
    obtain ⟨huv, hv1⟩ := value_eq_one_of_cden (c2.of_eqOn E (by rw [E.1]; exact h.dfits hW)
      (by rw [E.2.1]; exact h.dfits hW)) he
    subst huv
    exact ⟨e, rfl, eq_of_heq hv1⟩

set_option maxHeartbeats 2000000 in
/-- **The end of the expansion of a detached tree has the value of the free part of the bent tree map** at the
expansion, with the legs of the equality tensor of two legs the identities. -/
theorem detEnd_value_plus {ws : WordProgram} (h : PieceHyps 𝐂 ws 𝐝) (leg : ℕ → ℕ → ℕ → Letter → CExpr 𝐐.R.signature)
    (i c : ℕ) (hleg : ∀ o a, leg i c o a = .identity ((𝐂).leafAddr ws a, false)) (s : Bool)
    {k : Fin 𝐐.R.signature.coupons} (hk : (𝐂).eqTwo s = some k) (Y : List (ℕ × Bool))
    (u v : List (Fin 𝐐.R.letters)) (e : Expr 𝐐.R.signature u v) (ps : List ℕ)
    (he : CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws) (detEnd 𝐂 ws s Y (detTwo 𝐂 ws leg i c s k)) =
      some (⟨u, v, e⟩, ps)) :
    ∃ (v' : List (Fin 𝐐.R.letters)) (e' : Expr 𝐐.R.signature u v') (ps' : List ℕ),
      CExpr.expandVars 𝐐.X ((𝐂).plusProgram ws) (bentFree 𝐂 ws s Y) = some (⟨u, v', e'⟩, ps') ∧ v = v' ∧
        HEq (Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat e) (Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat e') := by
    obtain ⟨v0, ef, eg, pf, pg, hf, hg, rfl, -⟩ := cexpand_comp_inv he
    obtain ⟨u1, v1, u2, v2, ex, eI, px, pI, rfl, rfl, hxe, hI, hE, -⟩ := cexpand_tensor_inv hg
    obtain rfl := eq_of_heq hE
    have hx := cden_detTwo_capOf X B V h leg i c hleg s hk
    have kA := cden_cap (pw := (𝐂).plusProgram ws) h.turns ((𝐂).colourPort ws s false) (h.dfits (h.port _))
    rw [word_colourPort] at kA
    have kA' := kA
    obtain ⟨ecap, pcap, hcapE, -⟩ := kA'
    have hsrc : (NVal.capOf [(𝐂).colourLetter s false]).src = [(𝐂).colourLetter s true, (𝐂).colourLetter s false] := by
      show WordNode.dualWord [(𝐂).colourLetter s false] ++ [(𝐂).colourLetter s false] = _
      rw [kit_dualWord_colour X B V s]
      rfl
    have fs : DFits 𝐝 𝐐 (NVal.capOf [(𝐂).colourLetter s false]).src := by
      rw [hsrc]
      exact h.dfits (kit_listed_two X B V s)
    obtain ⟨hu1, hv1, hval⟩ := value_heq_of_cden hx kA (NVal.EqOn.refl _) fs
      (h.dfits (fun a ha => absurd ha List.not_mem_nil)) hxe hcapE
    subst hu1 hv1
    have hB := detExpand_comp hf (detExpand_tensor hcapE hI)
    refine ⟨_, _, _, hB, rfl, ?_⟩
    simp only [Expr.value]
    rw [eq_of_heq hval]

set_option maxHeartbeats 8000000 in
/-- **The values at a detached tree hold at the expansion**: with the legs of the equality tensor of two legs the
identities, the snake of the disc has value one, and the end of the expansion has the value of the free part of the
bent tree map through any list of ports. -/
theorem detValues_plus {ws : WordProgram} (h : PieceHyps 𝐂 ws 𝐝) (leg : ℕ → ℕ → ℕ → Letter → CExpr 𝐐.R.signature)
    (i c : ℕ) (hleg : ∀ o a, leg i c o a = .identity ((𝐂).leafAddr ws a, false)) (s : Bool)
    {k : Fin 𝐐.R.signature.coupons} (hk : (𝐂).eqTwo s = some k) (Y : List (ℕ × Bool)) :
    DetValues 𝐂 ws 𝐃 𝐐.X s (detTwo 𝐂 ws leg i c s k) Y where
  snake := detSnake_value_plus X B V h leg i c hleg s hk
  cap := detEnd_value_plus X B V h leg i c hleg s hk Y

end SymPlGH.Paper.Section14Record
