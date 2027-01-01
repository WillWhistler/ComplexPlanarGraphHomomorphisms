module

public import SymPlGH.Paper.Section14PlusWrapOwnAll
public import SymPlGH.Paper.Section14PlusWrapFamilyBandHst
public import SymPlGH.Paper.Section14PlusDiscPathLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner

/-!
# Lemma 14.36: the read cup of the cup of the key of a band stands at the lift of the entry

At every entry of a wrap by a band with a key `(Y_n, o)`, the lift of the station of the entry is the right lift of the
cup of `D⁺` at the leaf of the occurrence `o`, moved past the duals of the letters of its string before the occurrence
(`plusWrapLift_own`). That cup stands in the compressed text at a position `p'`, and its read cup stands in the closed
expression at `p'` at the same right lift (Lemma 13.17): the right lift along a position of a compressed text is the
right lift of the subexpression of the expansion at that position (`exists_discAt_compressed`).

* `PosAtL.exists_path`: a subterm at a place with its right lift stands at a position of the compressed text, whose
  first leaf is the leaf of the place and whose right lift is the right lift of the place;
* `exists_discAt_compressed`: **the expansion of the subterm at a position of a compressed text stands in the expansion
  at that position**, at the right lift along the position;
* `plusWrapCupLift`: **Lemma 14.36 for the read cups of the keys of the bands** (`PlusWrapCupLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]

/-- The right lift along the empty position is the lift itself. -/
theorem wireLift_nil' (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (l : H) : wireLift outP c [] l = l := by
  cases c <;> rfl


/-- **A subterm at a place with its right lift stands at a position of the compressed text**: the first leaf at the
position is the leaf of the place, and the right lift along the position is the right lift of the place. -/
theorem PosAtL.exists_path {outP : CExpr R₀.signature → H} {ρ : H} {c e : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H}
    (h : PosAtL outP ρ c e o i vb ρ') :
    ∃ p, compressedSub c p = some e ∧ compressedBase c p 0 = o ∧ wireLift outP c p ρ = ρ' := by
  induction h with
  | refl => exact ⟨[], compressedSub_nil' c, compressedBase_nil' c 0, wireLift_nil' outP c ρ⟩
  | @compL f g o i vb ρ' _ ih =>
      obtain ⟨p, hs, hb, hl⟩ := ih
      refine ⟨p ++ [Step.compL], ?_, ?_, ?_⟩
      · rw [compressedSub_append_bind, hs]; simp [compressedSub, compressedSub_nil']
      · rw [compressedBase_append_of c p [Step.compL] 0 _ hs, hb]; simp [compressedBase, compressedBase_nil']
      · rw [wireLift_append outP [Step.compL] hs, hl]; simp [wireLift, wireLift_nil']
  | @compR f g o i vb ρ' _ ih =>
      obtain ⟨p, hs, hb, hl⟩ := ih
      refine ⟨p ++ [Step.compR], ?_, ?_, ?_⟩
      · rw [compressedSub_append_bind, hs]; simp [compressedSub, compressedSub_nil']
      · rw [compressedBase_append_of c p [Step.compR] 0 _ hs, hb]; simp [compressedBase, compressedBase_nil']
      · rw [wireLift_append outP [Step.compR] hs, hl]; simp [wireLift, wireLift_nil']
  | @tens_l f g o i vb ρ' _ ih =>
      obtain ⟨p, hs, hb, hl⟩ := ih
      refine ⟨p ++ [Step.tens_l], ?_, ?_, ?_⟩
      · rw [compressedSub_append_bind, hs]; simp [compressedSub, compressedSub_nil']
      · rw [compressedBase_append_of c p [Step.tens_l] 0 _ hs, hb]; simp [compressedBase, compressedBase_nil']
      · rw [wireLift_append outP [Step.tens_l] hs, hl]; simp [wireLift, wireLift_nil']
  | @tens_r f g o i vb ρ' _ ih =>
      obtain ⟨p, hs, hb, hl⟩ := ih
      refine ⟨p ++ [Step.tens_r], ?_, ?_, ?_⟩
      · rw [compressedSub_append_bind, hs]; simp [compressedSub, compressedSub_nil']
      · rw [compressedBase_append_of c p [Step.tens_r] 0 _ hs, hb]; simp [compressedBase, compressedBase_nil']
      · rw [wireLift_append outP [Step.tens_r] hs, hl]; simp [wireLift, wireLift_nil']

variable (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {G : Type} {readers : Fin R₀.letters → ℕ} {Z : Type}

/-- **The expansion of the subterm at a position of a compressed text stands in the expansion at that position**
(Lemma 13.17, Lemma 14.43, for compressed texts): with the restricted labelling, at the right lift along the position
(a juxtaposition `f ⊗ g` moves the lift of `f` past the output permutation of `g`). -/
theorem exists_discAt_compressed {u' v' : List (Fin R₀.letters)} (e' : OExpr R₀.signature u' v') (ps' : List ℕ) :
    ∀ (p : List Step) (c g : CExpr R₀.signature), compressedSub c p = some g →
      CExpr.expandVars X ws g = some (⟨u', v', e'⟩, ps') →
      ∀ (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) (ps : List ℕ)
        (lab : Z → Expr.Labels G readers e), CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) →
        ∃ (W : List (Fin R₀.letters)) (o : ℕ) (lab' : Z → Expr.Labels G readers e'),
          DiscAt T.σ e' lab' ρ e lab p W o (wireLift (outPC T X ws) c p ρ)
  | [], c, g, hs, hg, ρ, u, v, e, ps, lab, hE => by
      simp only [compressedSub, Option.some.injEq] at hs
      subst hs
      have h1 := hE.symm.trans hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨h1, -⟩ := h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
      cases h3
      refine ⟨[], 0, lab, ?_⟩
      rw [wireLift_nil']
      exact DiscAt.here ρ
  | Step.compL :: p, c, g, hs, hg, ρ, u, v, e, ps, lab, hE => by
      cases c <;> simp only [compressedSub, reduceCtorEq] at hs
      rename_i f k
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, hf, -, hE', -⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
      cases hE'
      obtain ⟨W, o, lab', hd⟩ := exists_discAt_compressed e' ps' p f g hs hg ρ e₁ pf (fun z => (lab z).2.1) hf
      exact ⟨W, o + 1, lab', DiscAt.compL hd⟩
  | Step.compR :: p, c, g, hs, hg, ρ, u, v, e, ps, lab, hE => by
      cases c <;> simp only [compressedSub, reduceCtorEq] at hs
      rename_i f k
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, -, hk, hE', -⟩ := SymPlGH.Evaluation.Odd.Record.expandVars_comp_inv hE
      cases hE'
      obtain ⟨W, o, lab', hd⟩ := exists_discAt_compressed e' ps' p k g hs hg ρ e₂ pg (fun z => (lab z).2.2) hk
      exact ⟨W, o + (1 + Expr.arity e₁), lab', DiscAt.compR hd⟩
  | Step.tens_l :: p, c, g, hs, hg, ρ, u, v, e, ps, lab, hE => by
      cases c <;> simp only [compressedSub, reduceCtorEq] at hs
      rename_i f k
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hk, hE', -⟩ :=
        SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
      cases hE'
      have hv : permLift (outPC T X ws k) ρ = leftLift T.σ v₂ ρ := by
        have := outLettersC_spec X ws k hk
        simp only at this
        rw [this]
        rfl
      obtain ⟨W, o, lab', hd⟩ :=
        exists_discAt_compressed e' ps' p f g hs hg (leftLift T.σ v₂ ρ) e₁ pf (fun z => (lab z).2.1) hf
      refine ⟨W ++ v₂, o + 1, lab', ?_⟩
      have hw : wireLift (outPC T X ws) (.tensor f k) (Step.tens_l :: p) ρ =
          wireLift (outPC T X ws) f p (leftLift T.σ v₂ ρ) := by
        rw [← hv]; rfl
      rw [hw]
      exact DiscAt.tensL hd
  | Step.tens_r :: p, c, g, hs, hg, ρ, u, v, e, ps, lab, hE => by
      cases c <;> simp only [compressedSub, reduceCtorEq] at hs
      rename_i f k
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, -, hk, hE', -⟩ :=
        SymPlGH.Evaluation.Odd.Record.expandVars_tensor_inv hE
      cases hE'
      obtain ⟨W, o, lab', hd⟩ := exists_discAt_compressed e' ps' p k g hs hg ρ e₂ pg (fun z => (lab z).2.2) hk
      exact ⟨W, o + (1 + Expr.arity e₁), lab', DiscAt.tensR hd⟩

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 for the read cups of the keys of the bands**: at every entry of a wrap by a band with a key
`(Y_n, o)`, the occurrence `o` stands in the port of a cup `(Q, b)` of the compressed text at a position `p'`, whose
read cup stands in the closed expression of the closed text of the input at a lift `ρc`, and the lift of the station of
the entry is `ρc` moved past the duals of the letters of the port before the occurrence. -/
theorem plusWrapCupLift : PlusWrapCupLift X H := by
  intro x r root h t ht Yw d hk hne Yn o hkey tT _hT
  obtain ⟨qc, iT, vbT, ρ, hp, hμ⟩ := plusWrapLift_own X H h ht hk hne hkey
  obtain ⟨p', hsub, hbase, hlift⟩ := hp.exists_path
  have hsub' : compressedSub (runText X Cp r) p' = some (.cup qc) := hsub
  have hcup : CExpr.expandVars 𝐗 (runWs X Cp r) (CExpr.cup qc) =
      some (⟨_, _, readCup (plusLo X (routeTyping X) (concExtra X))
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
          ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K))) (portWordAt (runWs X Cp r) qc)⟩, []) := rfl
  obtain ⟨Wc, O, lab, hD⟩ := exists_discAt_compressed 𝐓𝐋𝐔 𝐗 (runWs X Cp r) _ [] p' (runText X Cp r) _ hsub' hcup 1
    tT.E tT.ps (plusRootLab (runWs X Cp r) tT.hE (plusRouteHid X r tT)) tT.hE
  refine ⟨p', qc.1, qc.2, _, Wc, O, lab, hsub', hbase.symm, hD, ?_⟩
  rw [hμ, ← hlift]
  rfl

end SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Record
#print axioms plusWrapCupLift
