module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLiftsRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitPieces
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts

/-!
# The start readers of the translated labels (Section 14.10, Lemma 14.47; Lemma 14.37)

The label of the start of a run of `D⁺`, a reader variable `v`, read as the label of its private copy
(`Record.privVarOf` of the sources of the sites of the comparison), has in the evaluation expression the start datum of
`v` in `D⁺`: the same letter and the same lift (`varStart_privVarOf_startLabel`). So the typing of the private
decorated program by its start data (`varStart` of the evaluation expression) reads at every translated label the
start reader of the public label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The translated label of a start reads the public start datum**: for a start `x` of a run of `D⁺` carrying a
variable, the label of the private copy of its variable has in the evaluation expression the letter and the lift of the
public variable in `D⁺`, when the island sites keep the start data of the readers at every detached tree. -/
theorem varStart_privVarOf_startLabel (more : WordProgram) (L : ℕ → Prop) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some c →
      evalIsland Cat Ev K 𝐥𝐠 r i t w = some c'' →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'' (islandSitesB fc c₁ c c''))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars P.X (Cat.plusProgram r.program) (Record.plusD Cat K r)).isSome)
    {x : ℕ × ℕ} (hx : Record.isVarLetter Cat K r x = true) (a₀ : Fin P.R.letters) (k : ℕ) :
    varStart T (outPC T P.X (Cat.plusProgram r.program ++ more)) a₀
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
        (Record.privVarOf (siteFrom P.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusD Cat K r)
          (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 (Record.startLabel Cat K r x), k) =
      varStart T (outPC T P.X (Cat.plusProgram r.program)) a₀ (Record.plusD Cat K r)
        (Record.startLabel Cat K r x, k) := by
  have hP := pairLifts_siteFrom Cat Ev K T r 𝐥𝐠 (islandSitesB fc c₁) more L
    (fun i j o a => PlusCatalogue.pb_stdLegS _ _ i j o a) hwt hcov
    (fun i o a ha => ⟨legOne_stdLegS Cat r.program _ _ i 0 o a, outLettersC_stdLegS Cat r.program _ _ i 0 o a ha⟩)
    (fun i t s g _ => flatW_mem_letters Cat (legWord r.program g)) hdet
    (plusFrom_root_of_isSome Cat K r _ hc) (evalFrom_root_of_isSome Cat Ev K r _ hc') hE
  have hkept := some_startLabel_mem_siteFrom Cat Ev K r fc c₁ P.X (Cat.plusProgram r.program) L hK hfc hfcE hfcR
    hwire hlen hc hc' hE hx
  have hsrc := privVarOf_spec hkept
  -- the start is a reader variable
  unfold Record.isVarLetter at hx
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp hx
  have hf : ((varLetters (Record.plusD Cat K r) 0 0).find? fun p => p.1 == x).isSome := by
    rw [List.find?_isSome]; exact ⟨p, hp, hpx⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hf
  have hqm := List.mem_of_find?_eq_some hq
  have hl : Record.startLabel Cat K r x = q.2 := by
    unfold Record.startLabel; rw [hq]; rfl
  obtain ⟨-, a, ha⟩ := varKinds_of_mem_varLetters _ 0 0 q.1 q.2 hqm
  rw [Nat.sub_zero, ← hl] at ha
  exact varStart_of_pairLifts T P.X _ _ hP a₀ hsrc ha k

end SymPlGH.Paper.Section14Record
