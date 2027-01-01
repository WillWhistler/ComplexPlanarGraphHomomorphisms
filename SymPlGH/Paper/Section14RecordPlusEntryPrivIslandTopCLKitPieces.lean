module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLRoot
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads

/-!
# The pieces of a detached tree at the top labels (Section 14.10; proof of Lemma 14.23)

The legs of `D⁺` (`stdLegS`) carry their letter and one variable exactly when they are read; a local tensor whose legs
are identities (`idLegs`) is one local tensor with one variable, reading and writing its words; at the forced label
its top label is `1`. A listed readout whose colour leg has no reader is the readout leaf of the top-label relation
(`wrapOcc_readoutLeafC_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A leg of `D⁺` writes its letter.** -/
theorem outLettersC_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    outLettersC P.X (Cat.plusProgram ws) (Cat.stdLegS ws sel starts i j o a) = [P.X.letterOf a] := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [outLettersC, portWordAt, Cat.word_leafAddr ws a ha]

/-- **A leg of `D⁺` carries one variable exactly when it is read.** -/
theorem nVars_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    nVars (Cat.stdLegS ws sel starts i j o a) = if isReadLeg (Cat.stdLegS ws sel starts i j o a) then 1 else 0 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp_all [nVars, CExpr.varKinds, isReadLeg]

theorem chainFlags_readsAt_idLegs : ∀ (o : ℕ) (w : Word),
    chainFlags (Cat.readsAt ws (Cat.idLegs ws) o w) = w.map fun _ => false
  | _, [] => rfl
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt, chainFlags, PlusCatalogue.idLegs, isReadLeg, List.map_cons,
        chainFlags_readsAt_idLegs (o + 1) rest]

theorem nVars_readsAt_idLegs : ∀ (o : ℕ) (w : Word), nVars (Cat.readsAt ws (Cat.idLegs ws) o w) = 0
  | _, [] => rfl
  | o, a :: rest => by
      rw [show Cat.readsAt ws (Cat.idLegs ws) o (a :: rest) =
        .tensor (.identity (Cat.leafAddr ws a, false)) (Cat.readsAt ws (Cat.idLegs ws) (o + 1) rest) from rfl,
        EvenProg.nVars_tensor, nVars_readsAt_idLegs (o + 1) rest]
      rfl

theorem inLettersC_readsAt_idLegs : ∀ (o : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
    inLettersC P.X (Cat.plusProgram ws) (Cat.readsAt ws (Cat.idLegs ws) o w) = w.map P.X.letterOf
  | _, [], _ => by simp [PlusCatalogue.readsAt, inLettersC, portWordAt, Cat.word_emptyAddr ws]
  | o, a :: rest, h => by
      simp only [PlusCatalogue.readsAt, PlusCatalogue.idLegs, inLettersC, portWordAt, Bool.false_eq_true,
        ↓reduceIte, Cat.word_leafAddr ws a (h a List.mem_cons_self), List.map_cons, List.map_nil,
        List.singleton_append]
      have := inLettersC_readsAt_idLegs (o + 1) rest fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [this]

theorem outLettersC_readsAt_idLegs : ∀ (o : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
    outLettersC P.X (Cat.plusProgram ws) (Cat.readsAt ws (Cat.idLegs ws) o w) = w.map P.X.letterOf
  | _, [], _ => by simp [PlusCatalogue.readsAt, outLettersC, portWordAt, Cat.word_emptyAddr ws]
  | o, a :: rest, h => by
      simp only [PlusCatalogue.readsAt, PlusCatalogue.idLegs, outLettersC, portWordAt, Bool.false_eq_true,
        ↓reduceIte, Cat.word_leafAddr ws a (h a List.mem_cons_self), List.map_cons, List.map_nil,
        List.singleton_append]
      have := outLettersC_readsAt_idLegs (o + 1) rest fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [this]

/-- **A local tensor whose legs are identities is one local tensor with no marked leg.** -/
theorem wrapUnits_wrapOcc_idLegs (k : Fin P.R.signature.coupons) (u v : Word) :
    wrapUnits (Cat.wrapOcc ws (Cat.idLegs ws) k u v) = [(k, u.map fun _ => false, v.map fun _ => false)] := by
  have h1 := isLegChain_readsAt Cat ws (Cat.idLegs ws) (fun _ _ => rfl) 0 u
  have h2 := isLegChain_readsAt Cat ws (Cat.idLegs ws) (fun _ _ => rfl) u.length v
  simp only [PlusCatalogue.wrapOcc, wrapUnits, h1, h2, Bool.and_self, ↓reduceIte, chainFlags_readsAt_idLegs]

theorem nVars_wrapOcc_idLegs (k : Fin P.R.signature.coupons) (u v : Word) :
    nVars (Cat.wrapOcc ws (Cat.idLegs ws) k u v) = 1 := by
  simp only [PlusCatalogue.wrapOcc, EvenProg.nVars_comp, nVars_readsAt_idLegs]
  rfl

theorem wrapUnit_idLegs_nVars (k : Fin P.R.signature.coupons) (u v : Word) :
    WrapUnit.nVars ((k, u.map fun _ => false, v.map fun _ => false) : WrapUnit P.R.signature) = 1 := by
  simp [WrapUnit.nVars, List.count_replicate]

theorem inPC_wrapOcc_idLegs {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters) :
    inPC T P.X (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.idLegs ws) k u v) = wordPerm T.σ (u.map P.X.letterOf) := by
  simp only [inPC, PlusCatalogue.wrapOcc, inLettersC]
  rw [inLettersC_readsAt_idLegs Cat ws 0 u hu]

/-- **A forced local tensor whose legs are identities has the top label `1` at the forced label.** -/
theorem topCL_wrapOcc_idLegs {RT : RecordDatum P.L} {H : Type} [Group H] {d : ℕ} (code : RT.Perms ↪ Fin d)
    (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H) (hactOne : ∀ t, act t 1 = 1)
    {c₁ : Fin d} (hc₁ : Expr.decodePerm code c₁ = some 1) (k : Fin P.R.signature.coupons) (u v : Word) (ρ : H) :
    topCL code act inProgram outP (Cat.wrapOcc ws (Cat.idLegs ws) k u v) [c₁] ρ = 1 := by
  unfold PlusCatalogue.wrapOcc
  refine topCL_forcedWrap code act inProgram outP hactOne hc₁ _ _ k
    (occFree_readsAt Cat ws _ (fun _ _ => rfl) 0 u) (occFree_readsAt Cat ws _ (fun _ _ => rfl) _ v) _ ?_ ρ
  rw [nVars_readsAt_idLegs]
  rfl

/-- **A listed readout whose colour leg has no reader is the readout leaf of the tree relation.** -/
theorem wrapOcc_readoutLeafC_top (lg : ℕ → Letter → CExpr P.R.signature) (kr : Fin P.R.signature.coupons) (A : Letter)
    (Zw : Word) (pA : ℕ × Bool) (h0 : lg 0 A = .identity pA) :
    Cat.wrapOcc ws lg kr [A] Zw = readoutLeafC pA (Cat.emptyAddr ws, false) kr lg Zw := by
  simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, h0, List.length_singleton, readoutLeafC]
  rw [readsAt_eq_legChain]

end SymPlGH.Paper.Section14Record
