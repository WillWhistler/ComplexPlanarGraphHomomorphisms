module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryAddedIslands

/-!
# The listed readouts of a detached tree against the decoders of its island core (Section 14.10)

The local tensors of the tree of a detached tree, in the order of its variables, and the decoders of the enlarged
recursion of its tree of the strand, in the order of the tree, are aligned (`ReadsAlignedLen`): the equality tensors
are forced and skipped, a crossing node carries no local tensor and an enlarged strip no decoder, both sides nest a
forest in the same order (`readsAlignedLen_forest`), and each listed readout faces its decoder
(`readsAlignedLen_treeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

variable {n : ℕ} {S : CouponSignature n} {fc : Fin S.coupons → Bool}

theorem ReadsAlignedLen.append {U₁ U₂ : List (WrapUnit S)} {D₁ D₂ : List (Fin S.coupons × ℕ)}
    (h₁ : ReadsAlignedLen fc U₁ D₁) (h₂ : ReadsAlignedLen fc U₂ D₂) : ReadsAlignedLen fc (U₁ ++ U₂) (D₁ ++ D₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | forced hf _ ih => exact .forced hf ih
  | readout hk hm _ ih => exact .readout hk hm ih

theorem ReadsAlignedLen.forced_left {U V : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (hU : ∀ u ∈ U, fc u.1 = true) (h : ReadsAlignedLen fc V D) : ReadsAlignedLen fc (U ++ V) D := by
  induction U with
  | nil => simpa using h
  | cons u U ih =>
      exact .forced (hU u List.mem_cons_self) (ih fun u' hu' => hU u' (List.mem_cons_of_mem _ hu'))

theorem decoderUnits_privAcc (dp : CExpr S) (hdp : decoderUnits dp = [])
    (hdpS : ∀ ls, dp ≠ .select ls) : ∀ (L : List (CExpr S)) (e : CExpr S),
    decoderUnits (privAcc dp e L) = L.reverse.flatMap decoderUnits ++ decoderUnits e
  | [], e => by simp [privAcc]
  | x :: L, e => by
      rw [privAcc, decoderUnits_privAcc dp hdp hdpS L]
      have : decoderUnits (CExpr.comp dp (.tensor x e)) = decoderUnits x ++ decoderUnits e := by
        cases dp <;> first | (exact absurd rfl (hdpS _)) | simp_all [decoderUnits]
      rw [this]
      simp

/-- **Forests are aligned** when their trees are, the equality tensor being forced. -/
theorem readsAlignedLen_forest (dupC dp : CExpr S) (hdupF : ∀ u ∈ wrapUnits dupC, fc u.1 = true)
    (hdp : decoderUnits dp = []) (hdpS : ∀ ls, dp ≠ .select ls) :
    ∀ (L : List (CExpr S × CExpr S)) (F e : CExpr S), ReadsAlignedLen fc (wrapUnits F) (decoderUnits e) →
      (∀ q ∈ L, ReadsAlignedLen fc (wrapUnits q.1) (decoderUnits q.2)) →
      ReadsAlignedLen fc (wrapUnits (pubForest dupC F (L.map Prod.fst)))
        ((L.map Prod.snd).reverse.flatMap decoderUnits ++ decoderUnits e)
  | [], F, e, h, _ => by simpa [pubForest] using h
  | (G, g) :: L, F, e, h, hL => by
      have ih := readsAlignedLen_forest dupC dp hdupF hdp hdpS L G g (hL (G, g) List.mem_cons_self)
        fun q hq => hL q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, pubForest, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
      have hw : wrapUnits (CExpr.comp dupC (.tensor (pubForest dupC G (L.map Prod.fst)) F)) =
          wrapUnits dupC ++ (wrapUnits (pubForest dupC G (L.map Prod.fst)) ++ wrapUnits F) := by
        simp [wrapUnits]
      rw [hw]
      refine ReadsAlignedLen.forced_left hdupF ?_
      rw [← List.append_assoc]
      exact ReadsAlignedLen.append ih h

end Lists

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word)
  (leafP : Letter → ℕ × Bool) (W : ℕ → Word) (ws₂ : WordProgram) (fc : Fin Q.R.signature.coupons → Bool)

theorem wrapUnits_crossNodeC (Y Yd : ℕ × Bool) (c : CExpr Q.R.signature) :
    wrapUnits (Cat.crossNodeC ws s Y Yd c) = wrapUnits c := by
  simp [PlusCatalogue.crossNodeC, wrapUnits, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, PlusCatalogue.idPorts]

theorem decoderUnits_stripNodeC (Y : Word) (k : ℕ) (e : CExpr Q.R.signature) :
    decoderUnits (stripNodeC I Y k e) = decoderUnits e := by
  simp [stripNodeC, decoderUnits]

/-- **The tree of a detached tree and the enlarged recursion of its tree of the strand are aligned**, when the equality
tensor of three legs is forced and every listed readout leaf is aligned with its enlarged leaf. -/
theorem readsAlignedLen_treeMap (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hdupF : ∀ u ∈ wrapUnits dupC, fc u.1 = true)
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ ReadsAlignedLen fc (wrapUnits F) (decoderUnits e)) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        ReadsAlignedLen fc (wrapUnits F) (decoderUnits e) :=
  rel_treeMap Cat ws leg i s I word lab Zw leafP W (ws₂ := ws₂)
    (fun F e => ReadsAlignedLen fc (wrapUnits F) (decoderUnits e)) hb Lw dupC hdup
    (fun F₁ e₁ L h₁ hL => by
      have h := readsAlignedLen_forest dupC (.table I.labDp I.leg I.leg2) hdupF (by simp [decoderUnits])
        (fun _ h => by cases h) L F₁ e₁ h₁ hL
      rwa [decoderUnits_privAcc _ (by simp [decoderUnits]) (fun _ h => by cases h)])
    (fun p b c kk cj e _ _ h => by
      simp only [wrapUnits_crossNodeC, decoderUnits_stripNodeC]
      exact h)
    hleaf

end Tree

end SymPlGH.Paper.Section14Record
