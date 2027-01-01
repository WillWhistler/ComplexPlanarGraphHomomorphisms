module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitAlign

/-!
# The listed readouts of a detached tree against the decoders of its island core, with orientations (Section 14.10; Lemma 14.37)

The local tensors of a detached tree and the decoders of its island core are **aligned with orientations**
(`ReadsAlignedO`) when they are aligned (the equality tensors forced and skipped, each listed readout facing a decoder
with as many reads as its target letters) and every output of a decoder whose leg of the readout carries a variable
has a forward letter. Then a decoder kept from a listed readout at a leg carrying a variable reads a forward letter
there (`readsAlignedO_get`). The alignment passes through forests (`readsAlignedO_forest`) and holds along the tree of
a detached tree when it holds at its leaves (`readsAlignedO_treeMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

variable {n : ℕ} {S : CouponSignature n} {fc : Fin S.coupons → Bool} {ob : Fin n → Bool}

variable (fc ob) in
/-- **Local tensors and decoders aligned with orientations.** -/
inductive ReadsAlignedO : List (WrapUnit S) → List (Fin S.coupons × ℕ) → Prop
  | nil : ReadsAlignedO [] []
  | forced {u : WrapUnit S} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)} :
      fc u.1 = true → ReadsAlignedO U D → ReadsAlignedO (u :: U) D
  | readout {k : Fin S.coupons} {a g : List Bool} {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
      {dk : Fin S.coupons} {m : ℕ} :
      fc k = false → m = g.length →
      (∀ o, g.getD o false = true → ∃ b, ((S.output dk).dropLast)[o]? = some b ∧ ob b = false) →
      ReadsAlignedO U D → ReadsAlignedO ((k, a, g) :: U) ((dk, m) :: D)

theorem ReadsAlignedO.append {U₁ U₂ : List (WrapUnit S)} {D₁ D₂ : List (Fin S.coupons × ℕ)}
    (h₁ : ReadsAlignedO fc ob U₁ D₁) (h₂ : ReadsAlignedO fc ob U₂ D₂) :
    ReadsAlignedO fc ob (U₁ ++ U₂) (D₁ ++ D₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | forced hf _ ih => exact .forced hf ih
  | readout hk hm hfl _ ih => exact .readout hk hm hfl ih

theorem ReadsAlignedO.forced_left {U V : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}
    (hU : ∀ u ∈ U, fc u.1 = true) (h : ReadsAlignedO fc ob V D) : ReadsAlignedO fc ob (U ++ V) D := by
  induction U with
  | nil => simpa using h
  | cons u U ih =>
      exact .forced (hU u List.mem_cons_self) (ih fun u' hu' => hU u' (List.mem_cons_of_mem _ hu'))

/-- **A decoder kept from a listed readout at a leg carrying a variable reads a forward letter there.** -/
theorem readsAlignedO_get : ∀ {U : List (WrapUnit S)} {D : List (Fin S.coupons × ℕ)}, ReadsAlignedO fc ob U D →
    ∀ (off idx : ℕ) (kd : Fin S.coupons) (m : ℕ), D[idx]? = some (kd, m) → ∀ (off' : ℕ) (u : WrapUnit S),
      (readoutUnits fc off U)[idx]? = some (off', u) → ∀ o, u.2.2.getD o false = true →
        ∃ b, ((S.output kd).dropLast)[o]? = some b ∧ ob b = false
  | _, _, .nil, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _, .forced (u := u) hf h, off, idx, kd, m, hD, off', w, hR, o, hfl => by
      simp only [readoutUnits, hf, ↓reduceIte, List.nil_append] at hR
      exact readsAlignedO_get h _ idx kd m hD off' w hR o hfl
  | _, _, .readout (k := k) (a := a) (g := g) hk _ hfla h, off, idx, kd, m, hD, off', w, hR, o, hfl => by
      simp only [readoutUnits, hk, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hR
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hD hR
          obtain ⟨rfl, rfl⟩ := hD
          obtain ⟨-, rfl⟩ := hR
          exact hfla o hfl
      | succ idx =>
          simp only [List.getElem?_cons_succ] at hD hR
          exact readsAlignedO_get h _ idx kd m hD off' w hR o hfl

/-- **Forests are aligned with orientations** when their trees are, the equality tensor being forced. -/
theorem readsAlignedO_forest (dupC dp : CExpr S) (hdupF : ∀ u ∈ wrapUnits dupC, fc u.1 = true)
    (hdp : decoderUnits dp = []) (hdpS : ∀ ls, dp ≠ .select ls) :
    ∀ (L : List (CExpr S × CExpr S)) (F e : CExpr S), ReadsAlignedO fc ob (wrapUnits F) (decoderUnits e) →
      (∀ q ∈ L, ReadsAlignedO fc ob (wrapUnits q.1) (decoderUnits q.2)) →
      ReadsAlignedO fc ob (wrapUnits (pubForest dupC F (L.map Prod.fst)))
        ((L.map Prod.snd).reverse.flatMap decoderUnits ++ decoderUnits e)
  | [], F, e, h, _ => by simpa [pubForest] using h
  | (G, g) :: L, F, e, h, hL => by
      have ih := readsAlignedO_forest dupC dp hdupF hdp hdpS L G g (hL (G, g) List.mem_cons_self)
        fun q hq => hL q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, pubForest, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
      have hw : wrapUnits (CExpr.comp dupC (.tensor (pubForest dupC G (L.map Prod.fst)) F)) =
          wrapUnits dupC ++ (wrapUnits (pubForest dupC G (L.map Prod.fst)) ++ wrapUnits F) := by
        simp [wrapUnits]
      rw [hw]
      refine ReadsAlignedO.forced_left hdupF ?_
      rw [← List.append_assoc]
      exact ReadsAlignedO.append ih h

end Lists

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (i : ℕ) (s : Bool) (I : IslandPorts Q.R.signature) (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word)
  (leafP : Letter → ℕ × Bool) (W : ℕ → Word) (ws₂ : WordProgram) (fc : Fin Q.R.signature.coupons → Bool)
  (ob : Fin Q.R.letters → Bool)

/-- **The tree of a detached tree and the enlarged recursion of its tree of the strand are aligned with
orientations**, when the equality tensor of three legs is forced and every listed readout leaf is aligned with its
enlarged leaf. -/
theorem readsAlignedO_treeMap (hb : Backward ws) (Lw : List (ℕ × Word × Word)) (dupC : CExpr Q.R.signature)
    (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
      Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → c = dupC)
    (hdupF : ∀ u ∈ wrapUnits dupC, fc u.1 = true)
    (hleaf : ∀ (k p j kk : ℕ) (F : CExpr Q.R.signature),
      (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readoutMap ws leg i s k 0 p j = some F →
      Cat.ReadoutCovered ws s k 0 p → IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (.dec k) →
      ∃ e, islandBody I (.dec (lab k) (Zw k)) kk = some e ∧ ReadsAlignedO fc ob (wrapUnits F) (decoderUnits e)) :
    ∀ (t : RTree) (j kk : ℕ) (F : CExpr Q.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      (RTree.localWords Cat s t j).1 ⊆ Lw → Cat.TreeCovered ws s t →
      IslandPlaced I ws₂ W leafP (Cat.colourLetter s false) Zw kk (Cat.detachedP ws t) →
      ∃ e, islandBody I ((Cat.detachedP ws t).toG word lab Zw) kk = some e ∧
        ReadsAlignedO fc ob (wrapUnits F) (decoderUnits e) :=
  rel_treeMap Cat ws leg i s I word lab Zw leafP W (ws₂ := ws₂)
    (fun F e => ReadsAlignedO fc ob (wrapUnits F) (decoderUnits e)) hb Lw dupC hdup
    (fun F₁ e₁ L h₁ hL => by
      have h := readsAlignedO_forest dupC (.table I.labDp I.leg I.leg2) hdupF (by simp [decoderUnits])
        (fun _ h => by cases h) L F₁ e₁ h₁ hL
      rwa [decoderUnits_privAcc _ (by simp [decoderUnits]) (fun _ h => by cases h)])
    (fun p b c kk cj e _ _ h => by
      simp only [wrapUnits_crossNodeC, decoderUnits_stripNodeC]
      exact h)
    hleaf

end Tree

end SymPlGH.Paper.Section14Record
