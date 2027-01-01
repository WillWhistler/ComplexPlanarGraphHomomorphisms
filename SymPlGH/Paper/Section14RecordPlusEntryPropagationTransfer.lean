module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRecord
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedLegs

/-!
# The added readers of the evaluation expression of `D⁺` (Section 14.10, Lemma 14.46;
Lemma 14.37)

The evaluation expression of `D⁺` reads every output of a fixed tensor and of a listed readout. Where `D⁺` has the
identity on such an output, a target leg read backwards that starts no run (`Record.bwdOut`), the reader of the
evaluation expression is added. With readers on these legs as well (`Record.addStarts`) the evaluation expression is
unchanged (`evalWith_addStarts`): it reads the legs of a local tensor only on the source legs of its first one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

/-- **A target leg read backwards of a local tensor that carries no wire across**: an output of a fixed tensor or of
a listed readout of a detached tree whose letter is read as its dual. -/
def Record.bwdOut (i j o : ℕ) : Bool :=
  Record.fwdNode r i j &&
  match Record.legWords Cat K r i j with
  | some uv => decide (uv.1.length ≤ o) && decide (o < uv.1.length + uv.2.length) &&
      ((uv.1 ++ uv.2).getD o (0, false)).2
  | none => false

/-- **The starts with readers on the target legs read backwards** of the local tensors that carry no wire across. -/
def Record.addStarts (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) : Bool := starts i j o || Record.bwdOut Cat K r i j o

/-! ## The evaluation expression does not read the added legs -/

theorem readsAt_congr (ws : WordProgram) {lg lg' : ℕ → Letter → CExpr P.R.signature} :
    ∀ (off : ℕ) (w : Word), (∀ o a, off ≤ o → o < off + w.length → lg o a = lg' o a) →
      Cat.readsAt ws lg off w = Cat.readsAt ws lg' off w
  | _, [], _ => rfl
  | off, a :: rest, h => by
      simp only [PlusCatalogue.readsAt]
      rw [h off a le_rfl (by simp), readsAt_congr ws (off + 1) rest fun o b h₁ h₂ =>
        h o b (by omega) (by simp at h₂ ⊢; omega)]

theorem nodePlus_leg_congr (ws : WordProgram) (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (hf : ∀ t s g, e ≠ .fixed t s g) (hm : ∀ t s g, e ≠ .fixedMap t s g) (hd : ∀ t w, e ≠ .detached t w) :
    Cat.nodePlus ws leg K legs env i e = Cat.nodePlus ws leg' K legs env i e := by
  cases e with
  | fixed t s g => exact absurd rfl (hf t s g)
  | fixedMap t s g => exact absurd rfl (hm t s g)
  | detached t w => exact absurd rfl (hd t w)
  | _ => rfl

/-- **The evaluation of a node reads only the source legs of the first local tensor.** -/
theorem evalNode_leg_congr (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (hdet : ∀ t w, e = .detached t w → ∀ o a, leg i 0 o a = leg' i 0 o a)
    (hfix : ∀ t s g, (e = .fixed t s g ∨ e = .fixedMap t s g) →
      ∀ o a, o < (Cat.flatW (legWord r.program s)).length → leg i 0 o a = leg' i 0 o a) :
    evalNode Cat Ev K leg r legs env i e = evalNode Cat Ev K leg' r legs env i e := by
  cases e with
  | detached t w =>
      have h := hdet t w rfl
      have hl : leg i 0 = leg' i 0 := funext fun o => funext fun a => h o a
      simp only [evalNode, evalIsland, hl]
  | fixed t s g =>
      simp only [evalNode, evalFixed]
      rw [readsAt_congr Cat r.program 0 _ fun o a _ h₂ => hfix t s g (Or.inl rfl) o a (by omega)]
  | fixedMap t s g =>
      simp only [evalNode, evalFixed]
      rw [readsAt_congr Cat r.program 0 _ fun o a _ h₂ => hfix t s g (Or.inr rfl) o a (by omega)]
  | _ => rfl

theorem evalFrom_leg_congr (leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item))
    (hnode : ∀ i env, evalNode Cat Ev K leg r legs env i (r.exprs.getD i (.cup 0)) =
      evalNode Cat Ev K leg' r legs env i (r.exprs.getD i (.cup 0))) :
    ∀ (l : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))), l = r.exprs.drop i →
      evalFrom Cat Ev K leg r legs i acc l = evalFrom Cat Ev K leg' r legs i acc l
  | [], _, _, _ => rfl
  | e :: rest, i, acc, hl => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have h1 : (r.exprs.drop i)[0]? = some e := by rw [← hl]; rfl
        rw [List.getElem?_drop, Nat.add_zero] at h1
        simp [List.getD_eq_getElem?_getD, h1]
      have hrest : rest = r.exprs.drop (i + 1) := by
        rw [← List.drop_drop, ← hl]; rfl
      simp only [evalFrom]
      have hn := hnode i (fun j => acc.getD j none)
      rw [he] at hn
      rw [hn]
      exact evalFrom_leg_congr leg leg' legs hnode rest (i + 1) _ hrest

/-- **A target leg read backwards is no source leg of the first local tensor of a fixed node.** -/
theorem bwdOut_fixed_zero {i o : ℕ} {t : ℕ} {s g : List ℕ}
    (he : r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g)
    (ho : o < (Cat.flatW (legWord r.program s)).length) :
    Record.bwdOut Cat K r i 0 o = false := by
  unfold Record.bwdOut Record.legWords
  rcases he with he | he <;>
  · rw [he]
    simp only [true_and]
    split_ifs
    · simp [show ¬ ((Cat.flatW (legWord r.program s)).length ≤ o) from Nat.not_le.mpr ho]
    · simp

/-- **The evaluation expression with readers on the target legs read backwards** is the evaluation expression. -/
theorem evalWith_addStarts (starts : ℕ → ℕ → ℕ → Bool) :
    Record.evalWith Cat Ev K (Record.addStarts Cat K r starts) r = Record.evalWith Cat Ev K starts r := by
  have hleg : ∀ i o a, Record.bwdOut Cat K r i 0 o = false →
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0 o a =
        Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0 o a := by
    intro i o a h
    simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, Record.addStarts, h, Bool.or_false]
  unfold Record.evalWith Record.evalWithG
  congr 2
  rw [evalFrom_leg_congr Cat Ev K r _ _ (r.exprLegs K) ?_ r.exprs 0 [] (by simp)]
  intro i env
  apply evalNode_leg_congr
  · intro t w he o a
    apply hleg
    unfold Record.bwdOut
    rw [fwdNode_detached_zero r he, Bool.false_and]
  · intro t s g he o a ho
    exact hleg i o a (bwdOut_fixed_zero Cat K r he ho)

end SymPlGH.Paper.Section14Record
