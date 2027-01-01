module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePieces
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSpecEq

/-!
# The complete parts of a partial tree by the printing stack

Lemmas 12.7, 12.8 and 15.18 and Theorem 15.20.

The tokens of a flat tree state whose part is complete after `J` steps (`seFins`) are exactly the tokens of the
complete parts of its partial tree before the `J`-th step, in order (`doneItems`). Reading these tokens with their
labels by the printing stack pushes the entries of the complete parts, whose coded trees are the codes of the trees of
the parts (`foldl_doneItems`, `piecesT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The items of the parts complete after `J` steps**: the items whose completion step is at most `J`. -/
def doneItems {α : Type} (J : ℕ) (items : List α) (fins : List ℕ) : List α :=
  ((items.zip fins).filter fun p => decide (p.2 ≤ J)).map Prod.fst

/-- The done items of a concatenation are the done items of the parts. -/
theorem doneItems_append {α : Type} (J : ℕ) (A A' : List α) (F F' : List ℕ) (h : A.length = F.length) :
    doneItems J (A ++ A') (F ++ F') = doneItems J A F ++ doneItems J A' F' := by
  unfold doneItems
  rw [List.zip_append h, List.filter_append, List.map_append]

/-- When every finish is at most `J`, every item is done. -/
theorem doneItems_all {α : Type} (J : ℕ) (A : List α) (F : List ℕ) (h : A.length = F.length)
    (hF : ∀ f ∈ F, f ≤ J) : doneItems J A F = A := by
  unfold doneItems
  rw [List.filter_eq_self.mpr fun p hp => decide_eq_true (hF _ (List.of_mem_zip hp).2), List.map_fst_zip (by omega)]

/-- When every finish is after `J`, no item is done. -/
theorem doneItems_none {α : Type} (J : ℕ) (A : List α) (F : List ℕ) (hF : ∀ f ∈ F, J < f) :
    doneItems J A F = [] := by
  unfold doneItems
  rw [List.filter_eq_nil_iff.mpr fun p hp => by
    have := hF _ (List.of_mem_zip hp).2
    simp only [decide_eq_true_eq]
    omega]
  rfl

/-- Shifting the finishes by `d` is lowering `J` by `d`. -/
theorem doneItems_shift {α : Type} (J d : ℕ) (A : List α) (F : List ℕ) (hd : d ≤ J) :
    doneItems J A (F.map (· + d)) = doneItems (J - d) A F := by
  unfold doneItems
  induction A generalizing F with
  | nil => simp
  | cons a A ih =>
    cases F with
    | nil => simp
    | cons f F =>
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
      have e : decide (f + d ≤ J) = decide (f ≤ J - d) := by
        simp only [decide_eq_decide]
        omega
      rw [e]
      split_ifs
      · simp only [List.map_cons]
        rw [ih F]
      · exact ih F

variable {n : ℕ} {S : CouponSignature n}

/-- The completion steps of the tokens of an expression are at most its number of steps. -/
theorem seFins_le_seSteps : ∀ {u v : List (Fin n)} (e : Expr S u v), ∀ f ∈ seFins (seOf e), f ≤ seSteps (seOf e)
  | _, _, .coupon _, f, hf => by simp [seOf, seLeaf, seFins, seSteps] at hf ⊢; omega
  | _, _, .id _, f, hf => by simp [seOf, seLeaf, seFins, seSteps] at hf ⊢; omega
  | _, _, .read _, f, hf => by simp [seOf, seLeaf, seFins, seSteps] at hf ⊢; omega
  | _, _, .comp s L, f, hf => by
    simp only [seOf, seFins_seComp, List.mem_append, List.mem_map, List.mem_singleton] at hf
    simp only [seOf, seSteps_seComp]
    rcases hf with (hf | ⟨_, -, rfl⟩) | rfl
    · have := seFins_le_seSteps s f hf
      omega
    · exact le_rfl
    · exact le_rfl
  | _, _, .tensor f g, x, hx => by
    simp only [seOf, seFins_seTensor, List.mem_append, List.mem_map, List.mem_singleton] at hx
    simp only [seOf, seSteps_seTensor]
    rcases hx with (⟨y, hy, rfl⟩ | hx) | rfl
    · have := seFins_le_seSteps f y hy
      omega
    · have := seFins_le_seSteps g x hx
      omega
    · exact le_rfl

open Bend in
/-- Every token of a flat tree state completes after its first step at least. -/
theorem one_le_seFins {v : List (Fin n)} {e : Expr S [] v} (he : IsFlatTreeState e) :
    ∀ f ∈ seFins (seOf e), 1 ≤ f := by
  induction he with
  | state k h =>
    rw [seOf_cast]
    intro f hf
    simp only [seOf, seLeaf, seFins, ↓reduceIte, List.mem_singleton] at hf
    omega
  | insert s k h _ ih =>
    intro f hf
    simp only [seOf, seFins_seComp, List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with (hf | ⟨_, -, rfl⟩) | rfl
    · exact ih f hf
    · omega
    · omega
  | read s _ ih =>
    intro f hf
    simp only [seOf, seFins_seComp, List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with (hf | ⟨_, -, rfl⟩) | rfl
    · exact ih f hf
    · omega
    · omega
  | juxtapose s s' _ _ ih ih' =>
    intro f hf
    simp only [seOf, seFins_seTensor, List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with (⟨y, hy, rfl⟩ | hf) | rfl
    · have := ih y hy
      omega
    · exact ih' f hf
    · omega

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) {T : PTables}

/-- The post-order labels have one entry per token. -/
theorem length_postLabels {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : (Expr.postLabels code hr e ℓ).length = e.tokens.length :=
  (Expr.prefix_align code hr e ℓ 0).2.2.1

omit laws in
/-- The printing items of a whole expression complete after its last step. -/
theorem doneItems_whole {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (J : ℕ) (hJ : R.treeStepCount e ≤ J) :
    doneItems J (e.tokens.zip (Expr.postLabels code hr e ℓ)) (seFins (seOf e)) =
      e.tokens.zip (Expr.postLabels code hr e ℓ) := by
  refine doneItems_all J _ _ ?_ fun f hf => ?_
  · rw [List.length_zip, R.length_postLabels code hr, length_seFins_seOf, min_self]
  · have := seFins_le_seSteps e f hf
    rw [R.seSteps_seOf] at this
    omega

open Bend in
/-- **The printing stack reads the complete parts of a partial tree** (Lemmas 12.7 and 12.8 and Theorem 15.20): reading
the tokens
of a flat tree state whose part is complete after `J` steps pushes entries whose coded trees are the codes of the trees
of the complete parts before the `J`-th step. -/
theorem foldl_doneItems (hS : R.PSpec code T) {v : List (Fin R.letters)} {e : Expr R.signature [] v}
    (he : IsFlatTreeState e) :
    ∀ J ≤ R.treeStepCount e, ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (st : List PEntry), ∃ P : List PEntry,
      (doneItems J (e.tokens.zip (Expr.postLabels code hr e ℓ)) (seFins (seOf e))).foldl (printStep T) st =
        P.reverse ++ st ∧
      P.map (fun E => E.2.2.2.1) = (R.piecesT laws e ℓ J).map (Option.map (R.codeA code)) := by
  have hwhole : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ht : IsFlatTreeState t)
      (ℓ : Expr.Labels R.Perms R.readerCount t) (st : List PEntry),
      (t.tokens.zip (Expr.postLabels code hr t ℓ)).foldl (printStep T) st = [R.pentryOf T code t ℓ].reverse ++ st ∧
      [R.pentryOf T code t ℓ].map (fun E => E.2.2.2.1) = [(R.treeOf laws t ℓ).map (R.codeA code)] := by
    intro w t ht ℓ st
    refine ⟨?_, ?_⟩
    · rw [foldl_printStep code hS.out hr t ℓ st]
      rfl
    · simp only [List.map_cons, List.map_nil, pentryOf]
      rw [treeFlat_eq laws hS code.injective ht ℓ]
  induction he with
  | state k h =>
    intro J hJ ℓ st
    rw [R.treeStepCount_cast h] at hJ
    change J ≤ 1 at hJ
    have hpieces : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u')
        (ℓ : Expr.Labels R.Perms R.readerCount
          (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k))) (J : ℕ),
        R.piecesT laws (hu ▸ Expr.coupon k) ℓ J = if J = 0 then [] else [R.treeOf laws (hu ▸ Expr.coupon k) ℓ] := by
      intro u' hu ℓ J
      subst hu
      rfl
    have hfins : seFins (seOf (h ▸ Expr.coupon k : Expr R.signature [] (R.signature.output k))) = [1] := by
      rw [seOf_cast]
      rfl
    rcases Nat.lt_or_ge J 1 with h0 | h1
    · obtain rfl : J = 0 := by omega
      refine ⟨[], ?_, ?_⟩
      · rw [hfins, doneItems_none 0 _ _ (by simp)]
        rfl
      · rw [hpieces h ℓ 0]
        rfl
    · obtain rfl : J = 1 := by omega
      obtain ⟨h1', h2'⟩ := hwhole _ (IsFlatTreeState.state k h) ℓ st
      refine ⟨_, ?_, h2'.trans ?_⟩
      · rw [R.doneItems_whole code hr _ ℓ 1 (by rw [R.treeStepCount_cast h]; rfl)]
        exact h1'
      · rw [hpieces h ℓ 1]
        rfl
  | @insert l r s k h hs ih =>
    intro J hJ ℓ st
    change J ≤ R.treeStepCount s + 1 at hJ
    rcases Nat.lt_or_ge J (R.treeStepCount s + 1) with hlt | hge
    · obtain ⟨P, h1, h2⟩ := ih J (by omega) ℓ.2.1 st
      refine ⟨P, ?_, ?_⟩
      · rw [← h1]
        congr 1
        change doneItems J (((s.tokens ++ _) ++ [(3, [])]).zip ((Expr.postLabels code hr s ℓ.2.1 ++ _) ++ _))
          (seFins (seComp (seOf s) (seOf _))) = _
        rw [seFins_seComp, List.zip_append (by simp [R.length_postLabels code hr]),
          List.zip_append (by rw [R.length_postLabels code hr]),
          doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
          doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf])]
        rw [doneItems_none J _ ((seFins (seOf _)).map _) (by
            intro f hf
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
            rw [R.seSteps_seOf]
            omega),
          doneItems_none J _ [_] (by
            intro f hf
            rw [List.mem_singleton] at hf
            subst hf
            rw [R.seSteps_seOf]
            omega)]
        simp only [List.append_nil]
      · rw [h2]
        simp only [piecesT, show J ≤ R.treeStepCount s by omega, ↓reduceIte]
    · obtain rfl : J = R.treeStepCount s + 1 := by omega
      obtain ⟨h1, h2⟩ := hwhole _ (IsFlatTreeState.insert s k h hs) ℓ st
      refine ⟨_, ?_, h2.trans ?_⟩
      · rw [R.doneItems_whole code hr _ ℓ (R.treeStepCount s + 1) le_rfl]
        exact h1
      · simp only [piecesT, show ¬ R.treeStepCount s + 1 ≤ R.treeStepCount s by omega, ↓reduceIte,
          List.map_cons, List.map_nil]
  | @read l r a s hs ih =>
    intro J hJ ℓ st
    change J ≤ R.treeStepCount s + 1 at hJ
    rcases Nat.lt_or_ge J (R.treeStepCount s + 1) with hlt | hge
    · obtain ⟨P, h1, h2⟩ := ih J (by omega) ℓ.2.1 st
      refine ⟨P, ?_, ?_⟩
      · rw [← h1]
        congr 1
        change doneItems J (((s.tokens ++ _) ++ [(3, [])]).zip ((Expr.postLabels code hr s ℓ.2.1 ++ _) ++ _))
          (seFins (seComp (seOf s) (seOf _))) = _
        rw [seFins_seComp, List.zip_append (by simp [R.length_postLabels code hr]),
          List.zip_append (by rw [R.length_postLabels code hr]),
          doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
          doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf])]
        rw [doneItems_none J _ ((seFins (seOf _)).map _) (by
            intro f hf
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
            rw [R.seSteps_seOf]
            omega),
          doneItems_none J _ [_] (by
            intro f hf
            rw [List.mem_singleton] at hf
            subst hf
            rw [R.seSteps_seOf]
            omega)]
        simp only [List.append_nil]
      · rw [h2]
        simp only [piecesT, show J ≤ R.treeStepCount s by omega, ↓reduceIte]
    · obtain rfl : J = R.treeStepCount s + 1 := by omega
      obtain ⟨h1, h2⟩ := hwhole _ (IsFlatTreeState.read s hs) ℓ st
      refine ⟨_, ?_, h2.trans ?_⟩
      · rw [R.doneItems_whole code hr _ ℓ (R.treeStepCount s + 1) le_rfl]
        exact h1
      · simp only [piecesT, show ¬ R.treeStepCount s + 1 ≤ R.treeStepCount s by omega, ↓reduceIte,
          List.map_cons, List.map_nil]
  | juxtapose s s' hs hs' ih ih' =>
    intro J hJ ℓ st
    change J ≤ R.treeStepCount s' + R.treeStepCount s + 1 at hJ
    have hsplit : doneItems J ((Expr.tensor s s').tokens.zip (Expr.postLabels code hr (Expr.tensor s s') ℓ))
        (seFins (seOf (Expr.tensor s s'))) =
        doneItems J (s.tokens.zip (Expr.postLabels code hr s ℓ.2.1))
            ((seFins (seOf s)).map (· + R.treeStepCount s')) ++
          doneItems J (s'.tokens.zip (Expr.postLabels code hr s' ℓ.2.2)) (seFins (seOf s')) ++
          doneItems J [((4, []), [(code ℓ.1).val])] [R.treeStepCount s' + R.treeStepCount s + 1] := by
      change doneItems J (((s.tokens ++ s'.tokens) ++ [(4, [])]).zip
        ((Expr.postLabels code hr s ℓ.2.1 ++ Expr.postLabels code hr s' ℓ.2.2) ++ [[(code ℓ.1).val]]))
        (seFins (seTensor (seOf s) (seOf s'))) = _
      rw [seFins_seTensor, List.zip_append (by simp [R.length_postLabels code hr]),
        List.zip_append (by rw [R.length_postLabels code hr]),
        doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
        doneItems_append _ _ _ _ _ (by simp [R.length_postLabels code hr, length_seFins_seOf]),
        R.seSteps_seOf, R.seSteps_seOf]
      rfl
    rcases Nat.lt_or_ge J (R.treeStepCount s' + R.treeStepCount s + 1) with hlt | hge
    · have hlast : doneItems J [((((4 : ℕ), ([] : List ℕ)) : ExprToken), [(code ℓ.1).val])]
          [R.treeStepCount s' + R.treeStepCount s + 1] = [] := doneItems_none J _ _ (by simp; omega)
      rcases Nat.lt_or_ge J (R.treeStepCount s') with h1 | h1
      · obtain ⟨P, hP1, hP2⟩ := ih' J h1.le ℓ.2.2 st
        refine ⟨P, ?_, ?_⟩
        · rw [hsplit, hlast, doneItems_none J _ ((seFins (seOf s)).map _) (by
            intro f hf
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
            have := one_le_seFins hs g hg
            omega)]
          simpa using hP1
        · rw [hP2]
          simp only [piecesT, h1, ↓reduceIte]
      · obtain ⟨P, hP1, hP2⟩ := ih (J - R.treeStepCount s') (by omega) ℓ.2.1 st
        obtain ⟨hQ1, hQ2⟩ := hwhole _ hs' ℓ.2.2 (P.reverse ++ st)
        refine ⟨P ++ [R.pentryOf T code s' ℓ.2.2], ?_, ?_⟩
        · rw [hsplit, hlast, doneItems_shift J _ _ _ h1,
            R.doneItems_whole code hr s' ℓ.2.2 J (by omega), List.append_nil, List.foldl_append, hP1, hQ1]
          simp
        · rw [List.map_append, hP2, hQ2]
          simp only [piecesT, show ¬ J < R.treeStepCount s' by omega,
            show J ≤ R.treeStepCount s' + R.treeStepCount s by omega, ↓reduceIte, List.map_append,
            List.map_cons, List.map_nil]
    · obtain rfl : J = R.treeStepCount s' + R.treeStepCount s + 1 := by omega
      obtain ⟨h1, h2⟩ := hwhole _ (IsFlatTreeState.juxtapose s s' hs hs') ℓ st
      refine ⟨_, ?_, h2.trans ?_⟩
      · rw [R.doneItems_whole code hr _ ℓ (R.treeStepCount s' + R.treeStepCount s + 1) le_rfl]
        exact h1
      · simp only [piecesT, show ¬ R.treeStepCount s' + R.treeStepCount s + 1 < R.treeStepCount s' by omega,
          show ¬ R.treeStepCount s' + R.treeStepCount s + 1 ≤ R.treeStepCount s' + R.treeStepCount s by omega,
          ↓reduceIte, List.map_cons, List.map_nil]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
