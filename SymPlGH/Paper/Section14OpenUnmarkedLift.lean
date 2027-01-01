module

public import SymPlGH.Paper.Section14OpenUnmarkedStripInv

/-!
# The two marks inserted at a corner of the outer face

To run a move of Section 14 with the library's marked moves, the two marks are put into the contents of one white
corner `c` of the outer face (`OState.liftAt`): the contents of `c` become `markOne :: markTwo :: seg c`, the root tree
of the vertex of `c` gets the two mark leaves just after the leaf of the black corner before `c` (at the root, when
that corner is the root), and the outer map is read on the rotated outer reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Readings with the contents of one corner changed -/

section Reading

variable {D : Type} (dc : Deco D)

/-- The decorations with the contents of the corner `c` replaced. -/
def Deco.withSeg (c : D) (X : List Item) [DecidableEq D] : Deco D :=
  ⟨dc.right, dc.shore, dc.cname, Function.update dc.seg c X, dc.fringes⟩

/-- A reading that never reads the corner `c` is kept. -/
theorem Deco.chain_withSeg_of_not [DecidableEq D] (c : D) (X : List Item) :
    ∀ (ds : List D) (p : D), (∀ w' ∈ (p :: ds).dropLast, dc.right w' ≠ c) →
      (dc.withSeg c X).chain p ds = dc.chain p ds
  | [], _, _ => rfl
  | w :: ws, p, h => by
      have h₁ : ∀ w' ∈ (w :: ws).dropLast, dc.right w' ≠ c := fun w' hw' =>
        h w' (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hw')
      have h₂ : dc.right p ≠ c := h p (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact
        List.mem_cons_self)
      show (dc.withSeg c X).chain w ws ++ (dc.withSeg c X).entry w p = dc.chain w ws ++ dc.entry w p
      rw [Deco.chain_withSeg_of_not c X ws w h₁]
      simp only [Deco.entry, Deco.withSeg, Deco.fringeLegs, Function.update_of_ne h₂]

/-- **A reading that reads the corner `c` once**: the old contents of `c` and the new one sit between the same two
parts. -/
theorem Deco.chain_withSeg [DecidableEq D] (c : D) (X : List Item) :
    ∀ (ds : List D) (p : D), (p :: ds).dropLast.Nodup → ∀ q ∈ (p :: ds).dropLast, dc.right q = c →
      (∀ w' ∈ (p :: ds).dropLast, dc.right w' = c → w' = q) →
      ∃ A B, dc.chain p ds = A ++ dc.seg c ++ B ∧ (dc.withSeg c X).chain p ds = A ++ X ++ B
  | [], _, _, q, hq, _, _ => by simp at hq
  | w :: ws, p, hn, q, hq, hqc, huniq => by
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hn hq huniq
      show ∃ A B, dc.chain w ws ++ dc.entry w p = A ++ dc.seg c ++ B ∧
        (dc.withSeg c X).chain w ws ++ (dc.withSeg c X).entry w p = A ++ X ++ B
      by_cases hp : p = q
      · subst hp
        have hrest : ∀ w' ∈ (w :: ws).dropLast, dc.right w' ≠ c := fun w' hw' e => by
          have := huniq w' (List.mem_cons_of_mem _ hw') e
          subst this
          exact (List.nodup_cons.mp hn).1 hw'
        refine ⟨dc.chain w ws ++ (dc.fringeLegs (dc.right w)).map Sum.inl, [], ?_, ?_⟩
        · simp only [Deco.entry, hqc, List.append_nil, List.append_assoc]
        · rw [Deco.chain_withSeg_of_not dc c X ws w hrest]
          simp only [Deco.entry, Deco.withSeg, Deco.fringeLegs, hqc, Function.update_self, List.append_nil,
            List.append_assoc]
      · have hq' : q ∈ (w :: ws).dropLast := by
          rcases List.mem_cons.mp hq with h | h
          · exact absurd h.symm hp
          · exact h
        have hpc : dc.right p ≠ c := fun e => hp (huniq p List.mem_cons_self e)
        obtain ⟨A, B, h₁, h₂⟩ := Deco.chain_withSeg c X ws w (List.nodup_cons.mp hn).2 q hq' hqc
          (fun w' hw' e => huniq w' (List.mem_cons_of_mem _ hw') e)
        refine ⟨A, B ++ dc.entry w p, ?_, ?_⟩
        · rw [h₁]; simp only [List.append_assoc]
        · rw [h₂]
          have : (dc.withSeg c X).entry w p = dc.entry w p := by
            simp only [Deco.entry, Deco.withSeg, Deco.fringeLegs, Function.update_of_ne hpc]
          rw [this]
          simp only [List.append_assoc]

/-- The darts read as previous darts by the reading of a face: every dart of the face. -/
theorem reading_prevs_perm {ds : List D} {g : D} (hg : ds.getLast? = some g) : ((g :: ds).dropLast).Perm ds := by
  have hne : ds ≠ [] := by rintro rfl; simp at hg
  rw [List.dropLast_cons_of_ne_nil hne]
  have e := List.dropLast_append_getLast hne
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hg
  subst hg
  conv_rhs => rw [← e]
  exact List.perm_append_singleton _ _ |>.symm

/-- **The reading of a face reading the corner `c` once** (at the dart `q` of the face, `right q = c`). -/
theorem Deco.reading_withSeg [DecidableEq D] (c : D) (X : List Item) {ds : List D} (hn : ds.Nodup) {q : D}
    (hq : q ∈ ds) (hqc : dc.right q = c) (huniq : ∀ w' ∈ ds, dc.right w' = c → w' = q) :
    ∃ A B, dc.reading ds = A ++ dc.seg c ++ B ∧ (dc.withSeg c X).reading ds = A ++ X ++ B := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp hg] at hq
  | some g =>
      have hp := reading_prevs_perm hg
      exact dc.chain_withSeg c X ds g (hp.nodup_iff.mpr hn) q (hp.mem_iff.mpr hq) hqc
        (fun w' hw' e => huniq w' (hp.mem_iff.mp hw') e)

/-- A reading of a face not reading the corner `c` is kept. -/
theorem Deco.reading_withSeg_of_not [DecidableEq D] (c : D) (X : List Item) {ds : List D}
    (h : ∀ w' ∈ ds, dc.right w' ≠ c) : (dc.withSeg c X).reading ds = dc.reading ds := by
  unfold Deco.reading
  cases hg : ds.getLast? with
  | none => rfl
  | some g =>
      have hp := reading_prevs_perm hg
      exact dc.chain_withSeg_of_not c X ds g fun w' hw' => h w' (hp.mem_iff.mp hw')

end Reading

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The lift -/

namespace OState

variable (st : OState D)

/-- The mark leaves put into the root tree of the vertex `v` of the corner `c`: just after the leaf of the black
corner before `c`, or at the root when that corner is the root. -/
def liftTree (v : VRec D) (c : D) : CTree :=
  if st.S.left c = v.root then .copy (.cons (.leaf markOne) (.cons (.leaf markTwo) (.cons v.tree .nil)))
  else v.tree.substAt (st.cname (st.S.left c))
    (.copy (.cons (.leaf (st.cname (st.S.left c))) (.cons (.leaf markOne) (.cons (.leaf markTwo) .nil))))

/-- The contents of the white corners with the two marks put first into the contents of `c`. -/
def liftSeg (c : D) : D → List Item :=
  Function.update st.seg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c)

/-- The outer map of the lift: on the outer reading with the marks it reads the outer map on the outer reading. -/
def liftMap (c : D) : List ℕ → ℂ :=
  match st.pieces with
  | [.face ds] =>
      rotMap st.outerMap
        (legShift ((st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c)).reading ds)
          (((st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c)).reading ds).idxOf
            (Sum.inr markOne) + 1))
        (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1))
  | _ => st.outerMap

/-- **The two marks put into the white corner `c`** (of the outer face): into its contents, into the root tree of its
vertex, and the outer map read on the outer reading with the marks. -/
def liftAt (c : D) : OState D :=
  { st with
    verts := st.verts.map fun v => if c ∈ v.ds then ⟨v.root, v.ds, st.liftTree v c⟩ else v
    seg := st.liftSeg c
    outerMap := st.liftMap c }

theorem liftAt_deco (c : D) :
    (st.liftAt c).deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := rfl

end OState

end SymPlGH.Decision.Even.Open
