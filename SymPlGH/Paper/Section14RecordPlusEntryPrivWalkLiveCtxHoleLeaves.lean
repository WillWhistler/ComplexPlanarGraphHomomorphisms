module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripKitCoord

/-!
# The leaves of the sites of the special nodes in the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The evaluation of a detached tree (an island core read at its bank word) and of a fixed tensor have no cup, their caps
are on the dual strand `aV` of the island, and their tables carry the labels of the island core: its closure, its unit,
its products, strips and leaves (`CExpr.HoleLeaves`; `islandBody_holeLeaves`, `islandCore_holeLeaves`,
`readsAt_holeLeaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves of a site of a special node**: no cup, the caps on the word `q₀`, the tables with labels in `P`. -/
def CExpr.HoleLeaves (q₀ : ℕ × Bool) (P : ℕ → Prop) : CExpr S → Prop
  | .comp f g => CExpr.HoleLeaves q₀ P f ∧ CExpr.HoleLeaves q₀ P g
  | .tensor f g => CExpr.HoleLeaves q₀ P f ∧ CExpr.HoleLeaves q₀ P g
  | .cup _ => False
  | .cap q => q = q₀
  | .table l _ _ => P l
  | _ => True

theorem CExpr.HoleLeaves.leaf {q₀ : ℕ × Bool} {P : ℕ → Prop} :
    ∀ {c : CExpr S} {o p : ℕ} {J : CExpr S}, CExpr.HoleLeaves q₀ P c → (p, J) ∈ leavesFrom c o →
      CExpr.HoleLeaves q₀ P J
  | .comp f g, o, p, J, h, hJ => by
      rcases List.mem_append.mp hJ with hJ | hJ
      · exact CExpr.HoleLeaves.leaf h.1 hJ
      · exact CExpr.HoleLeaves.leaf h.2 hJ
  | .tensor f g, o, p, J, h, hJ => by
      rcases List.mem_append.mp hJ with hJ | hJ
      · exact CExpr.HoleLeaves.leaf h.1 hJ
      · exact CExpr.HoleLeaves.leaf h.2 hJ
  | .cup _, _, _, _, h, hJ | .cap _, _, _, _, h, hJ | .table _ _ _, _, _, _, h, hJ | .identity _, _, _, _, h, hJ
  | .occ _, _, _, _, h, hJ | .read _, _, _, _, h, hJ | .select _, _, _, _, h, hJ => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hJ
      obtain ⟨-, rfl⟩ := hJ
      exact h

variable (I : IslandPorts S) (P : ℕ → Prop)

theorem decoderExpr_holeLeaves (q₀ : ℕ × Bool) (k : Fin S.coupons) (r : ℕ) :
    CExpr.HoleLeaves q₀ P (decoderExpr k r) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- **The enlarged recursion of a tree has no cup, its caps on `aV`, its tables with the labels of its products,
strips and leaves.** -/
theorem islandBody_holeLeaves (hDp : P I.labDp) (hSl : ∀ Y, P (I.labSl Y)) (hDl : ∀ Z, P (I.labDl Z)) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → CExpr.HoleLeaves I.aV P e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact islandBody_holeLeaves hDp hSl hDl b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact islandBody_holeLeaves hDp hSl hDl a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact ⟨hDp, islandBody_holeLeaves hDp hSl hDl a _ _ ha, islandBody_holeLeaves hDp hSl hDl b _ _ hb⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hSl Y, trivial, islandBody_holeLeaves hDp hSl hDl c _ _ he', trivial⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨trivial, ⟨⟨decoderExpr_holeLeaves P _ d _, trivial⟩, trivial, rfl, trivial⟩, trivial⟩, hDl Z⟩

/-- **An island core has no cup, its caps on `aV`, its tables with the labels of its closure, its unit, its products,
strips and leaves.** -/
theorem islandCore_holeLeaves (hCl : P I.labCl) (hCu : P I.labCu) (hDp : P I.labDp) (hSl : ∀ Y, P (I.labSl Y))
    (hDl : ∀ Z, P (I.labDl Z)) {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c) :
    CExpr.HoleLeaves I.aV P c := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hCl, hCu, islandBody_holeLeaves I P hDp hSl hDl g 0 e he⟩

end Generic

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The legs read at a word have no cup, cap or table.** -/
theorem readsAt_holeLeaves (q₀ : ℕ × Bool) (Q : ℕ → Prop) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (o : ℕ) (w : Word), CExpr.HoleLeaves q₀ Q (Cat.readsAt ws lg o w)
  | _, [] => by simp [PlusCatalogue.readsAt, CExpr.HoleLeaves]
  | o, a :: rest => by
      simp only [PlusCatalogue.readsAt]
      refine ⟨?_, readsAt_holeLeaves q₀ Q lg hlg (o + 1) rest⟩
      have := hlg o a
      generalize lg o a = c at this
      cases c <;> simp_all [legPiece, CExpr.HoleLeaves]

end Plus

end SymPlGH.Paper.Section14Record
