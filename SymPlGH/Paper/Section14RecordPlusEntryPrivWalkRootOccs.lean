module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkEvalLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkPlusShape
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The occurrences of the evaluation expression of `D⁺` are read at their outputs (Section 14.10)

No coupon of the evaluation expression of `D⁺` needs to carry positions (`privOccReadOI`, the condition `OccReadOI` of
the walk with no carrying coupon): outside the island cores its only occurrences are those of the fixed tensors, each
read at all its outputs by one reader layer (`evalFixed`); the listed readouts, equality tensors and inclusions of the
detached trees lie inside their island cores, where every occurrence is a decoder read at its outputs but the last
colour (`decoderExpr`, `occReadS_islandBody`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The island cores -/

section Island

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

/-- A decoder is read at its outputs but the last colour. -/
theorem occReadS_decoderExpr (k : Fin S.coupons) (r : ℕ) :
    CExpr.OccReadS (fun _ => false) (decoderExpr k r : CExpr S) :=
  Or.inr ⟨trivial, Or.inl (by simp [occReadNode, occReadLeg])⟩

/-- **Every occurrence of the enlarged recursion of a tree is read at its outputs**, with no carrying coupon. -/
theorem occReadS_islandBody : ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e →
    CExpr.OccReadS (fun _ => false) e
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
              exact occReadS_islandBody b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact occReadS_islandBody a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact Or.inr ⟨trivial, occReadS_islandBody a _ _ ha, occReadS_islandBody b _ _ hb⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨trivial, trivial, occReadS_islandBody c _ _ he', trivial⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨⟨trivial, Or.inr ⟨⟨occReadS_decoderExpr d I.a, trivial⟩, trivial, trivial, trivial⟩,
        trivial⟩, trivial⟩

/-- **Every occurrence of an island core is read at its outputs**, with no carrying coupon. -/
theorem occReadS_islandCore {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c) :
    CExpr.OccReadS (fun _ => false) c := by
  obtain ⟨e, he, rfl⟩ := islandCore_eq I h
  exact Or.inr ⟨trivial, Or.inr ⟨trivial, occReadS_islandBody I g 0 e he⟩⟩

end Island

/-! ## The leaves outside the cores -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (island : CExpr S → Bool)

/-- **The island test with the occurrences read by one reader layer**: an island core, or an occurrence read at its
outputs by one reader layer. -/
def occIsland : CExpr S → Bool
  | .comp f g => island (.comp f g) || occReadNode (fun _ => false) f g
  | _ => false

variable {island}

/-- **An expression whose leaves outside these cores are no occurrences is read at its occurrences**, with no
carrying coupon, when its island cores are. -/
theorem occReadOI_of_leavesOut : ∀ {c : CExpr S},
    LeavesOut (occIsland island) (fun s => ∀ k, s ≠ .occ k)
      (fun s => island s = true → CExpr.OccReadS (fun _ => false) s) c →
    CExpr.OccReadOI (fun _ => false) island c
  | .comp f g, h => by
      rcases h with ⟨hi, hc⟩ | ⟨hf, hg⟩
      · simp only [occIsland, Bool.or_eq_true] at hi
        rcases hi with hi | hi
        · exact Or.inl ⟨hi, hc hi⟩
        · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr ⟨occReadOI_of_leavesOut hf, occReadOI_of_leavesOut hg⟩)
  | .tensor _ _, h => ⟨occReadOI_of_leavesOut h.1, occReadOI_of_leavesOut h.2⟩
  | .occ k, h => absurd rfl (h k)
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial

end Generic

/-! ## The evaluation expression -/

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)

/-- **A property of the evaluations of the nodes of a record**, from the island cores of its own detached trees, the
fixed tensors and the expansion `D⁺` of the other nodes. -/
theorem evalNode_ofMem (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Q : CExpr P.R.signature → Prop)
    (r : Record) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ)
    (e : ENode) (he : e ∈ r.exprs)
    (hisl : ∀ t w c, ENode.detached t w ∈ r.exprs → evalIsland Cat Ev K leg r i t w = some c → Q c)
    (hfix : ∀ t s g c, evalFixed Cat leg r.program i t s g = some c → Q c)
    (hplus : ∀ c, (∀ t w, e ≠ .detached t w) → (∀ t s g, e ≠ .fixed t s g) → (∀ t s g, e ≠ .fixedMap t s g) →
      Cat.nodePlus r.program leg K legs env i e = some c → Q c) :
    ∀ c, evalNode Cat Ev K leg r legs env i e = some c → Q c := by
  intro c h
  cases e
  case detached t w => exact hisl t w c he h
  case fixed t s g => exact hfix t s g c h
  case fixedMap t s g => exact hfix t s g c h
  all_goals
    simp only [evalNode] at h
    refine hplus c ?_ ?_ ?_ h
    all_goals (intros; simp)

/-- **The occurrences of the evaluation expression of a covered record are read at their outputs**: with no carrying coupon, every occurrence outside the island cores is a fixed tensor read at all its
outputs by one reader layer, and every occurrence of an island core is read at its outputs, when the labels of the
closures of the detached trees of the record pass the island test. -/
theorem privOccReadOI (r : Record) (hcov : r.Covered Cat K) (sel starts : ℕ → ℕ → ℕ → Bool) (closeL : ℕ → Bool)
    (hCl : ∀ t w sg, ENode.detached t w ∈ r.exprs → evalDetached Cat Ev K r.program t w = some sg →
      closeL (Ev.labCl sg.1 sg.2.1) = true) :
    CExpr.OccReadOI (fun _ => false) (isIslandC closeL)
      (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 := by
  refine occReadOI_of_leavesOut ?_
  have hid : ∀ p, (fun s : CExpr P.R.signature => ∀ k, s ≠ .occ k) (.identity p) := fun _ _ h => by cases h
  have hleg : ∀ i j o a, LeavesOut (occIsland (isIslandC closeL)) (fun s => ∀ k, s ≠ .occ k)
      (fun s => isIslandC closeL s = true → CExpr.OccReadS (fun _ => false) s)
      (Cat.stdLegS r.program sel starts i j o a) := by
    intro i j o a
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs <;> exact fun _ h => by cases h
  refine evalWithG_all Cat Ev K _ _ r (hid _) ?_
  intro env i e c he henv hc
  refine evalNode_ofMem Cat Ev K _ _ r (r.exprLegs K) env i e he ?_ ?_ ?_ c hc
  · intro t w c hmem h
    unfold evalIsland at h
    obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨core, hco, rfl⟩ := Option.map_eq_some_iff.mp h
    have hi : isIslandC closeL core = true := by
      obtain ⟨e', -, rfl⟩ := islandCore_eq _ hco
      exact hCl t w sg hmem hsg
    obtain ⟨e', -, rfl⟩ := islandCore_eq _ hco
    refine LeavesOut.tensor (hid _) (LeavesOut.comp (leavesOut_readsAt Cat _ hid hleg r.program i 0 0 _) ?_)
    refine LeavesOut.core ?_ (fun _ => ?_)
    · simp only [occIsland, Bool.or_eq_true]
      exact Or.inl hi
    · exact occReadS_islandCore _ hco
  · intro t s g c h
    unfold evalFixed at h
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine LeavesOut.comp (leavesOut_readsAt Cat _ hid hleg r.program i 0 0 _) (LeavesOut.core ?_ ?_)
    · simp only [occIsland, occReadNode, Bool.not_false, Bool.or_true]
    · intro hi
      exact Or.inl (by simp [occReadNode])
  · intro c hdet hfx hfm h
    exact PlusCatalogue.leavesOut_nodePlus r.program (fun _ => True) hid (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ => trivial)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) _ K (r.exprLegs K) env henv
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) i e (hcov e he) hdet hfx hfm c h

end SymPlGH.Paper.Section14Record
