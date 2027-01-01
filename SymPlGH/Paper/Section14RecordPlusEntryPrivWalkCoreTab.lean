module

public import SymPlGH.Paper.Section14RecordPlusEvalIsland
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkCores
public import SymPlGH.Even.Direct.Route.RouteFlowCores
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The tables and reader layers of an island core

The island core of a tree (`islandCore`) has the closure coupon at its root, so it passes the island test. Its tables
are its closure, the unit and the split of the enlarged COPY (local coupons), its strips (strip coupons) and its leaves
(leaf coupons on the words of the leaves, `islandDecWords`): when the labels have these classes and differ from the
transport label, every node of the core has the condition of the tables of the cores (`CoreTab`), and its reader
layers, those of the decoders, have at most `couponArity` letters (`islandCore_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (ws : WordProgram) (Zs : List Word)

/-- **The words of the leaves of a tree are words of the leaves**: at the enlarged leaf of a decoder written at the
index `k`, the word of the port `wp k`. -/
def islandDecWords : GTree → ℕ → Prop
  | .unit, _ => True
  | .prod a b, k => islandDecWords a k ∧ islandDecWords b (k + a.islandWords)
  | .strip _ c, k => islandDecWords c (k + 3)
  | .dec _ _, k => portWordAt ws (I.wp k) ∈ Zs

variable (closeL localL stripL leafL : ℕ → Bool) (trLabel : ℕ)

/-- The condition of the tables of the cores and the short reader layers, at a leaf. -/
def CoreLeaf (s : CExpr S) : Prop :=
  CoreTab closeL localL stripL leafL Zs ws trLabel s ∧ ∀ ls, s = .select ls → ls.length ≤ couponArity S

variable {I ws Zs closeL localL stripL leafL trLabel}

theorem coreLeaf_of {s : CExpr S} (ht : ∀ l a b, s ≠ .table l a b) (hs : ∀ ls, s ≠ .select ls) :
    CoreLeaf ws Zs closeL localL stripL leafL trLabel s := by
  refine ⟨?_, fun ls h => absurd h (hs ls)⟩
  cases s <;> first | trivial | exact absurd rfl (ht _ _ _)

/-- **Every node with the condition of the tables of the cores at its leaves has it.** -/
theorem coreTab_of_leavesAll {c : CExpr S} (h : LeavesAll (CoreLeaf ws Zs closeL localL stripL leafL trLabel) c) :
    ∀ g, COccurs g c → CoreTab closeL localL stripL leafL Zs ws trLabel g := by
  induction c
  case comp f g' ihf ihg =>
      intro g hg
      cases hg with
      | refl => trivial
      | compL hg => exact ihf h.1 g hg
      | compR hg => exact ihg h.2 g hg
  case tensor f g' ihf ihg =>
      intro g hg
      cases hg with
      | refl => trivial
      | tens_l hg => exact ihf h.1 g hg
      | tens_r hg => exact ihg h.2 g hg
  all_goals
    intro g hg
    cases hg
    exact h.1

/-- **Short reader layers at the leaves give short reader layers.** -/
theorem layersLE_of_coreLeaves {c : CExpr S} (h : LeavesAll (CoreLeaf ws Zs closeL localL stripL leafL trLabel) c) :
    c.LayersLE (couponArity S) := by
  induction c
  case comp f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  case tensor f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  case select ls => exact h.2 ls rfl
  all_goals trivial

variable (hDp : localL I.labDp = true) (hSl : ∀ Y, stripL (I.labSl Y) = true) (hDl : ∀ Z, leafL (I.labDl Z) = true)
  (hDpT : I.labDp ≠ trLabel) (hSlT : ∀ Y, I.labSl Y ≠ trLabel) (hDlT : ∀ Z, I.labDl Z ≠ trLabel)

theorem coreLeaf_identity (p : ℕ × Bool) : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.identity p : CExpr S) :=
  coreLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h)

include hDp hSl hDl hDpT hSlT hDlT in
/-- **The enlarged recursion of a tree has the condition of the tables of the cores at its leaves.** -/
theorem islandBody_coreLeaves :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → islandDecWords I ws Zs g k →
      LeavesAll (CoreLeaf ws Zs closeL localL stripL leafL trLabel) e
  | .unit, _, _, h, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, hw => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact islandBody_coreLeaves b _ _ hb hw.2
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact islandBody_coreLeaves a _ _ ha hw.1
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact ⟨⟨⟨hDpT, Or.inl (by simp [hDp])⟩, (fun _ h => by cases h)⟩,
                islandBody_coreLeaves a _ _ ha hw.1,
                islandBody_coreLeaves b _ _ hb hw.2⟩
  | .strip Y c, k, e, h, hw => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨⟨hSlT Y, Or.inl (by simp [hSl Y])⟩, (fun _ h => by cases h)⟩, coreLeaf_identity _,
        islandBody_coreLeaves c _ _ he' hw, coreLeaf_identity _⟩
  | .dec l Z, k, e, h, hw => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have hocc : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.occ d : CExpr S) :=
        coreLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      have hcap : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.cap I.aV : CExpr S) :=
        coreLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      have hs1 : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.select (S.input d) : CExpr S) :=
        ⟨trivial, fun ls h => by cases h; exact (le_couponArity d).1⟩
      have hs2 : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.select (S.output d).dropLast : CExpr S) :=
        ⟨trivial, fun ls h => by
          cases h
          exact (by rw [List.length_dropLast]; omega : (S.output d).dropLast.length ≤ (S.output d).length).trans
            (le_couponArity d).2⟩
      have ht : CoreLeaf ws Zs closeL localL stripL leafL trLabel (.table (I.labDl Z) (I.wp (k + 1)) (I.wp k) :
          CExpr S) := ⟨⟨hDlT Z, Or.inr ⟨hDl Z, hw⟩⟩, fun _ h => by cases h⟩
      exact ⟨⟨coreLeaf_identity _, ⟨⟨⟨⟨hs1, ⟨hocc, ⟨hs2, coreLeaf_identity _⟩⟩⟩, coreLeaf_identity _⟩,
        ⟨coreLeaf_identity _, ⟨hcap, coreLeaf_identity _⟩⟩⟩, coreLeaf_identity _⟩⟩, ht⟩

include hDp hSl hDl hDpT hSlT hDlT in
/-- **An island core passes the island test, has the condition of the tables of the cores at every node and short
reader layers**, its closure a closure coupon and the unit of the enlarged COPY a local coupon, their
labels differing from the transport label, and the words of its leaves among the words of the leaves. -/
theorem islandCore_facts (hCl : closeL I.labCl = true) (hCu : localL I.labCu = true) (hClT : I.labCl ≠ trLabel)
    (hCuT : I.labCu ≠ trLabel) {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c)
    (hw : islandDecWords I ws Zs g 0) :
    isIslandC closeL c = true ∧ (∀ g', COccurs g' c → CoreTab closeL localL stripL leafL Zs ws trLabel g') ∧
      c.LayersLE (couponArity S) := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hL : LeavesAll (CoreLeaf ws Zs closeL localL stripL leafL trLabel)
      (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) e) : CExpr S) :=
    ⟨⟨⟨hClT, Or.inl (by simp [hCl])⟩, (fun _ h => by cases h)⟩,
      ⟨⟨hCuT, Or.inl (by simp [hCu])⟩, (fun _ h => by cases h)⟩,
      islandBody_coreLeaves hDp hSl hDl hDpT hSlT hDlT g 0 e he hw⟩
  exact ⟨hCl, coreTab_of_leavesAll hL, layersLE_of_coreLeaves hL⟩

end SymPlGH.Paper.Section14Record
