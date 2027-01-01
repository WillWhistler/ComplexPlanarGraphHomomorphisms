module

public import SymPlGH.Paper.Section14RecordDetachedGram
public import SymPlGH.Even.Direct.Route.RouteIslandCores

/-!
# The island core of a detached tree in the evaluation of `D⁺` (Section 14.10)

The evaluation of an entry of the table of `D⁺` reads a detached tree, given by its tree `g` of the strand of its side
(`GTree`: products, strips on a word and listed readouts), as an island core of the route: the closure of
the chart of its bank current, the unit of the enlarged COPY and the enlarged recursion of `g` (`islandBody`): a product
is the split of the enlarged COPY followed by the two factors side by side, a strip on `Y` is the strip coupon followed
by the strip around the enlarged child, and a listed readout is the decoder between the two rails followed by its leaf
coupon. The empty right factor of a product (the start of the accumulator of a forest) is erased. The words of the
ports of a strip and of a leaf are written one after the other (`islandLists`), at the ports `wp k` of the evaluation
program. The island core is an island core with independent leg addresses (`islandCore_islandCoreCK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The ports and labels of an island core**: the ports of the dual strand `[Aᵛ]`, the strand `[A]`, the empty word,
the root `[Aᵛ, A]`, the enlarged leg `[Aᵛ, Aᵛ, A]` and two enlarged legs; the labels of the closure, the unit and the
split of the enlarged COPY, of the strips on a word and of the leaves on a word; the ports `wp k` of the written words
and the decoder coupons of the listed readouts. -/
structure IslandPorts {n : ℕ} (S : CouponSignature n) where
  aV : ℕ × Bool
  a : ℕ
  empty : ℕ × Bool
  root : ℕ × Bool
  leg : ℕ × Bool
  leg2 : ℕ × Bool
  labCl : ℕ
  labCu : ℕ
  labDp : ℕ
  labSl : Word → ℕ
  labDl : Word → ℕ
  wp : ℕ → ℕ × Bool
  dec : ℕ → Option (Fin S.coupons)

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S)

/-- The number of written words of a tree: three at a strip (`Y`, `Yᵛ` and `Y [Aᵛ, Aᵛ, A] Yᵛ`), two at a leaf (`Z` and
`[Aᵛ] Z [A]`). -/
def GTree.islandWords : GTree → ℕ
  | .unit => 0
  | .prod a b => a.islandWords + b.islandWords
  | .strip _ c => 3 + c.islandWords
  | .dec _ _ => 2

/-- **The enlarged recursion of a tree**, its written words from the index `k` on; `none` for the empty tree,
and the empty right factor of a product erased. -/
def islandBody : GTree → ℕ → Option (CExpr S)
  | .unit, _ => none
  | .prod a b, k =>
      match islandBody a k, islandBody b (k + a.islandWords) with
      | some ea, some eb => some (.comp (.table I.labDp I.leg I.leg2) (.tensor ea eb))
      | some ea, none => some ea
      | none, some eb => some eb
      | none, none => none
  | .strip Y c, k => (islandBody c (k + 3)).map fun e =>
      .comp (.table (I.labSl Y) I.leg (I.wp (k + 2))) (.tensor (.identity (I.wp k)) (.tensor e (.identity (I.wp (k + 1)))))
  | .dec l Z, k => (I.dec l).map fun d =>
      .comp (.tensor (.identity I.aV) (.tensor (.comp (.tensor (decoderExpr d I.a) (.identity I.aV))
          (.tensor (.identity (I.wp k)) (.tensor (.cap I.aV) (.identity I.empty)))) (.identity (I.a, false))))
        (.table (I.labDl Z) (I.wp (k + 1)) (I.wp k))

/-- **The island core of a tree**: the closure at the port `pN` of the bank current, the unit of the
enlarged COPY, then the enlarged recursion of the tree. -/
def islandCore (pN : ℕ × Bool) (g : GTree) : Option (CExpr S) :=
  (islandBody I g 0).map fun e => .comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) e)

variable (closeL localL stripL leafL : ℕ → Bool)

/-- **The enlarged recursion of a tree has the enlarged form with independent leg addresses** when its labels have
their classes. -/
theorem enlargedCK_islandBody (hDp : localL I.labDp = true) (hSl : ∀ Y, stripL (I.labSl Y) = true)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → EnlargedCK localL stripL leafL e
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
              exact enlargedCK_islandBody hDp hSl hDl b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact enlargedCK_islandBody hDp hSl hDl a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact .node hDp (.tensor (enlargedCK_islandBody hDp hSl hDl a _ _ ha)
                (enlargedCK_islandBody hDp hSl hDl b _ _ hb))
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact .strip (hSl Y) (enlargedCK_islandBody hDp hSl hDl c _ _ he')
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .decLeaf (hDl Z)

/-- **The island core of a tree is an island core with independent leg addresses** when its labels
have their classes. -/
theorem islandCore_islandCoreCK (hCl : closeL I.labCl = true) (hCu : localL I.labCu = true)
    (hDp : localL I.labDp = true) (hSl : ∀ Y, stripL (I.labSl Y) = true) (hDl : ∀ Z, leafL (I.labDl Z) = true)
    {pN : ℕ × Bool} {g : GTree} {e : CExpr S} (h : islandCore I pN g = some e) :
    IslandCoreCK closeL localL stripL leafL e := by
  unfold islandCore at h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hCl, .node hCu (enlargedCK_islandBody I localL stripL leafL hDp hSl hDl g 0 e' he')⟩

/-- **The island core of a tree is an island core for the island test** (`isIslandC`): a composite whose first arm is
the closure coupon. -/
theorem isIslandC_islandCore (hCl : closeL I.labCl = true) {pN : ℕ × Bool} {g : GTree} {e : CExpr S}
    (h : islandCore I pN g = some e) : isIslandC closeL e = true := by
  unfold islandCore at h
  obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hCl

end SymPlGH.Paper.Section14Record
