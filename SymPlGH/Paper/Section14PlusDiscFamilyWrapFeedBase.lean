module

public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14PlusDiscFrontVars

/-!
# Front relations of a compressed expression (Lemma 14.36)

The statement `FrontFeeds` that every output place of a compressed expression stands in a given relation to its reader
coordinate in the front, its passage to the parts of a tensor product and of a composite, and the local step
`FrontFeedPair` at the closing of a pairing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- Each output place of the compressed expression satisfies the specified relation with its
reader coordinate in the front. -/
def FrontFeeds (ws : WordProgram) (P : ℕ × ℕ → ℕ → Prop) (e : CExpr S) (o : ℕ) (fr : List ℕ) : Prop :=
  ∀ i x, ((runTgt ws e o).map Prod.fst)[i]? = some x → P x (fr.getD i 0)

variable {ws : WordProgram} {P : ℕ × ℕ → ℕ → Prop} {f g : CExpr S} {o : ℕ} {fr : List ℕ}

theorem FrontFeeds.take (h : FrontFeeds ws P f o fr) {k : ℕ} (hk : (runTgt ws f o).length = k) :
    FrontFeeds ws P f o (fr.take k) := by
  intro i x hi
  have hlt : i < k := by simpa only [List.length_map, hk] using (List.getElem?_eq_some_iff.mp hi).1
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte] using h i x hi

theorem FrontFeeds.tensor_left (h : FrontFeeds ws P (.tensor f g) o fr) : FrontFeeds ws P f o fr := by
  intro i x hi
  apply h i x
  rw [runTgt, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi

theorem FrontFeeds.tensor_right (h : FrontFeeds ws P (.tensor f g) o fr) {k : ℕ}
    (hk : (runTgt ws f o).length = k) : FrontFeeds ws P g (o + leafCount f) (fr.drop k) := by
  intro i x hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  apply h (k + i) x
  rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map, hk]; omega)]
  rw [List.length_map, hk, Nat.add_sub_cancel_left]
  exact hi

theorem FrontFeeds.comp_right (h : FrontFeeds ws P (.comp f g) o fr) :
    FrontFeeds ws P g (o + leafCount f) fr := by
  simpa only [FrontFeeds, runTgt] using h

theorem compressedBase_append_at {c x : CExpr S} {p : List Step} (q : List Step)
    (hp : compressedSub c p = some x) (o : ℕ) :
    compressedBase c (p ++ q) o = compressedBase x q (compressedBase c p o) := by
  induction p generalizing c o with
  | nil =>
      simp only [compressedSub, Option.some.injEq] at hp
      subst x
      simp only [List.nil_append, compressedBase]
  | cons s p ih =>
      cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp <;> exact ih hp _

end Generic

variable {D : PlusData} (Cat : PlusCatalogue D) (ws : WordProgram) (P : ℕ × ℕ → ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝔻" => Disc Letter (Section14Composite.Piece D)
local notation "𝔹" => Body Letter (Section14Composite.Piece D)
local notation "𝕂" => plusKinds Cat ws
local notation "𝕎" => Cat.plusProgram ws
local notation "𝔽" => flatten Cat ws

/-- The local step at the closing of a pairing in Lemma 14.36. -/
def FrontFeedPair (root : CExpr D.R.signature) (capV : List Step → 𝔻 → List ℕ) (Δ : 𝔻) : Prop :=
  ∀ (p : List Step) (o : ℕ) (d : 𝔻) (L Y R : Word) (a : Section14Composite.Piece D) (fr : List ℕ),
    (.pairing d L Y R a, p) ∈ Δ.family →
    o = compressedBase root p 0 →
    compressedSub root p = some (𝔽 ((Disc.pairing d L Y R a).term 𝕂)) →
    Disc.Valid 𝕂 (.pairing d L Y R a) →
    fr.length = (Disc.front 𝕂 (.pairing d L Y R a)).length →
    FrontFeeds 𝕎 P (𝔽 ((Disc.pairing d L Y R a).term 𝕂)) o fr →
    FrontFeeds 𝕎 P (𝔽 (d.term 𝕂)) o (pairFront L.length fr (capV p (.pairing d L Y R a)))


end SymPlGH.Paper.Section14Record
