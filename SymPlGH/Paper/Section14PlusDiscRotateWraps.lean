module

public import SymPlGH.Paper.Section14PlusDiscRotateWrap
public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus

/-!
# The wraps of a rotation written out (Section 14.10, Lemma 14.47)

The disc of a rotation wraps the disc of its node by the duals of its items `c`, the outermost wrap for the last item
(`wrapItems_snoc`). Written out (`𝐅 (wrapItems Δ c)`), the wrap number `k` from the outside stands at `p36WrapSteps k`
and the disc `Δ` at `p36WrapSteps |c|` (`wrapItems_sub`, `wrapItems_sub_all`). The target of the written-out wraps is
the letters of the left identities of the wraps, the outermost first, then the target of `Δ`, then the letters of the
right identities, the innermost first (`wrapItems_tgt_left`, `wrapItems_tgt_mid`, `wrapItems_tgt_right`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)

/-- The wraps by a list of items and one more item: the wrap by the last item outermost. -/
theorem wrapItems_snoc (Δ : 𝔻) (l : List Item) (it : Item) :
    wrapItems Cat ws Δ (l ++ [it]) = .wrap [] (𝐗 it) (.ident (𝐗 it)) (wrapItems Cat ws Δ l) := by
  rw [p36_wrapItems_append]; rfl

theorem rotateLens_snoc (l : List Item) (it : Item) :
    rotateLens Cat ws (l ++ [it]) = (discLetters Cat ws [it]).length :: rotateLens Cat ws l := by
  simp [rotateLens]

theorem rotateLens_length (l : List Item) : (rotateLens Cat ws l).length = l.length := by
  simp [rotateLens]

/-- The dual letters of an item of a program whose words are listed are listed. -/
theorem itemX_listed (hW : Cat.WordsListed ws) (it : Item) : Cat.Listed (𝐗 it) :=
  PlusCatalogue.listed_dual.mpr (pws_listedW Cat ws hW _)

theorem length_itemX (it : Item) : (𝐗 it).length = (discLetters Cat ws [it]).length := by
  simp [WordNode.dualWord]

/-- A wrap written out: the disc inside at the steps into the wrapped disc. -/
theorem compressedSub_plainWrap (X : Word) (δ : 𝔻) :
    compressedSub (𝐅 (Disc.wrap [] X (.ident X) δ)) [Step.compR, Step.compR, Step.tens_r, Step.tens_l] = some (𝐅 δ) := by
  simp only [flatten, Disc.term, compressedSub]

/-- **The wrap number `k` from the outside** of the wraps of `Δ` by `c`, written out: the wrap by the item number `k` of
the reversed items, of the wraps by the first `|c| - 1 - k` items. -/
theorem wrapItems_sub (Δ : 𝔻) : ∀ (c : List Item) (k : ℕ), k < c.length → ∃ it, c.reverse[k]? = some it ∧
    compressedSub (𝐅 (wrapItems Cat ws Δ c)) (p36WrapSteps k) =
      some (𝐅 (Disc.wrap [] (𝐗 it) (.ident (𝐗 it)) (wrapItems Cat ws Δ (c.take (c.length - 1 - k))))) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro k hk; simp at hk
  | append_singleton l it ih =>
    intro k hk
    rw [wrapItems_snoc]
    cases k with
    | zero =>
      refine ⟨it, by simp, ?_⟩
      simp only [p36WrapSteps, compressedSub, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        Nat.sub_zero, List.take_append_of_le_length (le_refl _), List.take_length]
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hk
      obtain ⟨it', hit', h⟩ := ih k (by omega)
      refine ⟨it', by simpa using hit', ?_⟩
      rw [p36WrapSteps, compressedSub_append_bind, compressedSub_plainWrap, Option.bind_some, h]
      have h1 : l.length + 1 - 1 - (k + 1) = l.length - 1 - k := by omega
      simp only [List.length_append, List.length_singleton, h1,
        List.take_append_of_le_length (show l.length - 1 - k ≤ l.length by omega)]

/-- **The disc inside all the wraps** stands at `p36WrapSteps |c|`. -/
theorem wrapItems_sub_all (Δ : 𝔻) : ∀ c : List Item,
    compressedSub (𝐅 (wrapItems Cat ws Δ c)) (p36WrapSteps c.length) = some (𝐅 Δ) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => simp [wrapItems, p36WrapSteps, compressedSub]
  | append_singleton l it ih =>
    rw [wrapItems_snoc, List.length_append, List.length_singleton, p36WrapSteps, compressedSub_append_bind,
      compressedSub_plainWrap, Option.bind_some, ih]

/-- **The leaf of the disc inside a wrap**, written out. -/
theorem compressedBase_plainWrap (X : Word) (δ : 𝔻) (o : ℕ) :
    compressedBase (𝐅 (Disc.wrap [] X (.ident X) δ)) [Step.compR, Step.compR, Step.tens_r, Step.tens_l] o =
      o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
        leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) + leafCount (𝐈 X) := by
  simp only [flatten, Disc.term, compressedBase]
  rfl

/-- The target of a wrap written out: its left identity, the disc inside, its right identity. -/
theorem runTgt_plainWrap (X : Word) (δ : 𝔻) (o : ℕ) :
    runTgt 𝐖 (𝐅 (Disc.wrap [] X (.ident X) δ)) o =
      runTgt 𝐖 (𝐈 X) (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
          leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X)))) ++
        (runTgt 𝐖 (𝐅 δ) (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
            leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) + leafCount (𝐈 X)) ++
          runTgt 𝐖 (𝐈 (dualStr 𝐊 X))
            (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
              leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) + leafCount (𝐈 X) + leafCount (𝐅 δ))) := by
  simp only [flatten, Disc.term, runTgt, List.append_assoc]
  rfl

variable {Cat ws}

/-- **The number of target letters of the written-out wraps**: twice the letters of the items and those of `Δ`. -/
theorem wrapItems_tgt_length (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ (c : List Item) (o : ℕ),
    (runTgt 𝐖 (𝐅 (wrapItems Cat ws Δ c)) o).length =
      2 * (rotateLens Cat ws c).sum + (runTgt 𝐖 (𝐅 Δ) 0).length := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro o
    have h := runTgt_shift 𝐖 (𝐅 Δ) 0 o
    rw [Nat.zero_add] at h
    simp [wrapItems, rotateLens, h]
  | append_singleton l it ih =>
    intro o
    have hX := itemX_listed Cat ws hW it
    have hXd : Cat.Listed (dualStr 𝐊 (𝐗 it)) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hX
    rw [wrapItems_snoc, runTgt_plainWrap, List.length_append, List.length_append, ih, bandIds_tgt Cat ws _ hX,
      bandIds_tgt Cat ws _ hXd, rotateLens_snoc, List.sum_cons, dualStr_eq, length_itemX]
    simp only [WordNode.dualWord, List.length_map, List.length_reverse, length_itemX]
    omega

variable (Cat ws) in
theorem compressedBase_plainWrap_left (X : Word) (δ : 𝔻) (o : ℕ) :
    compressedBase (𝐅 (Disc.wrap [] X (.ident X) δ)) [Step.compR, Step.compR, Step.tens_l] o =
      o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
        leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) := by
  simp only [flatten, Disc.term, compressedBase]
  rfl

variable (Cat ws) in
theorem compressedBase_plainWrap_right (X : Word) (δ : 𝔻) (o : ℕ) :
    compressedBase (𝐅 (Disc.wrap [] X (.ident X) δ)) [Step.compR, Step.compR, Step.tens_r, Step.tens_r] o =
      o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X))) +
        leafCount (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) + leafCount (𝐈 X) + leafCount (𝐅 δ) := by
  simp only [flatten, Disc.term, compressedBase]
  rfl

/-- **The left identities in the target of the written-out wraps**: the letter number `j` of the target is the letter
`u` of the left identity of the wrap `k`, for `(k, u)` the place of `j` in the letter counts of the wraps. -/
theorem wrapItems_tgt_left (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ (c : List Item) (o j : ℕ),
    j < (rotateLens Cat ws c).sum →
    ((runTgt 𝐖 (𝐅 (wrapItems Cat ws Δ c)) o).map Prod.fst)[j]? =
      some (compressedBase (𝐅 (wrapItems Cat ws Δ c))
        (p36WrapSteps (lensSplit (rotateLens Cat ws c) j).1 ++ [Step.compR, Step.compR, Step.tens_l]) o +
          (lensSplit (rotateLens Cat ws c) j).2, 0) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro o j hj; simp [rotateLens] at hj
  | append_singleton l it ih =>
    intro o j hj
    have hX := itemX_listed Cat ws hW it
    have hn : (runTgt 𝐖 (𝐈 (𝐗 it)) 0).length = (discLetters Cat ws [it]).length := by
      rw [bandIds_tgt Cat ws _ hX, length_itemX]
    have hn' : ∀ o', (runTgt 𝐖 (𝐈 (𝐗 it)) o').length = (discLetters Cat ws [it]).length := fun o' => by
      rw [bandIds_tgt Cat ws _ hX, length_itemX]
    rw [rotateLens_snoc, List.sum_cons] at hj
    rw [wrapItems_snoc, runTgt_plainWrap, rotateLens_snoc, List.map_append]
    by_cases hjn : j < (discLetters Cat ws [it]).length
    · simp only [lensSplit, hjn, ↓reduceIte, p36WrapSteps, List.nil_append]
      rw [List.getElem?_append_left (by rw [List.length_map, hn']; exact hjn),
        idLeaf_tgt_at hX _ (by rw [length_itemX]; exact hjn), compressedBase_plainWrap_left]
    · simp only [lensSplit, hjn, ↓reduceIte, p36WrapSteps, List.append_assoc]
      have ih' := ih (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws
          (Section14Composite.leafPorts Cat ws (𝐗 it)))) + leafCount (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) +
          leafCount (𝐈 (𝐗 it))) (j - (discLetters Cat ws [it]).length) (by omega)
      have hb := (List.getElem?_eq_some_iff.mp ih').1
      rw [List.getElem?_append_right (by rw [List.length_map, hn']; omega), List.length_map, hn', List.map_append,
        List.getElem?_append_left hb, ih', compressedBase_append_of _ _ _ _ _ (compressedSub_plainWrap Cat ws _ _),
        compressedBase_plainWrap]

/-- **The target of the disc inside the wraps** in the target of the written-out wraps, after the left identities. -/
theorem wrapItems_tgt_mid (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ (c : List Item) (o j : ℕ) (z : ℕ × ℕ),
    ((runTgt 𝐖 (𝐅 Δ) (compressedBase (𝐅 (wrapItems Cat ws Δ c)) (p36WrapSteps c.length) o))[j]?).map Prod.fst =
      some z →
    ((runTgt 𝐖 (𝐅 (wrapItems Cat ws Δ c)) o).map Prod.fst)[(rotateLens Cat ws c).sum + j]? = some z := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro o j z h
    simpa [wrapItems, p36WrapSteps, compressedBase, rotateLens, List.getElem?_map] using h
  | append_singleton l it ih =>
    intro o j z h
    have hX := itemX_listed Cat ws hW it
    have hn' : ∀ o', (runTgt 𝐖 (𝐈 (𝐗 it)) o').length = (discLetters Cat ws [it]).length := fun o' => by
      rw [bandIds_tgt Cat ws _ hX, length_itemX]
    rw [wrapItems_snoc, List.length_append, List.length_singleton, p36WrapSteps,
      compressedBase_append_of _ _ _ _ _ (compressedSub_plainWrap Cat ws _ _), compressedBase_plainWrap] at h
    have ih' := ih _ j z h
    have hb := (List.getElem?_eq_some_iff.mp ih').1
    rw [wrapItems_snoc, runTgt_plainWrap, rotateLens_snoc, List.sum_cons, List.map_append,
      List.getElem?_append_right (by rw [List.length_map, hn']; omega), List.length_map, hn', List.map_append,
      show (discLetters Cat ws [it]).length + (rotateLens Cat ws l).sum + j - (discLetters Cat ws [it]).length =
        (rotateLens Cat ws l).sum + j by omega, List.getElem?_append_left hb, ih']

/-- **The right identities in the target of the written-out wraps**: after the left identities and the target of the
disc inside, the letter number `j` is the letter `|X_k| - 1 - u` of the right identity of the wrap `k`, for `(k, u)` the
place of `|c| - 1 - j` in the letter counts of the wraps. -/
theorem wrapItems_tgt_right (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ (c : List Item) (o j : ℕ),
    j < (rotateLens Cat ws c).sum →
    ((runTgt 𝐖 (𝐅 (wrapItems Cat ws Δ c)) o).map Prod.fst)[(rotateLens Cat ws c).sum +
        (runTgt 𝐖 (𝐅 Δ) 0).length + j]? =
      some (compressedBase (𝐅 (wrapItems Cat ws Δ c))
        (p36WrapSteps (lensSplit (rotateLens Cat ws c) ((rotateLens Cat ws c).sum - 1 - j)).1 ++
          [Step.compR, Step.compR, Step.tens_r, Step.tens_r]) o +
          ((rotateLens Cat ws c).getD (lensSplit (rotateLens Cat ws c) ((rotateLens Cat ws c).sum - 1 - j)).1 0 - 1 -
            (lensSplit (rotateLens Cat ws c) ((rotateLens Cat ws c).sum - 1 - j)).2), 0) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro o j hj; simp [rotateLens] at hj
  | append_singleton l it ih =>
    intro o j hj
    have hX := itemX_listed Cat ws hW it
    have hXd : Cat.Listed (dualStr 𝐊 (𝐗 it)) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hX
    have hn' : ∀ o', (runTgt 𝐖 (𝐈 (𝐗 it)) o').length = (discLetters Cat ws [it]).length := fun o' => by
      rw [bandIds_tgt Cat ws _ hX, length_itemX]
    have hdl : (dualStr 𝐊 (𝐗 it)).length = (discLetters Cat ws [it]).length := by
      rw [dualStr_eq]; simp [WordNode.dualWord]
    have hL := wrapItems_tgt_length hW Δ l
    rw [rotateLens_snoc, List.sum_cons] at hj ⊢
    rw [wrapItems_snoc, runTgt_plainWrap, List.map_append]
    set n := (discLetters Cat ws [it]).length with hn
    set S := (rotateLens Cat ws l).sum with hS
    set m := (runTgt 𝐖 (𝐅 Δ) 0).length with hm
    rw [List.getElem?_append_right (by rw [List.length_map, hn']; omega), List.length_map, hn', List.map_append]
    by_cases hjS : j < S
    · have hsplit : lensSplit (n :: rotateLens Cat ws l) (n + S - 1 - j) =
          ((lensSplit (rotateLens Cat ws l) (S - 1 - j)).1 + 1, (lensSplit (rotateLens Cat ws l) (S - 1 - j)).2) := by
        rw [lensSplit, if_neg (by omega), show n + S - 1 - j - n = S - 1 - j by omega]
      rw [hsplit]
      have ih' := ih (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws
          (Section14Composite.leafPorts Cat ws (𝐗 it)))) + leafCount (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) +
          leafCount (𝐈 (𝐗 it))) j hjS
      have hb := (List.getElem?_eq_some_iff.mp ih').1
      rw [show n + S + m + j - n = S + m + j by omega, List.getElem?_append_left hb, ih', p36WrapSteps,
        List.append_assoc, compressedBase_append_of _ _ _ _ _ (compressedSub_plainWrap Cat ws _ _),
        compressedBase_plainWrap, List.getD_cons_succ]
    · have hsplit : lensSplit (n :: rotateLens Cat ws l) (n + S - 1 - j) = (0, n + S - 1 - j) := by
        rw [lensSplit, if_pos (by omega)]
      rw [hsplit]
      have hlen : ((runTgt 𝐖 (𝐅 (wrapItems Cat ws Δ l)) (o + leafCount (CExpr.tensor (𝐈 []) (Cat.cupPorts ws
          (Section14Composite.leafPorts Cat ws (𝐗 it)))) + leafCount (CExpr.tensor (𝐈 (𝐗 it)) (𝐈 (dualStr 𝐊 (𝐗 it)))) +
          leafCount (𝐈 (𝐗 it)))).map Prod.fst).length = 2 * S + m := by
        rw [List.length_map, hL]
      rw [show n + S + m + j - n = S + m + j by omega, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show S + m + j - (2 * S + m) = j - S by omega, idLeaf_tgt_at hXd _ (by rw [hdl]; omega)]
      simp only [p36WrapSteps, List.nil_append, compressedBase_plainWrap_right, List.getD_cons_zero]
      congr 2
      omega

end SymPlGH.Paper.Section14Record
