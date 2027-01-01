module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesNames

/-!
# The grafts of the shaded bigon on records against the state (Lemma 14.9, proof of Lemma 14.23)

With the hanging trees `FJ`, `FI` of the state along the two edges of the bigon matching those of the record, the
grafts of the record under the naming before the normal form have the structure of the grafts of the state built
from the cleaned hanging trees, which clean like the grafts `xgTree`, `ygTree` of the state (`sb_xg_merged`,
`sb_yg_merged`). The inputs (`SBGraftIn`): the program refers backwards and has nonempty strings, the hanging trees of
the record lie on it with contours and keys below the bound and read the strings of their readout leaves, they match
those of the state, their legs are distinct, the hanging trees of the state have one leg for each letter, and the new
legs of the move are as many as the legs they stand for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Legs and words of matching hanging trees -/

theorem FrMatch.legs {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    intervalLegs Fs = stretchLegs ws nm fs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by
    simp only [intervalLegs, stretchLegs, List.flatMap_cons] at FrMatch.legs ⊢
    rw [h.2.1.legs_eq]
    exact congrArg _ (FrMatch.legs hr)

theorem FrMatch.lLegs {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    lLegs Fs = stretchLegs ws nm (leftTrees fs)
  | [], [], .nil => rfl
  | F :: _, g :: _, .cons h hr => by
    have ih := FrMatch.lLegs hr
    cases hg : g.1
    · rw [lLegs_cons_false _ _ (h.1.trans hg), h.2.1.legs_eq, ih]
      simp [leftTrees, stretchLegs, hg]
    · rw [lLegs_cons_true _ _ (h.1.trans hg), ih]
      simp [leftTrees, stretchLegs, hg]

theorem FrMatch.length_eq {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {Fs : List (Bool × CTree)}
    {fs : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs) : Fs.length = fs.length :=
  List.Forall₂.length_eq h

theorem FrMatch.nil_iff {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {Fs : List (Bool × CTree)}
    {fs : List (Bool × RTree)} (h : FrMatch Kt ws nm Fs fs) (hf : fs = []) : Fs = [] := by
  subst hf; cases h; rfl

/-- **The string of the hanging trees of the state is the string of the contour on the record.** -/
theorem FrMatch.fringeWord {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    (∀ f ∈ fs, f.2.ReadoutWords (Kt.strand f.1) ws nm) →
    fringeWord (Fs.map (toFringe Kt)) = itemsString ws (stretchContour fs)
  | [], [], .nil, _ => rfl
  | F :: _, g :: _, .cons h hr, hw => by
    have ih := FrMatch.fringeWord hr fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [List.map_cons, Decision.Even.Open.fringeWord, List.flatMap_cons, stretchContour_cons,
      itemsString, List.flatMap_append] at ih ⊢
    rw [ih]
    congr 1
    have hw₀ := RTree.word_toCTree (Kt.strand g.1) ws nm g.2 (hw g List.mem_cons_self)
    have hw1 : F.2.word (Kt.strand g.1) = (g.2.toCTree ws nm).word (Kt.strand g.1) := by
      have := h.2.1.2.1; rw [h.1] at this; exact this
    rw [show (toFringe Kt F).w = F.2.word (Kt.strand F.1) from rfl, h.1, hw1, hw₀]
    rfl

theorem length_fringeWord_wf (Kt : OpenKit) :
    ∀ Fs : List (Bool × CTree), (∀ f ∈ Fs, f.2.legs.length = (f.2.word (Kt.strand f.1)).length) →
    (intervalLegs Fs).length = (fringeWord (Fs.map (toFringe Kt))).length
  | [], _ => rfl
  | F :: Fs, h => by
    have ih := length_fringeWord_wf Kt Fs fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [intervalLegs, List.flatMap_cons, List.length_append, List.map_cons,
      Decision.Even.Open.fringeWord] at ih ⊢
    rw [ih, h F List.mem_cons_self]
    rfl

theorem itemsString_ne_nil {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {l : List (ℕ × Bool)}
    (hl : l ≠ []) (hb : ∀ x ∈ l, x.1 < ws.length) : itemsString ws l ≠ [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [itemsString, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
  intro h
  have := hne x.1 (hb x List.mem_cons_self)
  cases hx : x.2 <;> simp_all [crossWord, WordNode.dualWord]

/-! ## Renamings by position -/

theorem renameTo_not_mem_sb : ∀ {y y' : List ℕ} {x : ℕ}, x ∉ y → renameTo y y' x = x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: y, _ :: y', x, h => by
    rw [renameTo_cons_ne y y' (fun e => h (by rw [e]; exact List.mem_cons_self))]
    exact renameTo_not_mem_sb fun hm => h (List.mem_cons_of_mem _ hm)

theorem renameTo_append_left_sb : ∀ (A zA B zB : List ℕ), zA.length = A.length → ∀ {x : ℕ}, x ∉ A →
    renameTo (A ++ B) (zA ++ zB) x = renameTo B zB x
  | [], [], _, _, _, _, _ => rfl
  | a :: A, c :: zA, B, zB, hl, x, hx => by
    simp only [List.cons_append]
    rw [renameTo_cons_ne _ _ (fun e => hx (by rw [e]; exact List.mem_cons_self))]
    exact renameTo_append_left_sb A zA B zB (by simpa using hl) fun hm => hx (List.mem_cons_of_mem _ hm)

theorem renameTo_cons_self (a b : ℕ) (y y' : List ℕ) : renameTo (a :: y) (b :: y') a = b := by
  simp [renameTo]

theorem renameTo_append_mem_sb : ∀ (B zB C zC : List ℕ), zB.length = B.length → ∀ {x : ℕ}, x ∈ B →
    renameTo (B ++ C) (zB ++ zC) x = renameTo B zB x
  | [], _, _, _, _, _, hx => by simp at hx
  | b :: B, c :: zB, C, zC, hl, x, hx => by
    simp only [List.cons_append]
    by_cases h : x = b
    · subst h; rw [renameTo_cons_self, renameTo_cons_self]
    · rw [renameTo_cons_ne _ _ h, renameTo_cons_ne _ _ h]
      exact renameTo_append_mem_sb B zB C zC (by simpa using hl) ((List.mem_cons.mp hx).resolve_left h)

theorem renameTo_self_sb : ∀ (y : List ℕ) (x : ℕ), renameTo y y x = x
  | [], _ => rfl
  | a :: y, x => by
    by_cases h : x = a
    · subst h; exact renameTo_cons_self _ _ _ _
    · rw [renameTo_cons_ne _ _ h]; exact renameTo_self_sb y x

/-! ## The inputs -/

/-- **The inputs of the grafts of the shaded bigon**: the program refers backwards and has nonempty strings; the
hanging trees of the record lie on it, have contours, keys below the bound and read the strings of their readout
leaves; the hanging trees `FJ`, `FI` of the state match them, with one leg for each letter; the legs of the hanging
trees of the record are distinct; and the new legs `zpx`, `zpy` are as many as the legs of `I`, the new legs `zLx`,
`zLy` as many as the legs of the trees of the left side. -/
structure SBGraftIn (Kt : OpenKit) (r : Record) (d : ℕ) (nm : Naming) (zpx zpy zLx zLy : List ℕ)
    (FJ FI : List (Bool × CTree)) : Prop where
  backward : Backward r.program
  wordsNonempty : ∀ p < r.program.length, r.program.word p ≠ []
  hang : SBHang r d
  keys : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ κ ∈ f.2.keys, κ < r.sbKeyBound
  readout : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2.ReadoutWords (Kt.strand f.1) r.program nm
  frJ : FrMatch Kt r.program nm FJ (r.sbParts d).J
  frI : FrMatch Kt r.program nm FI (r.sbParts d).I
  wf : ∀ f ∈ FJ ++ FI, f.2.legs.length = (f.2.word (Kt.strand f.1)).length
  nodup : (stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup
  lzpx : zpx.length = (intervalLegs FI).length
  lzpy : zpy.length = (intervalLegs FI).length
  lzLx : zLx.length = (lLegs (FJ ++ FI)).length
  lzLy : zLy.length = (lLegs (FJ ++ FI)).length

variable {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}

theorem SBGraftIn.fr (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    FrMatch Kt r.program nm (FJ ++ FI) ((r.sbParts d).J ++ (r.sbParts d).I) := H.frJ.append H.frI

/-- The legs of two hanging trees at different places are distinct. -/
theorem SBGraftIn.disjoint (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) {f g : Bool × RTree}
    (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) (hg : g ∈ (r.sbParts d).J ++ (r.sbParts d).I) (hfg : f.1 ≠ g.1)
    {x : ℕ} (hx : x ∈ (f.2.toCTree r.program nm).legs) : x ∉ (g.2.toCTree r.program nm).legs := by
  have hnd := H.nodup
  unfold stretchLegs at hnd
  rw [List.nodup_flatMap] at hnd
  have hne : f ≠ g := fun e => hfg (by rw [e])
  exact List.disjoint_left.mp (@List.Pairwise.forall _ _ _ ⟨fun _ _ h => List.Disjoint.symm h⟩ hnd.2 f hf g hg hne) hx

/-- The legs of the hanging trees of `J` and of `I` are distinct. -/
theorem SBGraftIn.disjointJI (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) {x : ℕ}
    (hx : x ∈ stretchLegs r.program nm (r.sbParts d).J) : x ∉ stretchLegs r.program nm (r.sbParts d).I := by
  have hnd := H.nodup
  unfold stretchLegs at hnd hx ⊢
  rw [List.flatMap_append, List.nodup_append] at hnd
  exact fun hy => hnd.2.2 x hx x hy rfl

/-- **The trees of the left side read their legs renamed to `zLx`.** -/
theorem SBGraftIn.left_toCTree (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (more : WordProgram)
    {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) (hl : f.1 = false) :
    f.2.toCTree (r.program ++ more) (sbNaming₀ r d nm zpx zpy zLx zLy) =
      (f.2.toCTree (r.program ++ more) nm).mapLegs (renameTo (lLegs (FJ ++ FI)) zLx) := by
  rw [sb_toCTree_low r d nm zpx zpy zLx zLy H.backward more f.2 (H.hang.below f hf) (H.keys f hf),
    sb_toCTree_grow r H.backward more nm f.2 (H.hang.below f hf), H.fr.lLegs]
  refine CTree.mapLegs_congr _ fun x hx => ?_
  have hm : x ∈ stretchLegs r.program nm (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
    unfold stretchLegs
    exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp [hl]⟩, hx⟩
  simp only [sbσ, sbRename, hm, if_true]
  rfl

/-- **The trees of the right side of `J` keep their legs.** -/
theorem SBGraftIn.rightJ_toCTree (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) (more : WordProgram)
    {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J) (hr : f.1 = true) :
    f.2.toCTree (r.program ++ more) (sbNaming₀ r d nm zpx zpy zLx zLy) = f.2.toCTree (r.program ++ more) nm := by
  have hf' : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := List.mem_append_left _ hf
  rw [sb_toCTree_low r d nm zpx zpy zLx zLy H.backward more f.2 (H.hang.below f hf') (H.keys f hf'),
    sb_toCTree_grow r H.backward more nm f.2 (H.hang.below f hf')]
  refine CTree.mapLegs_of_fix _ _ fun x hx => ?_
  have h₁ : x ∉ stretchLegs r.program nm (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
    unfold stretchLegs
    intro hm
    obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hm
    obtain ⟨hg₁, hg₂⟩ := List.mem_filter.mp hg
    exact H.disjoint hf' hg₁ (by simp at hg₂; rw [hr, hg₂]; decide) hx hxg
  have h₂ : x ∉ stretchLegs r.program nm (r.sbParts d).I :=
    H.disjointJI (by unfold stretchLegs; exact List.mem_flatMap.mpr ⟨f, hf, hx⟩)
  simp only [sbσ, sbRename, h₁, if_false]
  exact renameTo_not_mem_sb h₂

end SymPlGH.Paper.Section14Record
