module

public import SymPlGH.Paper.WireSystemRouteBoxes
public import SymPlGH.Paper.WireSystemRouteBoxClosures
public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Even.Direct.IslandGramPlaced
public import SymPlGH.Even.Direct.FieldDecoderRange
public import SymPlGH.Even.Direct.IslandRanges
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.White.WhitePetalFuseSnake

/-!
# The boxes of the wire system at the matrix of the datum: the realisable vectors

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), a vector on
a word of wires is *realisable* when it is a scalar multiple of the value of a plane gadget whose terminals lie on its
outer face, read through the coordinates of the wires (`IsRealisable`): it is zero, or its physical tensor is a
nonzero multiple of the table of an actual placed gadget (the library's maps placed on the ranges, `RangeMap`, at the
coordinates of the table with its strands). Likewise a map between words of wires is realisable when its physical
kernel is (`IsRealisableMap`). The boxes of the system are the realisable vectors (`IsRealisableBox`), and the maps
of the system are the realisable maps that commute with the passages of both colours (`IsSystemMap`).

This file proves the operations on boxes of Lemma 14.13 for these boxes:

* the number `1` on the empty string, the zero vectors and the cups of the strings are boxes;
* the boxes are closed under juxtaposition, rotation and closing a string against its dual;
* (B3) every base vector is a box;
* (B6) the value of every closed tree is a box;
* a map of the system applied to a box is a box, and the realisable vectors and maps are closed under the
  compositions of the gadgets (series, parallel, bending).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- The letters with coordinates: the wires (the old letters) and the two strands. -/
abbrev railLetters : List ℕ := (𝕋).oldLetters ++ [(𝕋).L.strandL, (𝕋).L.strandR]

/-- **A realisable map** between two words of wires: zero, or its physical kernel, read through the coordinates of
the wires, is a nonzero multiple of the table of an actual placed gadget between the physical words. -/
def IsRealisableMap (U V : Word) (M : List ℕ → List ℕ → (routeLetters X).K.K) : Prop :=
  RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (𝕋).alphabet.dim U V M ∨
    ∀ o i, Valid (𝕋).alphabet.dim V o → Valid (𝕋).alphabet.dim U i → M o i = 0

/-- **A realisable vector** on a word of wires: a scalar multiple of the value of a plane gadget whose terminals, in
the order of the word, lie on its outer face, read through the coordinates of the wires. -/
def IsRealisable (Y : Word) (ψ : List ℕ → (routeLetters X).K.K) : Prop :=
  IsRealisableMap X [] Y fun o _ => ψ o

/-- **The boxes of the system** (Step 7 of the proof of Lemma 14.13): the realisable vectors on the strings. -/
def IsRealisableBox (Y : Word) (ψ : List ℕ → (routeLetters X).K.K) : Prop := IsRealisable X Y ψ

/-- **The maps of the system** (Step 7 of the proof of Lemma 14.13): the realisable maps between strings that
commute with the passages of both colours. -/
def IsSystemMap (U V : Word) (J : List ℕ → List ℕ → (routeLetters X).K.K) : Prop :=
  IsRealisableMap X U V J ∧ ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) U V J

/-- The coordinates of the table of the route with its strands. -/
theorem routeRailCoords :
    RailCoords D.residuePalette (routeLetters X).ι (𝕋) (routeLetters X).fine (routeLetters X).embed
      (routeLetters X).current (railLetters X) :=
  (routeTableInputs X).replayTable_railCoords (route_fd X) (routeTyping X)

variable {X}

theorem mem_railLetters {Y : Word} (h : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) : ∀ a ∈ Y, a.1 ∈ railLetters X :=
  fun a ha => List.mem_append_left _ (h a ha)

/-- A realisable map agrees with every map agreeing with it on valid index lists. -/
theorem IsRealisableMap.congr_valid {U V : Word} {M M' : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X U V M)
    (e : ∀ o i, Valid (𝕋).alphabet.dim V o → Valid (𝕋).alphabet.dim U i → M o i = M' o i) :
    IsRealisableMap X U V M' := by
  rcases h with h | h
  · exact Or.inl (h.congr_valid e)
  · exact Or.inr fun o i vo vi => (e o i vo vi).symm.trans (h o i vo vi)

theorem IsRealisable.congr_valid {Y : Word} {ψ ψ' : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ)
    (e : ∀ o, Valid (𝕋).alphabet.dim Y o → ψ o = ψ' o) : IsRealisable X Y ψ' :=
  IsRealisableMap.congr_valid h fun o _ vo _ => e o vo

/-- Every scalar multiple of a realisable map is realisable. -/
theorem IsRealisableMap.const_mul {U V : Word} {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X U V M) (c : (routeLetters X).K.K) :
    IsRealisableMap X U V fun o i => c * M o i := by
  by_cases hc : c = 0
  · exact Or.inr fun o i _ _ => by simp [hc]
  rcases h with h | h
  · exact Or.inl (h.smul hc)
  · exact Or.inr fun o i vo vi => by simp [h o i vo vi]

/-- **The zero vector is a box.** -/
theorem isRealisable_zero (Y : Word) : IsRealisable X Y fun _ => 0 := Or.inr fun _ _ _ _ => rfl

/-- **The zero map is realisable.** -/
theorem isRealisableMap_zero (U V : Word) : IsRealisableMap X U V fun _ _ => 0 := Or.inr fun _ _ _ _ => rfl

/-- **The identity of a word of wires is realisable**: the range projection of the word. -/
theorem isRealisableMap_identity (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    IsRealisableMap X Y Y fun o i => if o = i then 1 else 0 :=
  Or.inl (RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
    (routeRailCoords X).projection Y (mem_railLetters hY))

/-- **The number `1` on the empty string is a box.** -/
theorem isRealisable_one : IsRealisable X [] fun _ => 1 :=
  (isRealisableMap_identity [] (by simp)).congr_valid fun o i vo vi => by cases vo; cases vi; rfl

/-- **The cup of every string of wires is a box**: on `Y Y^∨`, the vector reading `1` exactly at the index lists
`y y^r`. -/
theorem isRealisable_cup (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    IsRealisable X (Y ++ WordNode.dualWord Y)
      fun l => if l.drop Y.length = (l.take Y.length).reverse then 1 else 0 :=
  IsRealisableMap.congr_valid (Or.inl (RangeMap.cup (routeRailCoords X).empty (routeRailCoords X).currentLength
    (routeRailCoords X).projection Y (mem_railLetters hY))) fun o i _ vi => by cases vi; simp

/-- A sum over a word of zeros is zero. -/
theorem sumOver_zeros {K : Type} [CommRing K] (dim : ℕ → ℕ) : ∀ W : Word, sumOver dim W (fun _ => (0 : K)) = 0
  | [] => rfl
  | a :: W => by simp only [sumOver, sumOver_zeros dim W, Finset.sum_const_zero]

/-- **The boxes are closed under juxtaposition** (Lemma 14.13, the operations on boxes): the tensor product of a box
on `Y₁` and a box on `Y₂` is a box on `Y₁ Y₂`. -/
theorem IsRealisable.juxtapose {Y₁ Y₂ : Word} (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters)
    (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters) {ψ₁ ψ₂ : List ℕ → (routeLetters X).K.K}
    (hψ₁ : IsRealisable X Y₁ ψ₁) (hψ₂ : IsRealisable X Y₂ ψ₂) :
    IsRealisable X (Y₁ ++ Y₂) fun l => ψ₁ (l.take Y₁.length) * ψ₂ (l.drop Y₁.length) := by
  rcases hψ₁ with r₁ | z₁
  · rcases hψ₂ with r₂ | z₂
    · exact Or.inl (RangeMap.parallel (routeRailCoords X).currentLength (by simp) (mem_railLetters h₁) (by simp)
        (mem_railLetters h₂) r₁ r₂)
    · exact Or.inr fun o i vo vi => by
        cases vi
        show ψ₁ _ * ψ₂ _ = 0
        rw [show ψ₂ _ = 0 from z₂ _ [] vo.drop_append List.Forall₂.nil, mul_zero]
  · exact Or.inr fun o i vo vi => by
      cases vi
      show ψ₁ _ * ψ₂ _ = 0
      rw [show ψ₁ _ = 0 from z₁ _ [] vo.take_append List.Forall₂.nil, zero_mul]

/-- Rotation of a realisable state of a word of wires, one word at a time. -/
theorem rangeMap_rotate (R : Word) : ∀ (W : Word), (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) →
    (∀ a ∈ R, a.1 ∈ (𝕋).oldLetters) → ∀ ψ : List ℕ → (routeLetters X).K.K,
    RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (𝕋).alphabet.dim [] (W ++ R) (fun o _ => ψ o) →
    RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
      (𝕋).alphabet.dim [] (R ++ W) (fun o _ => ψ (o.drop R.length ++ o.take R.length)) := by
  induction R using List.reverseRecOn with
  | nil =>
    intro W _ _ ψ h
    simpa using h
  | append_singleton R' x ih =>
    intro W hW hR ψ h
    have hR' : ∀ a ∈ R', a.1 ∈ (𝕋).oldLetters := fun a ha => hR a (List.mem_append_left _ ha)
    have hx : x.1 ∈ (𝕋).oldLetters := hR x (List.mem_append_right _ (List.mem_singleton_self _))
    have hWR : ∀ a ∈ W ++ R', a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact hW a h'
      · exact hR' a h'
    have hxW : ∀ a ∈ x :: W, a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_cons.mp ha with h' | h'
      · exact h' ▸ hx
      · exact hW a h'
    rw [← List.append_assoc] at h
    have r := RangeMap.rotate (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (routeRailCoords X).iso (mem_railLetters hWR) (List.mem_append_left _ hx) h
    have r' := ih (x :: W) hxW hR' (fun o => ψ (o.tail ++ [o.headD 0])) r
    rw [show R' ++ [x] ++ W = R' ++ x :: W by simp]
    refine r'.congr_valid fun o i vo _ => ?_
    obtain ⟨a, w, rfl, va, vw⟩ := valid_append_iff.mp vo
    cases vw with
    | cons hb vc =>
      rename_i b c
      have la : a.length = R'.length := valid_length va
      simp only [List.drop_left' la, List.take_left' la, List.cons_append, List.tail_cons, List.headD_cons,
        List.length_append, List.length_singleton]
      rw [show R'.length + 1 = (a ++ [b]).length by simp [la],
        show a ++ b :: c = (a ++ [b]) ++ c by simp, List.drop_left, List.take_left]
      simp

/-- **The boxes are closed under rotation** (Lemma 14.13, the operations on boxes): a box on `W R` read on `R W` is
a box. -/
theorem IsRealisable.rotate {W R : Word} (hW : ∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) (hR : ∀ a ∈ R, a.1 ∈ (𝕋).oldLetters)
    {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X (W ++ R) ψ) :
    IsRealisable X (R ++ W) fun l => ψ (l.drop R.length ++ l.take R.length) := by
  rcases h with h | h
  · exact Or.inl (rangeMap_rotate R W hW hR ψ h)
  · exact Or.inr fun o i vo vi => h _ i (List.rel_append vo.drop_append vo.take_append) vi

/-- **A realisable map applied to a realisable vector is realisable** (a plane gadget composed with a plane gadget
along a word of wires). -/
theorem IsRealisable.apply {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters) {M : List ℕ → List ℕ → (routeLetters X).K.K}
    (hM : IsRealisableMap X U V M) {ψ : List ℕ → (routeLetters X).K.K} (hψ : IsRealisable X U ψ) :
    IsRealisable X V fun o => sumOver (𝕋).old.dim U fun m => M o m * ψ m := by
  rcases hψ with r | z
  · rcases hM with m | zm
    · exact IsRealisableMap.congr_valid (Or.inl (RangeMap.series (routeRailCoords X).iso (mem_railLetters hU) r m))
        fun o i _ _ => (𝕋).sumOver_old_dim U hU _
    · refine Or.inr fun o i vo vi => ?_
      show sumOver _ U _ = 0
      rw [← (𝕋).sumOver_old_dim U hU, sumOver_congr _ U fun m vm => by rw [zm o m vo vm, zero_mul]]
      exact sumOver_zeros _ U
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ U _ = 0
    rw [← (𝕋).sumOver_old_dim U hU, sumOver_congr _ U fun m vm => by
      rw [show ψ m = 0 from z m [] vm List.Forall₂.nil, mul_zero]]
    exact sumOver_zeros _ U

/-- The letters of the dual of a word of wires are wires. -/
theorem dualWord_wires {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
  exact e ▸ hY b hb

/-- **The boxes are closed under closing** a string against its dual (Lemma 14.13, the operations on boxes): for a
box `ψ` on `Y₁ Y Y^∨ Y₂`, the vector on `Y₁ Y₂` obtained by the pairing of `Y` with `Y^∨` is a box. -/
theorem IsRealisable.close {Y₁ Y Y₂ : Word} (h₁ : ∀ a ∈ Y₁, a.1 ∈ (𝕋).oldLetters) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (h₂ : ∀ a ∈ Y₂, a.1 ∈ (𝕋).oldLetters) {ψ : List ℕ → (routeLetters X).K.K}
    (h : IsRealisable X (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) ψ) :
    IsRealisable X (Y₁ ++ Y₂)
      fun l => sumOver (𝕋).old.dim Y (fun x => ψ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length))) := by
  rcases h with h | h
  · set P := WordNode.dualWord Y with hP
    have hdP : WordNode.dualWord P = Y := dualWord_dualWord Y
    have oldP : ∀ a ∈ P, a.1 ∈ (𝕋).oldLetters := dualWord_wires hY
    have oldDP : ∀ a ∈ WordNode.dualWord P ++ P, a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact dualWord_wires oldP a h'
      · exact oldP a h'
    have oldMid : ∀ a ∈ Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂), a.1 ∈ (𝕋).oldLetters := by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      rcases List.mem_append.mp h' with h'' | h''
      · exact oldDP a h''
      · exact h₂ a h''
    have cap := RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection P (mem_railLetters oldP)
    have id₁ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₁ (mem_railLetters h₁)
    have id₂ := RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection Y₂ (mem_railLetters h₂)
    have g := RangeMap.parallel (routeRailCoords X).currentLength (mem_railLetters h₁) (mem_railLetters h₁)
      (mem_railLetters (fun a ha => by
        rcases List.mem_append.mp ha with h' | h'
        · exact oldDP a h'
        · exact h₂ a h'))
      (mem_railLetters (fun a ha => by simpa using h₂ a (by simpa using ha))) id₁
      (RangeMap.parallel (routeRailCoords X).currentLength (mem_railLetters oldDP) (by simp) (mem_railLetters h₂)
        (mem_railLetters h₂) cap id₂)
    have h' : RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
        (tableRailEmbed (𝕋).L (routeLetters X).embed)
        (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
        (𝕋).alphabet.dim [] (Y₁ ++ ((WordNode.dualWord P ++ P) ++ Y₂)) (fun o _ => ψ o) := by
      rw [hdP]; exact h
    have c := RangeMap.series (routeRailCoords X).iso (mem_railLetters oldMid) h' g
    simp only [List.nil_append] at c
    refine Or.inl (c.congr_valid fun o i vo _ => ?_)
    have e := capAt_layer (A := ⟨(𝕋).alphabet.dim, fun _ _ _ _ _ => 0⟩) (L := Y₁) (P := P) (R := Y₂)
      (fun m => ψ m) o vo
    simp only [List.length_nil, List.take_zero, List.drop_zero, true_and] at e ⊢
    rw [e, hdP, (𝕋).sumOver_old_dim Y hY]
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ Y _ = 0
    have vo' : Valid (𝕋).old.dim (Y₁ ++ Y₂) o := (𝕋).valid_old_dim (by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      · exact h₂ a h') vo
    rw [sumOver_congr _ Y fun x vx => h _ [] ((𝕋).valid_alphabet_of_old (by
      intro a ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h₁ a h'
      rcases List.mem_append.mp h' with h'' | h''
      · rcases List.mem_append.mp h'' with h3 | h3
        · exact hY a h3
        · exact dualWord_wires hY a h3
      · exact h₂ a h'') (valid_close vo' vx)) List.Forall₂.nil]
    exact sumOver_zeros _ Y

/-- **The value of every closed tree is a box** (law (B6) of Lemma 14.13): the value of a well placed pure closed
root tree of either side, on its contour word, is realisable. -/
theorem isRealisable_closedTree (word : ℕ → Word) (t : RootTree) (good : t.Good (𝕋) word) :
    IsRealisable X (t.portWord word) (t.state (𝕋) word) := by
  by_cases hd : ∀ g ∈ t.grafts, RangeMap D.residuePalette (routeLetters X).ι
      (tableRailFine (𝕋).L (routeLetters X).fine) (tableRailEmbed (𝕋).L (routeLetters X).embed)
      (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current) (𝕋).alphabet.dim []
      (word g.input ++ [((𝕋).L.strand t.shore, false)])
      ((𝕋).alphabet.coupon g.decoder [] (word g.input ++ [((𝕋).L.strand t.shore, false)]))
  · exact Or.inl (RootTree.stateRange (routeRailCoords X) (fun x hx => List.mem_append_left _ hx) good
      (fun n => (routeTableInputs X).replayTable_copyRange (route_fd X) (routeTyping X) t.shore n) hd)
  · push Not at hd
    obtain ⟨g, hg, hng⟩ := hd
    rcases (routeTableInputs X).replayTable_decoderRange (route_fd X) (routeTyping X)
        (routeInputs_spec X (routeTyping X)).1 t.shore g.decoder (good.decoders g hg) (word g.input)
        (good.inputsOld g hg) with h | h
    · exact absurd h hng
    · exact Or.inr fun o _ _ _ => RootTree.state_zero (𝕋) hg h o

end Route

end SymPlGH.Paper.WireSystemRoute
